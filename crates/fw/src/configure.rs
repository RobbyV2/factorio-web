use std::{
    fs,
    io::{self, IsTerminal},
    path::Path,
};

use anyhow::{Context, Result, bail};
use console::{Key, Term, style, truncate_str};

use crate::choice::{Choice, List, Row, View};

const VARIABLE: &str = "OPTIMIZATIONS=";
const HELP: &str = "arrows: move, open, close   space: switch   enter: save   esc: leave";

#[derive(Clone, Copy, PartialEq)]
enum Line {
    Preset(usize),
    Group(usize),
    Entry(usize, usize),
}

struct Screen<'a> {
    list: &'a List,
    view: View,
    open: [bool; 4],
    at: usize,
}

impl<'a> Screen<'a> {
    fn new(list: &'a List, text: &str) -> Self {
        Self {
            list,
            view: view(list, text),
            open: [false; 4],
            at: 0,
        }
    }

    fn lines(&self) -> Vec<Line> {
        let mut lines: Vec<Line> = (0..self.view.presets.len()).map(Line::Preset).collect();
        for (k, group) in self.view.groups.iter().enumerate() {
            lines.push(Line::Group(k));
            let entries = (0..group.rows.len()).filter(|_| self.open[k]);
            lines.extend(entries.map(|i| Line::Entry(k, i)));
        }
        lines
    }

    fn row(&self, line: Line) -> &Row {
        match line {
            Line::Preset(i) => &self.view.presets[i],
            Line::Group(k) => &self.view.groups[k].row,
            Line::Entry(k, i) => &self.view.groups[k].rows[i],
        }
    }

    fn switch(&mut self, line: Line) {
        let row = self.row(line);
        let (name, sign) = (row.name.clone(), if row.on { '-' } else { '+' });
        self.view = match line {
            Line::Preset(_) => view(self.list, &name),
            _ => view(self.list, &format!("{} {sign}{name}", self.view.text)),
        };
    }

    fn key(&mut self, key: &Key) {
        let lines = self.lines();
        let line = lines[self.at];
        match key {
            Key::ArrowUp => self.at = self.at.saturating_sub(1),
            Key::ArrowDown => self.at = (self.at + 1).min(lines.len() - 1),
            Key::ArrowRight => {
                if let Line::Group(k) = line {
                    self.open[k] = true;
                }
            }
            Key::ArrowLeft => {
                if let Line::Group(k) | Line::Entry(k, _) = line {
                    self.open[k] = false;
                    self.at = lines.iter().position(|&l| l == Line::Group(k)).unwrap_or(0);
                }
            }
            Key::Char(' ') => self.switch(line),
            _ => {}
        }
    }

    fn text(&self, line: Line) -> String {
        let row = self.row(line);
        let some = matches!(line, Line::Group(k) if self.view.groups[k].rows.iter().any(|r| r.on));
        let mark = match (line, row.on) {
            (Line::Preset(_), true) => "(*)",
            (Line::Preset(_), false) => "( )",
            (_, true) => "[x]",
            _ if some => "[-]",
            _ => "[ ]",
        };
        match line {
            Line::Preset(_) => format!("{mark} {}", row.title),
            Line::Entry(..) => format!("    {mark} {}", row.title),
            Line::Group(k) => {
                let rows = &self.view.groups[k].rows;
                let on = rows.iter().filter(|r| r.on).count();
                let sign = if self.open[k] { 'v' } else { '>' };
                format!("{mark} {}  {on} of {} {sign}", row.title, rows.len())
            }
        }
    }

    // At most `height` lines, the current one among them
    fn draw(&self, height: usize, width: usize) -> Vec<String> {
        let (lines, width) = (self.lines(), width.saturating_sub(1));
        let mut about = wrapped(&self.row(lines[self.at]).about, width);
        about.resize(about.len().max(2), String::new());
        about.truncate(height.saturating_sub(9));
        let room = height.saturating_sub(6 + about.len()).max(1);
        let first = (self.at + 1 + room / 3)
            .min(lines.len())
            .saturating_sub(room);
        let title = style(self.view.title).bold();
        let mut out = vec![format!("Optimizations: {title}"), String::new()];
        for (i, &line) in lines.iter().enumerate().skip(first).take(room) {
            let text = self.text(line);
            out.push(match i == self.at {
                true => style(format!("> {text}")).cyan().to_string(),
                false => format!("  {text}"),
            });
        }
        out.push(String::new());
        out.extend(about);
        let help = if width < HELP.len() {
            "Space: switch  Enter: save  Esc: cancel"
        } else {
            HELP
        };
        out.extend([self.view.note.clone(), style(help).dim().to_string()]);
        let cut =
            |l: &String| truncate_str(l, width, if width >= 3 { "..." } else { "" }).into_owned();
        out.iter().map(cut).collect()
    }
}

fn wrapped(text: &str, width: usize) -> Vec<String> {
    let mut lines = vec![String::new()];
    for word in text.split(' ') {
        let line = lines.last_mut().expect("the first line");
        match line.len() {
            0 => line.push_str(word),
            n if n + 1 + word.len() <= width => *line += &format!(" {word}"),
            _ => lines.push(word.to_owned()),
        }
    }
    lines
}

fn view(list: &List, text: &str) -> View {
    Choice::read(list, text).view(None)
}

// `None` when the player leaves without saving
fn choose(term: &Term, list: &List, text: &str) -> Result<Option<String>> {
    let mut screen = Screen::new(list, text);
    let mut drawn = 0;
    loop {
        let (height, width) = term.size();
        let lines = screen.draw(height.into(), width.into());
        term.clear_last_lines(drawn)?;
        term.write_line(&lines.join("\n"))?;
        drawn = lines.len();
        match term.read_key_raw()? {
            Key::Enter => return Ok(Some(screen.view.text)),
            Key::Escape | Key::CtrlC | Key::Char('q') => return Ok(None),
            key => screen.key(&key),
        }
    }
}

// The file with this choice in place of the one it has. The recommended one needs no line.
fn store(file: &str, text: &str) -> String {
    let mut out = String::new();
    for line in file.split_inclusive('\n') {
        let trimmed = line.trim_start();
        let key = trimmed
            .strip_prefix("export ")
            .unwrap_or(trimmed)
            .trim_start();
        if !key
            .split_once('=')
            .is_some_and(|(k, _)| k.trim() == "OPTIMIZATIONS")
        {
            out.push_str(line);
        }
    }
    if text != "default" {
        if !out.is_empty() && !out.ends_with('\n') {
            out.push('\n');
        }
        out.push_str(&format!("{VARIABLE}\"{text}\"\n"));
    }
    out
}

pub fn run(list: &List, current: &str, wanted: Option<&str>, env: &Path) -> Result<()> {
    let term = Term::stdout();
    let start = Choice::read(list, wanted.unwrap_or(current));
    if !start.unknown.is_empty() {
        bail!("no optimization is named {}", start.unknown.join(" or "));
    }
    if !io::stdin().is_terminal() || !term.is_term() {
        print!("{}", listed(list, wanted.unwrap_or(current)));
        return Ok(());
    }
    let chosen = match wanted {
        Some(_) => Some(start.text()),
        None => {
            term.hide_cursor()?;
            let chosen = choose(&term, list, current);
            term.show_cursor()?;
            chosen?
        }
    };
    let Some(text) = chosen else {
        println!("Nothing changed.");
        return Ok(());
    };
    let old = match fs::exists(env)? {
        true => fs::read_to_string(env)?,
        false => String::new(),
    };
    let new = store(&old, &text);
    if new != old {
        fs::write(env, new).with_context(|| format!("writing {}", env.display()))?;
    }
    println!("{VARIABLE}\"{text}\"");
    Ok(())
}

fn listed(list: &List, text: &str) -> String {
    let mut screen = Screen::new(list, text);
    screen.open = [true; 4];
    let lines = screen.lines().into_iter().map(|l| screen.text(l) + "\n");
    format!(
        "{VARIABLE}\"{}\"\n{}",
        screen.view.text,
        lines.collect::<String>()
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::choice;

    #[test]
    fn keys_switch_what_the_text_says() {
        let list = choice::list(&[]).unwrap();
        let mut screen = Screen::new(&list, "default");
        let mut press = |keys: &str| {
            for key in keys.chars() {
                screen.key(&match key {
                    'u' => Key::ArrowUp,
                    'd' => Key::ArrowDown,
                    'r' => Key::ArrowRight,
                    'l' => Key::ArrowLeft,
                    c => Key::Char(c),
                });
            }
            (screen.view.text.clone(), screen.draw(24, 80))
        };
        assert_eq!(press("uuuu ").0, "default");
        assert_eq!(press("dd ").0, "none");
        let (text, drawn) = press("d ");
        assert_eq!(text, "none +proven");
        assert!(
            drawn.iter().any(|l| l.contains("> [x] Proven")),
            "{drawn:?}"
        );
        assert_eq!(press(" uuu ").0, "default");
        let (text, drawn) = press("dddrd ");
        assert!(
            text.starts_with("default -") && !text.contains("proven"),
            "{text}"
        );
        assert!(drawn.iter().any(|l| l.contains("[-] Proven")), "{drawn:?}");
        assert!(
            drawn.len() <= 24 && drawn.iter().any(|l| l.contains(">     [ ]")),
            "{drawn:?}"
        );
        assert_eq!(press("ll ").0, "default");
        assert_eq!(press(" ").0, "default -proven");
        let known = "known-quad-indices";
        assert!(
            listed(&list, &format!("default -{known}")).contains("    [ ] Merged sprite draws\n")
        );
    }

    #[test]
    fn the_file_keeps_its_other_lines() {
        let file = "A=1\nOPTIMIZATIONS=0\n# text\n";
        assert_eq!(store(file, "default"), "A=1\n# text\n");
        assert_eq!(
            store(file, "default -x"),
            "A=1\n# text\nOPTIMIZATIONS=\"default -x\"\n"
        );
        assert_eq!(
            store("A=1\r\n export OPTIMIZATIONS = 0\r\nB=2", "default"),
            "A=1\r\nB=2"
        );
        assert_eq!(store("", "all"), "OPTIMIZATIONS=\"all\"\n");
    }
}
