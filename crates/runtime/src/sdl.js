addToLibrary({
  sdl_first_frame__proxy: 'async',
  sdl_first_frame: () => Module.onFirstFrame?.(),
  // Whether the page has the transient activation of a recent user gesture, which entering fullscreen takes.
  sdl_user_gesture__proxy: 'sync',
  sdl_user_gesture: () => navigator.userActivation.isActive,
  // An EditContext on the canvas holds only the current composition. SDL owns the field, its selection and edits.
  sdl_text_input__proxy: 'sync',
  sdl_text_input__sig: 'vpi',
  sdl_text_input__deps: ['$PThread', '_emscripten_run_callback_on_thread', '$stringToNewUTF8', '$lengthBytesUTF8', 'free'],
  sdl_text_input: (callback, kind) => {
    const canvas = Module.winkCanvas;
    if (!canvas) return;
    canvas.onpaste = canvas.onkeydown = null;
    Module.pasteText = null;
    if (canvas.editContext) canvas.editContext = null;
    if (!callback) return;
    const thread = PThread.currentProxiedOperationCallerThread;
    const send = (text, start = -1, length = 0) => {
      const data = stringToNewUTF8(text);
      __emscripten_run_callback_on_thread(thread, callback, start, data, lengthBytesUTF8(text) + 1, length);
      _free(data);
    };
    const password = [4, 5, 7, 8].includes(kind); // SDL_TextInputType
    let shortcut = false;
    canvas.onkeydown = (e) => {
      shortcut = e.ctrlKey && e.code == 'KeyV';
      if (password && (e.ctrlKey || e.metaKey) && /^Key[CX]$/.test(e.code)) {
        e.preventDefault();
        e.stopImmediatePropagation();
      }
    };
    // Ctrl+V asks SDL for the clipboard. A paste from a menu has no keystroke, so deliver its text here.
    canvas.onpaste = (e) => {
      e.preventDefault();
      const text = e.clipboardData.getData('text/plain');
      if (shortcut) Module.pasteText = text;
      else send(text);
      shortcut = false;
    };
    // EditContext has no secure entry mode. Passwords stay on SDL's keypress path.
    if (password || !window.EditContext) return;
    const edit = canvas.editContext = new EditContext();
    let composing = false;
    const commit = () => {
      if (edit.text) send(edit.text);
      edit.updateText(0, edit.text.length, '');
      edit.updateSelection(0, 0);
    };
    edit.oncompositionstart = () => (composing = true);
    edit.oncompositionend = () => {
      composing = false;
      send('', 0);
      commit();
    };
    edit.ontextupdate = () => {
      if (!composing) return commit();
      const { text, selectionStart, selectionEnd } = edit;
      send(text, [...text.slice(0, selectionStart)].length, [...text.slice(selectionStart, selectionEnd)].length);
    };
    if (Module.textArea) Module.textArea(edit);
  },
  sdl_text_area__proxy: 'async',
  sdl_text_area: (x, y, w, h, cursor) => {
    const canvas = Module.winkCanvas;
    if (!canvas || !window.EditContext) return;
    Module.textArea = (edit) => {
      const bounds = canvas.getBoundingClientRect();
      const scale = 1 / devicePixelRatio;
      const left = bounds.x + x * scale, top = bounds.y + y * scale;
      edit.updateControlBounds(new DOMRect(left, top, w * scale, h * scale));
      edit.updateSelectionBounds(new DOMRect(left + cursor * scale, top, 1, h * scale));
    };
    if (canvas.editContext) Module.textArea(canvas.editContext);
  },
  sdl_paste__proxy: 'sync',
  sdl_paste__sig: 'p',
  sdl_paste__deps: ['$stringToNewUTF8'],
  sdl_paste: () => {
    const text = Module.pasteText;
    Module.pasteText = null;
    return text == null ? 0 : stringToNewUTF8(text);
  },
  sdl_copy__proxy: 'sync',
  sdl_copy__sig: 'vp',
  sdl_copy__deps: ['$UTF8ToString'],
  sdl_copy: (text) => {
    if (typeof navigator != 'undefined' && navigator.userActivation?.isActive) {
      navigator.clipboard?.writeText(UTF8ToString(text)).catch((e) => console.warn(`Copy failed: ${e.message}`));
    }
  },
  // SDL's own message box builds its dialog on the calling thread, which has no DOM. This one runs on the main thread
  // and stores the id of the button pressed (Escape: the escape-key default, else -1) in `answer`, waking its waiter;
  // a null `answer` has none.
  sdl_message_box__proxy: 'async',
  sdl_message_box__sig: 'vpppip',
  sdl_message_box__deps: ['$UTF8ToString'],
  sdl_message_box: (title, message, buttons, n, answer) => {
    const dialog = document.createElement('dialog');
    const [heading, text, row] = ['h1', 'p', 'div'].map((tag) => document.createElement(tag));
    heading.textContent = UTF8ToString(title);
    text.textContent = UTF8ToString(message);
    dialog.append(heading, text, row);
    const close = (id) => {
      dialog.remove();
      if (!answer) return;
      const index = {{{ getHeapOffset('answer', 'i32') }}};
      Atomics.store(HEAP32, index, id);
      Atomics.notify(HEAP32, index);
    };
    let escape = -1;
    for (let i = 0; i < n; i++) {
      // Buttons keep the guest's 16-byte stride on both targets.
      const at = buttons + 16 * i;
      const flags = {{{ makeGetValue('at', 0, 'u32') }}};
      const id = {{{ makeGetValue('at', 4, 'i32') }}};
      const label = {{{ makeGetValue('at', 8, '*') }}};
      const button = document.createElement('button');
      button.textContent = UTF8ToString(label);
      button.onclick = () => close(id | 0);
      button.autofocus = (flags & 1) != 0;
      if (flags & 2) escape = id | 0;
      row.append(button);
    }
    dialog.oncancel = (e) => {
      e.preventDefault();
      close(escape);
    };
    document.body.append(dialog);
    dialog.showModal();
  },
});
