// What of a frame's preparation and of the update may run at once. The update's thread lets the main thread begin the frame
// before the last worker stage of the tick. The jobs of that stage run beside it until it looks at entities, everything else of
// the tick follows its scene.
// The main thread starts the next update before it paints the windows, and that update waits for them before it changes what
// they show.
#include "rt.h"
extern "C" {
void imp_pthread_mutex_lock(Ctx *);
void imp_pthread_mutex_unlock(Ctx *);
void imp_pthread_cond_wait(Ctx *);
void f_@_ZN8MainLoop20UpdateThreadListener17onThreadAvailableEP12WorkerThread(Ctx *);
void f_@_ZN12WorkerThread3runESt8functionIFvvEE(Ctx *);
void f_@_ZN22EnvironmentSoundPlayer8finalizeEv(Ctx *);
void f_@_ZN4agui3Gui19getWidgetUnderMouseEv(Ctx *);
// windows-beside-update has the gates of the next update.
[[gnu::weak]] void frame_next_update(void);
}

namespace {
enum { ENDED = 1, NEXT };
u32 update;  // ENDED while the main thread believes so and it has not, NEXT once the main thread wants the one after it
u32 jobs;    // the last stage runs
u32 scene;   // the main thread prepares the scene
u32 windows; // and paints the windows
u32 parked;  // the update waits for them, or no update runs
// of the update's thread
bool silent; // the main thread knows already that it ends
bool playing; // also false on the step that leaves a pause, save or vehicle
u64 raised;  // the map whose ticks the scene sees raised before the update is there
thread_local bool updating;
// of the main thread
bool waited; // for the last update
bool started, sounds; // the update, the sounds of the frame
u32 plain, pause = 1; // frames left in the game's own order, twice as many each time in a row that a window shows the world
u64 thread, read, read_map;
u32 read_number;

u32 load(const u32 &word) { return __atomic_load_n(&word, __ATOMIC_SEQ_CST); }
void begin(u32 &word) { __atomic_store_n(&word, 1, __ATOMIC_SEQ_CST); }
void wake(u32 &word) { __builtin_wasm_memory_atomic_notify((int *)&word, ~0u); }
void end(u32 &word) {
  if (__atomic_exchange_n(&word, 0, __ATOMIC_SEQ_CST)) wake(word);
}
void while_is(u32 &word, u32 value) {
  for (u32 spins = 0; load(word) == value;)
    if (++spins > 2000) __builtin_wasm_memory_atomic_wait32((int *)&word, value, -1);
}

// A call of the game's between two instructions of another function leaves its registers alone.
struct Registers {
  Ctx *c, kept;
  explicit Registers(Ctx *c) : c(c), kept(*c) {}
  ~Registers() { *c = kept; }
  void call(Fn *f, u64 x0, u64 x1 = 0) {
    c->x[0] = x0, c->x[1] = x1, c->x[30] = 8;
    f(c);
  }
};

u64 global() { return MEM(U64, @global, 0); }

// that an update of the scenario runs: selections are not drawn then
u8 &flag() { return *(u8 *)M(MEM(U64, global(), 120) + 0x732); }

bool save_requested(u64 scenario) {
  return MEM(U32, scenario, 1896) || MEM(U8, scenario, 2052);
}

// These callbacks can still pause or request a save after the last stage, before AppManager::process.
bool late_events(u64 map, u64 scenario) {
  if (MEM(U8, scenario, 2050) || MEM(U8, scenario, 2051) || MEM(U64, map, 696) != MEM(U64, map, 704) ||
      MEM(U64, map, 720) != MEM(U64, map, 728) || MEM(U64, map, 984) != MEM(U64, map, 992)) return true;
  for (u64 at = MEM(U64, map, 672); at != MEM(U64, map, 680); at += 8) {
    const u64 surface = MEM(U64, at, 0);
    if (surface && (MEM(U64, surface, 2192) || MEM(U64, surface, 11968))) return true;
  }
  const u64 lua = MEM(U64, scenario, 1888), events = lua ? MEM(U64, lua, 24) : 0;
  if (!events) return false;
  const auto listens = [events](u32 event) {
    const u64 at = MEM(U64, events, 8) + event * 24;
    return at < MEM(U64, events, 16) && MEM(U64, at, 0) != MEM(U64, at, 8);
  };
  // on_chunk_charted and on_object_destroyed
  return listens(121) || listens(181);
}

bool uninterrupted(Ctx *c, u64 game) {
  const u64 map = MEM(U64, game, 64), scenario = MEM(U64, game, 120), view = MEM(U64, game, 104);
  if (!map || !scenario || !view || MEM(U64, global(), 120) != scenario || MEM(U64, scenario, 1856) != map) return false;
  const u64 speed = MEM(U64, game, 72), time = MEM(U64, map, 416), player = MEM(U64, view, 64);
  if (!speed || (MEM(U8, speed, 64) && MEM(U8, speed, 65))) return false;
  // Scripted steps consume their count at the end of updateEntities, after the last worker stage.
  if (!time || MEM(U8, time, 64) || MEM(U32, time, 68) || MEM(U8, map, 776) || MEM(U8, map, 808)) return false;
  if (save_requested(scenario) || MEM(U64, global(), 1024) || MEM(U8, scenario, 1841) || MEM(U64, scenario, 1848)) return false;
  // updateStep tests the incoming tick. The scene sees the tick that will enter the next step.
  const u32 interval = 3600u * MEM(U32, MEM(U64, global(), 576), 824);
  if (interval && MEM(U64, map, 392) % interval == 0) return false;
  if (!player) return false;
  Registers keep(c);
  for (u32 at = 3032; at <= 3048; at += 16) {
    const u64 controller = MEM(U64, player + at, 0);
    if (!controller) return false;
    keep.call([](Ctx *c) { guest_call(c, MEM(U64, MEM(U64, c->x[0], 0), 600)); }, controller);
    if (c->x[0]) return false;
  }
  return true;
}

// Nothing but the game itself is on the screen, with no window open in it. No action of the application is due, the game is not
// stopped, and nobody else plays.
bool plays(Ctx *c, u64 game) {
  const u64 app = MEM(U64, global(), 360), view = MEM(U64, game, 104);
  if (!app || MEM(U64, app, 600) == MEM(U64, app, 608)) return false;
  const u64 screen = MEM(U64, MEM(U64, app, 608) - 8, 0);
  return view && !MEM(U64, view, 608) && !MEM(U64, view, 760) && !MEM(U32, app, 88) && MEM(U64, screen, 0) == @_ZTV6InGame + 16 &&
         !MEM(U64, global(), 696) && !MEM(U64, global(), 704) && !MEM(U64, game, 88) && !MEM(U64, game, 160) &&
         !(MEM(U32, game, 168) & 0x14) && uninterrupted(c, game);
}

// The first surface that the windows read, in the order of the update. The player and its body may look at two.
bool find_read(Registers &game_calls, u64 view) {
  const u64 player = MEM(U64, view, 64), map = MEM(U64, MEM(U64, view, 56), 64), from = MEM(U64, map, 672), to = MEM(U64, map, 680);
  if (!player) return false;
  u64 first = to;
  for (u32 at = 3032; at <= 3048; at += 16) {
    const u64 controller = MEM(U64, player + at, 0);
    game_calls.call([](Ctx *c) { guest_call(c, MEM(U64, MEM(U64, c->x[0], 0), 224)); }, controller);
    u64 surface = from;
    while (surface != to && MEM(U64, surface, 0) != game_calls.c->x[0]) surface += 8;
    if (!game_calls.c->x[0] || surface == to) return false;
    if (surface < first) first = surface;
  }
  read = MEM(U64, first, 0), read_number = MEM(U32, read, 40), read_map = map;
  return true;
}

// A pin without its target: the end of a tick takes it out, before the main thread looks in the game's order.
bool pin_lost(u64 player) {
  for (u64 pin = MEM(U64, player, 4424); pin != MEM(U64, player, 4432); pin += 280) {
    const u64 to = MEM(U64, pin, 16);
    for (u64 at = MEM(U64, pin, 8); at != to; at += 64)
      if (!MEM(U64, at, 8)) return true;
    if (MEM(U64, pin, 8) == to && !(MEM(U8, pin, 44) & 1) && !(MEM(U8, pin, 217) & 1) && !MEM(U64, pin, 56) && !MEM(U64, pin, 160)) return true;
  }
  return false;
}

// On the update's thread: the draw jobs read what it is about to change.
void scene_is_drawn(Registers &game_calls) {
  const u64 pool = MEM(U64, global(), 368);
  game_calls.call(imp_pthread_mutex_lock, pool + 0x48);
  while (MEM(U64, pool, 40) != MEM(U64, pool, 48) && !MEM(U64, pool, 8)) game_calls.call(imp_pthread_cond_wait, pool + 0xa8, pool + 0x48);
  game_calls.call(imp_pthread_mutex_unlock, pool + 0x48);
}
// On the update's thread, before it changes what the windows show
void windows_first() {
  if (!updating || !load(windows)) return;
  u8 &lock = flag();
  const u8 was = __atomic_exchange_n(&lock, 0, __ATOMIC_SEQ_CST);
  begin(parked), wake(parked);
  while_is(windows, 1);
  end(parked);
  if (was) __atomic_store_n(&lock, was, __ATOMIC_SEQ_CST);
}
void first(Ctx *c, Fn *real) {
  windows_first();
  real(c);
}
// Either thread may change the widgets, and the other one reads them.
void changes_widgets(Ctx *c, Fn *real) {
  if (updating) windows_first();
  else if (load(windows)) while_is(parked, 0);
  real(c);
}
// On the main thread: what else a frame does with entities and what the update asks the windows, then the update may go on.
void begin_windows(Registers &game_calls, u64 game) {
  if (!MEM(U8, MEM(U64, game, 64), 776)) {
    game_calls.call(f_@_ZN22EnvironmentSoundPlayer8finalizeEv, MEM(U64, MEM(U64, game, 104), 728));
    sounds = true;
  }
  if (const u64 gui = MEM(U64, @_ZN4agui3Gui8instanceE, 0)) game_calls.call(f_@_ZN4agui3Gui19getWidgetUnderMouseEv, gui);
  begin(windows), end(scene);
}
// On the main thread, before a window shows what the update changes beside it
void stand_still() {
  if (!load(windows) || updating) return;
  plain = pause = pause < 128 ? pause * 2 : pause;
  while_is(parked, 0);
}
// On the main thread, which is about to look at entities
void stage_first() {
  if (!updating) while_is(jobs, 1);
}
// On the main thread: what follows expects that no update runs.
void ends_update() {
  if (updating || load(windows)) return;
  end(scene);
  while_is(update, ENDED);
  waited = false;
}
void ended(Ctx *c, Fn *real) {
  ends_update();
  real(c);
}
// The last stage follows.
void may_begin(Ctx *c, u64 map) {
  const u64 game = MEM(U64, global(), 104);
  // that the main thread waits also means that no further tick follows in this update
  if (plain || load(update) || !MEM(U8, @_ZN8MainLoop26rendererisWaitingForUpdateE.0, 0)) return;
  if (!playing || !game || MEM(U64, game, 64) != map || !plays(c, game) || late_events(map, MEM(U64, game, 120))) return;
  if (const u64 player = MEM(U64, MEM(U64, game, 104), 64); player && pin_lost(player)) return;
  // one worker has another runner
  if (MEM(U64, map, 296) != @_ZNSt17_Function_handlerIFvSt16initializer_listIP22MultithreadedUpdatableEEZN3Map31createMultiThreadedUpdateRunnerEjE3$_0E9_M_invokeERKSt9_Any_dataOS3_) return;
  raised = map;
  ++MEM(U64, map, 392);
  __atomic_store_n(&flag(), 0, __ATOMIC_SEQ_CST);
  __atomic_store_n(&parked, 0, __ATOMIC_SEQ_CST);
  begin(update), begin(jobs), begin(scene);
  waited = true;
  __atomic_store_n(M(@_ZN8MainLoop13didGameUpdateE.0), 1, __ATOMIC_SEQ_CST);
  Registers(c).call(f_@_ZN8MainLoop20UpdateThreadListener17onThreadAvailableEP12WorkerThread, 0);
}
// Its jobs have ended.
void jobs_ended(Ctx *c) {
  if (!raised) return;
  ++MEM(U64, raised, 400);
  end(jobs);
  while_is(scene, 1);
  {
    Registers keep(c);
    if (load(windows)) scene_is_drawn(keep);
  }
  --MEM(U64, raised, 392), --MEM(U64, raised, 400);
  raised = 0;
}
// The scene is prepared, the windows are next: what of the tick or of the next one runs beside them.
void scene_ended(Ctx *c) {
  sounds = false, read_map = 0;
  const u64 game = MEM(U64, global(), 104);
  bool next = true;
  if (!frame_next_update || !thread || !waited || plain || MEM(U32, @_ZN8MainLoop15globalHeavyModeE.0, 0)) next = false;
  // Check both handoffs while the worker still waits. Otherwise it can change the controllers under us.
  if ((!next && !load(update)) || !playing || !game || !plays(c, game)) return;
  Registers keep(c);
  if (!find_read(keep, MEM(U64, game, 104))) return;
  begin_windows(keep, game);
  if (!next) return;
  started = true;
  u32 ended = ENDED;
  if (__atomic_compare_exchange_n(&update, &ended, NEXT, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) return;
  while_is(parked, 0);
  __atomic_store_n(&parked, 0, __ATOMIC_SEQ_CST);
  // the main loop's own std::function
  u64 step[] = {0, 0, @_ZNSt17_Function_handlerIFvvEZN8MainLoop12mainLoopStepER12WorkerThreadNS1_9HeavyModeEE3$_0E10_M_managerERSt9_Any_dataRKS7_St18_Manager_operation,
                @_ZNSt17_Function_handlerIFvvEZN8MainLoop12mainLoopStepER12WorkerThreadNS1_9HeavyModeEE3$_0E9_M_invokeERKSt9_Any_data};
  keep.call(f_@_ZN12WorkerThread3runESt8functionIFvvEE, thread, (u64)step);
}
}

template <u64 F> void call(Ctx *c) { guest_call(c, F); }
#define PUT MEM
COPIES
extern "C" {
void wrap__ZN8MainLoop14gameUpdateLoopENS_9HeavyModeE(Ctx *c, Fn *) {
  const u64 mode = c->x[0], back = c->x[30];
  u32 was;
  updating = true;
  do {
    c->x[0] = mode;
    call<@_ZN8MainLoop14gameUpdateLoopENS_9HeavyModeE>(c);
    if (c->x[30] != back) return;
    was = __atomic_exchange_n(&update, 0, __ATOMIC_SEQ_CST);
  } while (was == NEXT);
  wake(update);
  silent = was == ENDED;
  updating = false;
  begin(parked), wake(parked);
}
// A tick begins. The draw jobs of the frame read what it changes.
void wrap__ZN8MainLoop14gameUpdateStepEP22MultiplayerManagerBaseP8ScenarioP10AppManagerNS_9HeavyModeE(Ctx *c, Fn *real) {
  const u64 game = MEM(U64, global(), 104);
  playing = !c->x[0] && !c->x[3] && game && c->x[1] == MEM(U64, game, 120) && (load(windows) || plays(c, game));
  if (load(windows)) {
    Registers keep(c);
    scene_is_drawn(keep);
  }
  real(c);
}
void wrap__ZNSt17_Function_handlerIFvSt16initializer_listIP22MultithreadedUpdatableEEZN3Map31createMultiThreadedUpdateRunnerEjE3$_0E9_M_invokeERKSt9_Any_dataOS3_(Ctx *c, Fn *real) {
  const u64 map = MEM(U64, MEM(U64, c->x[0], 0), 0);
  if (updating && MEM(U64, MEM(U64, c->x[1], 0), 0) == MEM(U64, map, 304)) may_begin(c, map);
  real(c);
}
void wrap__ZN10ThreadPool11synchronizeEv(Ctx *c, Fn *real) {
  real(c);
  if (updating) jobs_ended(c);
}
void wrap__ZN8MainLoop20UpdateThreadListener17onThreadAvailableEP12WorkerThread(Ctx *c, Fn *real) {
  if (silent) return void(silent = false);
  waited = MEM(U8, @_ZN8MainLoop26rendererisWaitingForUpdateE.0, 0);
  real(c);
}
void wrap__ZN8MainLoop20UpdateThreadListener23onThreadRaisedExceptionERKSt13runtime_error(Ctx *c, Fn *real) {
  jobs_ended(c);
  updating = false;
  end(update);
  begin(parked), wake(parked);
  real(c);
}

// The windows: the main loop's own call
void wrap__ZN11GuiRenderer7prepareEv(Ctx *c, Fn *real) {
  if (c->x[30] == @_ZN8MainLoop7prepareEv + 0x2f2c) scene_ended(c);
  real(c);
}
void wrap__ZN22EnvironmentSoundPlayer8finalizeEv(Ctx *c, Fn *real) {
  if (!sounds || c->x[30] != @_ZN8MainLoop7prepareEv + 0x30e8) real(c);
}
// The frame is prepared. The update after it may run already.
void wrap__ZN12WorkerThread3runESt8functionIFvvEE(Ctx *c, Fn *real) {
  if (MEM(U64, c->x[1], 24) != @_ZNSt17_Function_handlerIFvvEZN8MainLoop12mainLoopStepER12WorkerThreadNS1_9HeavyModeEE3$_0E9_M_invokeERKSt9_Any_data) return real(c);
  const bool was = started;
  thread = c->x[0], started = false;
  end(scene), end(windows);
  if (plain) --plain;
  else pause = 1;
  if (!was) real(c);
}
void wrap__ZN12WorkerThreadD2Ev(Ctx *c, Fn *real) {
  end(scene), end(windows);
  real(c);
}

// The main thread looks at entities.
void wrap__ZN4Game13prepareRenderEv(Ctx *c, Fn *real) { stage_first(), real(c); }
void wrap__ZN12SelectedInfoIPK6Entity12EntityButtonE6updateERKS2_b(Ctx *c, Fn *real) { stage_first(), real(c); }
// A window shows the world, or a map: what the update may change beside it.
void wrap__ZN12GameRenderer7prepareERK16RenderParameters(Ctx *c, Fn *real) { stage_first(), stand_still(), real(c); }
void wrap__ZN23EntityToBeBuiltSettings7prepareEP6EntityPK11BoundingBox(Ctx *c, Fn *real) { stand_still(), real(c); }
void wrap__ZN16SimulationWidget14paintComponentERKN4agui10PaintEventERKNS0_5PointE(Ctx *c, Fn *real) { stand_still(), real(c); }
void wrap__ZN13ChartRenderer7prepareERK16RenderParameters(Ctx *c, Fn *real) {
  const u64 parameters = c->x[1];
  stage_first();
  if (MEM(U64, parameters, 256) != read_map || MEM(U32, parameters, 456) < read_number) stand_still();
  real(c);
}
// Only the worker may lower the scenario lock. Wait until it has parked or finished.
void wrap__ZN13ChartRenderer19drawLocomotivePathsEv(Ctx *c, Fn *real) {
  if (!updating && load(windows)) while_is(parked, 0);
  real(c);
}

// What the application has to do next, before it does: an action, or a save that the game or a script asked for in the update
void wrap__ZN17ChildProcessAgent5checkEv(Ctx *c, Fn *real) {
  const u64 app = MEM(U64, global(), 360), scenario = MEM(U64, global(), 120);
  if ((app && MEM(U32, app, 88)) || (scenario && save_requested(scenario))) ends_update();
  real(c);
}
// An event, unless the mouse only moved
void wrap__ZN10InputState6updateERK5Event(Ctx *c, Fn *real) {
  if (MEM(U32, c->x[1], 0) != 5) ends_update();
  real(c);
}
// A map chart that is to be cleared, which the rest of the tick goes on with
void wrap__ZN5Chart17processClearOrderEv(Ctx *c, Fn *real) {
  if (MEM(U8, c->x[0], 209)) ends_update();
  real(c);
}
// The game stops or ends, another scenario ticks, or something else comes on the screen.
void wrap__ZN3Map4stopEb(Ctx *c, Fn *real) { ended(c, real); }
void wrap__ZN17PerformanceLogger10saveToFileESt17basic_string_viewIcSt11char_traitsIcEE(Ctx *c, Fn *real) { ended(c, real); }
void wrap__ZN16SimulationWidget17CurrentSimulation6updateEv(Ctx *c, Fn *real) { ended(c, real); }
void wrap__ZN8ScenarioD2Ev(Ctx *c, Fn *real) { ended(c, real); }
void wrap__ZN10AppManager23quitGameAndGoToMainMenuESt8functionIFvvEE(Ctx *c, Fn *real) { ended(c, real); }
void wrap__ZN10AppManager8popStateEv(Ctx *c, Fn *real) { ended(c, real); }
void wrap__ZN10AppManager18popStateToMainMenuEv(Ctx *c, Fn *real) { ended(c, real); }
void wrap__ZN10AppManager17popStateOutOfGameEv(Ctx *c, Fn *real) { ended(c, real); }
void wrap__ZN10AppManager24popStateToGameOrMainMenuEv(Ctx *c, Fn *real) { ended(c, real); }
void wrap__ZN10AppManager38popStateToMultiplayerConnectIfPossibleEv(Ctx *c, Fn *real) { ended(c, real); }
void wrap__ZN10AppManager7eraseIfESt8functionIFbP15AppManagerStateEE(Ctx *c, Fn *real) { ended(c, real); }
void wrap__ZN10AppManager20tryPushStateInternalEP15AppManagerState(Ctx *c, Fn *real) { ended(c, real); }

// For the gates of the next update
void frame_windows_first(void) { windows_first(); }
void frame_surface(u64 surface) {
  if (surface == read) windows_first();
}

// What the rest of a tick changes of the windows
void wrap__ZN13LuaGameScript15runEventHandlerE12LuaEventTypei(Ctx *c, Fn *real) { first(c, real); }
void wrap__Z20luaD_rawrunprotectedP9lua_StatePFvS0_PvES1_(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN11AlertCenter8addAlertEP6Entity13IDWithQualityI2IDI15EntityPrototypetEE9AlertTypeS1_(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN11AlertCenter14addCustomAlertEP6Entity8SignalIDRK15LocalisedStringb(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN4Item5spoilEv(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN11AutoTrasher19howManyItemsToTrashERKSt3mapI13IDWithQualityI2IDI13ItemPrototypetEEjSt4lessIS5_ESaISt4pairIKS5_jEEERKSt6vectorI22CompiledLogisticFilterSaISG_EEb(Ctx *c, Fn *real) { first(c, real); }
// a stopped tick has no surfaces
void wrap__ZN17ControllerManager10sendEventsEv(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN3Map18requestRedrawTilesERK7Surface11BoundingBox(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN8GameView18requestRedrawTilesEv(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN5ChunkC2ER7SurfaceRK13ChunkPositionRK10ChunkTilesRK18ChunkAdvancedTiles(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN7Vehicle5setupERK9SetupData(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN7Vehicle9onDestroyEv(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN20LocaleStringReplacer7processEv(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN16DisplayPanelList4sortEv(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN25SubChartChartingInterface15addTrainStopTagER9TrainStop(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN10TipTrigger13justTriggeredEv(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN11Achievement14onGainedGlobalERK3MapP16AchievementStats(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN11Achievement13onGainedLocalER3MapP16AchievementStats(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN17GameNotifications5queueE16GameNotification(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN8GameView17closeActiveWindowEb(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN8GameView16closeFloatingGuiEb9NamedBoolI13ClosingAllTagE(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN8GameView10reloadViewEv(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN8GameView20unloadControllerViewEv(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN9GuiTarget5clearEb9NamedBoolI12SendEventTagE(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN15SpeechBubbleGui6createER12SpeechBubbleRKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEER8GameViewPKN4agui9FlowStyleEP17SpeechBubbleStyle(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN15SpeechBubbleGui7destroyEv(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN13OutputConsole14addInGameStateERK15LocalisedStringPK6Player13PrintSettingsOSt6vectorI25SavedSpecialItemReferenceSaIS8_EE(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN13OutputConsole14addNoGameStateERK15LocalisedStringPK6Player13PrintSettings(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN13OutputConsole14addNoGameStateERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE5ColorRK15LocalisedStringPK6Player13PrintSettings(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN13OutputConsole26addNotificationInGameStateERK15LocalisedStringPK6Player5Color(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZNK13OutputConsole4Item14getWrappedTextEPK11WrappedFonti(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN20RichTextHoverManager11handleHoverERK15TextDrawSectionPKN13OutputConsole4ItemEb(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN13FontStashFont12getTextWidthESt17basic_string_viewIcSt11char_traitsIcEEfd(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN13FontStashFont12getWrapIndexESt17basic_string_viewIcSt11char_traitsIcEEifd(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZNK13FontStashFont26getStringIndexFromPositionESt17basic_string_viewIcSt11char_traitsIcEEif(Ctx *c, Fn *real) { first(c, real); }
void wrap__ZN4agui6Widget10setVisibleEb(Ctx *c, Fn *real) { changes_widgets(c, real); }
void wrap__ZN4agui6Widget12bringToFrontEv(Ctx *c, Fn *real) { changes_widgets(c, real); }
void wrap__ZN4agui6Widget13triggerResizeEv(Ctx *c, Fn *real) { changes_widgets(c, real); }
void wrap__ZN4agui6Widget15addPrivateChildEPS0_(Ctx *c, Fn *real) { changes_widgets(c, real); }
void wrap__ZN4agui6Widget17clearParentWidgetE9NamedBoolINS_18KeepWidgetAliveTagEE(Ctx *c, Fn *real) { changes_widgets(c, real); }
void wrap__ZN4agui6Widget3addEPS0_(Ctx *c, Fn *real) { changes_widgets(c, real); }
void wrap__ZN4agui6Widget5clearEv(Ctx *c, Fn *real) { changes_widgets(c, real); }
void wrap__ZN4agui6Widget6insertEPS0_j(Ctx *c, Fn *real) { changes_widgets(c, real); }
void wrap__ZN4agui6Widget6removeEPS0_9NamedBoolINS_18KeepWidgetAliveTagEE(Ctx *c, Fn *real) { changes_widgets(c, real); }
void wrap__ZN4agui6Widget8addFrontEPS0_(Ctx *c, Fn *real) { changes_widgets(c, real); }
void wrap__ZN4agui6WidgetD2Ev(Ctx *c, Fn *real) { changes_widgets(c, real); }
void wrap__ZN4agui3Gui29orderToUpdateWidgetUnderMouseEv(Ctx *c, Fn *real) { changes_widgets(c, real); }
void wrap__ZN12ToDeleteList5clearEv(Ctx *c, Fn *real) {
  const u64 lists = c->x[0];
  // entities first; one that nothing in the game points at weakly, a window included, may go
  bool shown = MEM(U64, lists, 24) != MEM(U64, lists, 32) || MEM(U64, lists, 48) != MEM(U64, lists, 56) || MEM(U64, lists, 72) != MEM(U64, lists, 80);
  for (u64 at = MEM(U64, lists, 0); at != MEM(U64, lists, 8); at += 8) shown |= MEM(U64, at, 0) && MEM(U64, MEM(U64, at, 0), 8);
  if (shown) windows_first();
  real(c);
}
void wrap__ZN12TrainManager18applyStagedChangesEv(Ctx *c, Fn *real) {
  if (MEM(U8, c->x[0], 232) == 1) windows_first();
  real(c);
}
void wrap__ZN27IntrusiveListImplementationI12TrainStopTagvLb0ELb0EE4List17clear_and_disposeIZNS2_16clear_and_deleteEvEUlPT_E_EEvS4_(Ctx *c, Fn *real) {
  if (MEM(U64, c->x[0], 0) != c->x[0]) windows_first();
  real(c);
}
// Columns of a map chart, each with its first and last row: a new part may move them.
void wrap__ZN5Chart19getOrCreateSubChartERK13ChunkPosition(Ctx *c, Fn *real) {
  const u64 columns = c->x[0] + 24;
  const i32 x = MEM(I32, c->x[1], 0), y = MEM(I32, c->x[1], 4), from = MEM(I32, columns, 8);
  const u64 column = x >= from && x < MEM(I32, columns, 12) ? MEM(U64, columns, 0) + (u64)(x - from) * 16 : 0;
  if (!column || y < MEM(I32, column, 8) || y >= MEM(I32, column, 12) || !MEM(U64, MEM(U64, column, 0) + (u64)(y - MEM(I32, column, 8)) * 8, 0)) windows_first();
  real(c);
}
}
