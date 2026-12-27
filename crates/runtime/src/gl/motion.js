addToLibrary({
  gl_camera__proxy: 'async',
  gl_camera__deps: ['$WINK', '$cameraFrames'],
  gl_camera: (x, y, zoom, w, h, surface, tick) => {
    if (ENVIRONMENT_IS_NODE) return;
    WINK.camera ??= cameraFrames(Module.winkCanvas, WINK);
    WINK.camera({ x, y, zoom, w, h, surface, tick });
  },

  $cameraFrames__deps: ['$cameraPipeline'],
  $cameraFrames: (canvas, wink) => {
    const context = canvas.getContext('webgpu');
    if (!context?.getConfiguration) return () => {};
    const pace = wink.afterFrame;
    let next, last, gpu, refresh, busy, probing, disabled;
    let retry = 0;
    const reset = () => { last = next = null; };
    const slow = () => {
      reset();
      retry = performance.now() + 500;
      refresh = 0;
    };
    const disable = (error) => {
      if (disabled) return;
      disabled = true;
      reset();
      wink.afterFrame = pace;
      gpu?.destroy();
      console.warn('Extra frames disabled:', error);
    };
    const done = (queue, start) => {
      busy = true;
      queue.onSubmittedWorkDone().then(() => {
        busy = false;
        if (performance.now() - start > refresh * 0.8) slow();
      }, disable);
    };
    const step = (a, b) => a && a.zoom === b.zoom && a.surface === b.surface &&
      a.w === b.w && a.h === b.h && ((b.tick - a.tick) >>> 0) === 1 &&
      Math.max(Math.abs(b.x - a.x), Math.abs(b.y - a.y)) <= 32;
    const visible = (v) => !document.hidden && v && v.w > 0 && v.h > 0 && v.w === canvas.width && v.h === canvas.height;
    const present = (frames) => {
      const a = last, b = next;
      reset();
      if (frames !== 1 || !visible(b) || b.surface < 0 || !(b.zoom > 0)) return;
      b.time = performance.now();
      last = b;
      if (!step(a, b) || b.time < retry || navigator.scheduling?.isInputPending?.()) return;
      const dt = b.time - a.time;
      b.dx = b.x - a.x;
      b.dy = b.y - a.y;
      if (dt < 10 || dt > 26 || Math.max(Math.abs(b.dx), Math.abs(b.dy)) < 2) return;
      if (!refresh) {
        if (probing) return;
        probing = true;
        requestAnimationFrame((t) => requestAnimationFrame((u) => {
          probing = false;
          refresh = u - t;
          if (refresh > 18 || refresh < 3 || refresh > dt * 0.75) slow();
        }));
        return;
      }
      if (refresh > dt * 0.75 || busy) return slow();
      const config = context.getConfiguration();
      if (!config || !(config.usage & GPUTextureUsage.RENDER_ATTACHMENT)) return;
      if (!gpu || !gpu.matches(config, b)) {
        gpu?.destroy();
        gpu = cameraPipeline(config, b, disable);
        done(config.device.queue, b.time);
        return;
      }
      if (!gpu.ready) return;
      b.slot = a.slot === 0 ? 1 : 0;
      gpu.capture(canvas, b.slot);
      done(config.device.queue, b.time);
      if (a.slot == null || Math.abs(b.dx - a.dx) > 1 || Math.abs(b.dy - a.dy) > 1) return;
      // The first refresh belongs to the game. Aim for the refresh nearest half a tick later.
      requestAnimationFrame((t) => {
        if (last !== b) return;
        let remaining = Math.round(dt / (2 * refresh));
        requestAnimationFrame(function predict(u) {
          if (last !== b || !visible(b) || navigator.scheduling?.isInputPending?.()) return;
          const start = performance.now();
          if (u - t > refresh * 1.25 || start - b.time > dt + 2) return slow();
          if (--remaining > 0) {
            t = u;
            return requestAnimationFrame(predict);
          }
          if (busy) return slow();
          try {
            if (!gpu.matches(context.getConfiguration(), b)) return;
            gpu.draw(context, b);
            done(config.device.queue, start);
          } catch (e) {
            disable(e);
          }
        });
      });
    };

    document.addEventListener('visibilitychange', () => {
      reset();
      gpu?.destroy();
      gpu = null;
    });
    for (const event of ['pointerdown', 'pointerup', 'wheel', 'keydown', 'keyup', 'blur'])
      addEventListener(event, (e) => { if (!e.repeat) reset(); }, { capture: true, passive: true });
    // wink calls this on the canvas thread immediately after submitting its copy.
    wink.afterFrame = (frames, wake) => {
      pace(frames, wake);
      try {
        present(frames);
      } catch (e) {
        disable(e);
      }
    };
    return (view) => {
      if (disabled || !visible(view)) return;
      if (last && !step(last, view)) reset();
      next = view;
    };
  },

  $cameraPipeline: ({ device, format }, { w, h }, disable) => {
    const module = device.createShaderModule({ code: `
      @group(0) @binding(0) var previous: texture_2d<f32>;
      @group(0) @binding(1) var latest: texture_2d<f32>;
      @group(0) @binding(2) var<uniform> delta: vec2i;
      @vertex fn vertex(@builtin(vertex_index) i: u32) -> @builtin(position) vec4f {
        return vec4f(vec2f(f32(i & 1u), f32(i >> 1u)) * 4.0 - 1.0, 0.0, 1.0);
      }
      fn follows(p: vec2i, rgb: vec3f) -> bool {
        let fixed = abs(rgb - textureLoad(previous, p, 0).rgb);
        let moved = abs(rgb - textureLoad(previous, p + delta, 0).rgb);
        return all(moved < vec3f(0.06)) && dot(moved, moved) * 2.0 < dot(fixed, fixed);
      }
      @fragment fn fragment(@builtin(position) position: vec4f) -> @location(0) vec4f {
        let p = vec2i(position.xy);
        let pixel = textureLoad(latest, p, 0);
        let sampleAt = p + delta / vec2i(2);
        let edge = sampleAt + delta;
        if (any(edge < vec2i(0)) || any(edge >= vec2i(textureDimensions(latest)))) { return pixel; }
        let source = textureLoad(latest, sampleAt, 0);
        if (follows(p, pixel.rgb) && follows(sampleAt, source.rgb)) { return source; }
        return pixel;
      }` });
    const size = [w, h];
    const usage = GPUTextureUsage.COPY_DST | GPUTextureUsage.TEXTURE_BINDING | GPUTextureUsage.RENDER_ATTACHMENT;
    const groups = [];
    let pipeline, retired;
    device.pushErrorScope('out-of-memory');
    const images = [0, 1].map(() => device.createTexture({ size, format, usage }));
    const delta = device.createBuffer({ size: 8, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.UNIFORM });
    const allocated = device.popErrorScope();
    const compiled = device.createRenderPipelineAsync({
      layout: 'auto', vertex: { module }, fragment: { module, targets: [{ format }] },
    });
    Promise.all([allocated, compiled]).then(([error, result]) => {
      if (retired) return;
      if (error) return disable(error);
      pipeline = result;
      for (const i of [0, 1]) groups.push(device.createBindGroup({
        layout: pipeline.getBindGroupLayout(0),
        entries: [
          { binding: 0, resource: images[1 - i].createView() },
          { binding: 1, resource: images[i].createView() },
          { binding: 2, resource: { buffer: delta } },
        ],
      }));
    }).catch((error) => { if (!retired) disable(error); });
    return {
      get ready() { return groups.length === 2; },
      matches: (c, b) => c?.device === device && c.format === format && b.w === w && b.h === h,
      capture: (source, slot) => device.queue.copyExternalImageToTexture({ source }, { texture: images[slot] }, size),
      draw: (ctx, b) => {
        device.queue.writeBuffer(delta, 0, new Int32Array([b.dx, b.dy]));
        const encoder = device.createCommandEncoder();
        const pass = encoder.beginRenderPass({ colorAttachments: [{
          view: ctx.getCurrentTexture().createView(), loadOp: 'clear', storeOp: 'store',
        }] });
        pass.setPipeline(pipeline);
        pass.setBindGroup(0, groups[b.slot]);
        pass.draw(3);
        pass.end();
        device.queue.submit([encoder.finish()]);
      },
      destroy: () => {
        retired = true;
        for (const image of images) image.destroy();
        delta.destroy();
      },
    };
  },
});
