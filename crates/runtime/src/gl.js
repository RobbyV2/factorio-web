addToLibrary({
#if MEMORY64
  // WebGL2 client offsets count elements in a view and fit a GLuint.
  // Buffer uploads are frequent. Reuse a window covering the requested
  // bytes, including requests crossing a 4 GiB boundary, until memory grows.
  $glBufferView__deps: ['$GL'],
  $glBufferView: (data, size) => {
    const heap = HEAPU8;
    // A length of 2^32 would wrap to zero, meaning "the entire view".
    if (size < 0 || size > 0xffffffff || data < 0 || data + size > heap.length) {
      GL.recordError({{{ cDefs.GL_INVALID_VALUE }}});
      return null;
    }
    if (heap.length <= 0xffffffff) return heap;
    const view = glBufferView.last;
    if (view?.buffer === heap.buffer && data >= view.byteOffset && data + size <= view.byteOffset + view.length)
      return view;
    const base = size <= 0x80000000 ? data - data % 0x80000000 : data;
    return glBufferView.last = heap.subarray(base, base + 0xffffffff);
  },
  emscripten_glBufferData__deps: ['$GL', '$glBufferView'],
  emscripten_glBufferData: (target, size, data, usage) => {
    const ctx = GL.currentContext.GLctx;
    if (!data || !size) return ctx.bufferData(target, size, usage);
    const src = glBufferView(data, size);
    if (src) ctx.bufferData(target, src, usage, data - src.byteOffset, size);
  },
  emscripten_glBufferSubData__deps: ['$GL', '$glBufferView'],
  emscripten_glBufferSubData: (target, offset, size, data) => {
    if (!size) return;
    const src = glBufferView(data, size);
    if (src) GL.currentContext.GLctx.bufferSubData(target, offset, src, data - src.byteOffset, size);
  },
  emscripten_glGetBufferSubData__deps: ['$GL', '$glBufferView'],
  emscripten_glGetBufferSubData: (target, offset, size, data) => {
    if (!data) return GL.recordError({{{ cDefs.GL_INVALID_VALUE }}});
    if (!size) return;
    const dst = glBufferView(data, size);
    if (dst) GL.currentContext.GLctx.getBufferSubData(target, offset, dst, data - dst.byteOffset, size);
  },

  // Keep byte offsets into pixel buffers numeric. For a CPU pointer let
  // WebGL compute the transfer extent from format, dimensions and row skips.
  $glPixelView__deps: ['$heapObjectForWebGLType'],
  $glPixelView: (type, ptr) => {
    const heap = heapObjectForWebGLType(type);
    const index = Math.floor(ptr / heap.BYTES_PER_ELEMENT);
    return heap.subarray(index, index + Math.floor(0xffffffff / heap.BYTES_PER_ELEMENT));
  },
  $glUnpack__deps: ['$glPixelView'],
  $glUnpack: (ctx, type, ptr) => ctx.currentPixelUnpackBufferBinding ? ptr : ptr ? glPixelView(type, ptr) : null,
  emscripten_glTexImage2D__deps: ['$GL', '$glUnpack'],
  emscripten_glTexImage2D: (target, level, internal, w, h, border, format, type, data) => {
    const ctx = GL.currentContext.GLctx;
    ctx.texImage2D(target, level, internal, w, h, border, format, type, glUnpack(ctx, type, data));
  },
  emscripten_glTexSubImage2D__deps: ['$GL', '$glUnpack'],
  emscripten_glTexSubImage2D: (target, level, x, y, w, h, format, type, data) => {
    const ctx = GL.currentContext.GLctx;
    ctx.texSubImage2D(target, level, x, y, w, h, format, type, glUnpack(ctx, type, data));
  },
  emscripten_glTexImage3D__deps: ['$GL', '$glUnpack'],
  emscripten_glTexImage3D: (target, level, internal, w, h, d, border, format, type, data) => {
    const ctx = GL.currentContext.GLctx;
    ctx.texImage3D(target, level, internal, w, h, d, border, format, type, glUnpack(ctx, type, data));
  },
  emscripten_glTexSubImage3D__deps: ['$GL', '$glUnpack'],
  emscripten_glTexSubImage3D: (target, level, x, y, z, w, h, d, format, type, data) => {
    const ctx = GL.currentContext.GLctx;
    ctx.texSubImage3D(target, level, x, y, z, w, h, d, format, type, glUnpack(ctx, type, data));
  },
  emscripten_glReadPixels__deps: ['$GL', '$glPixelView'],
  emscripten_glReadPixels: (x, y, w, h, format, type, data) => {
    const ctx = GL.currentContext.GLctx;
    ctx.readPixels(x, y, w, h, format, type, ctx.currentPixelPackBufferBinding ? data : glPixelView(type, data));
  },

  // WebGL2 can reject a compressed upload from a >4 GiB view even when
  // its source offset fits a GLuint. Pass only the blocks being uploaded.
  emscripten_glCompressedTexImage2D__deps: ['$GL'],
  emscripten_glCompressedTexImage2D: (target, level, format, w, h, border, size, data) => {
    const ctx = GL.currentContext.GLctx;
    if (ctx.currentPixelUnpackBufferBinding)
      ctx.compressedTexImage2D(target, level, format, w, h, border, size, data);
    else ctx.compressedTexImage2D(target, level, format, w, h, border, HEAPU8.subarray(data, data + size));
  },
  emscripten_glCompressedTexSubImage2D__deps: ['$GL'],
  emscripten_glCompressedTexSubImage2D: (target, level, x, y, w, h, format, size, data) => {
    const ctx = GL.currentContext.GLctx;
    if (ctx.currentPixelUnpackBufferBinding)
      ctx.compressedTexSubImage2D(target, level, x, y, w, h, format, size, data);
    else ctx.compressedTexSubImage2D(target, level, x, y, w, h, format, HEAPU8.subarray(data, data + size));
  },
  emscripten_glCompressedTexImage3D__deps: ['$GL'],
  emscripten_glCompressedTexImage3D: (target, level, format, w, h, d, border, size, data) => {
    const ctx = GL.currentContext.GLctx;
    if (ctx.currentPixelUnpackBufferBinding)
      ctx.compressedTexImage3D(target, level, format, w, h, d, border, size, data);
    else ctx.compressedTexImage3D(target, level, format, w, h, d, border, HEAPU8.subarray(data, data + size));
  },
  emscripten_glCompressedTexSubImage3D__deps: ['$GL'],
  emscripten_glCompressedTexSubImage3D: (target, level, x, y, z, w, h, d, format, size, data) => {
    const ctx = GL.currentContext.GLctx;
    if (ctx.currentPixelUnpackBufferBinding)
      ctx.compressedTexSubImage3D(target, level, x, y, z, w, h, d, format, size, data);
    else ctx.compressedTexSubImage3D(target, level, x, y, z, w, h, d, format, HEAPU8.subarray(data, data + size));
  },
#endif
  // Suspends the game's thread (JSPI) until its next animation frame, when the browser shows the WebGL2 frame, or for
  // 100 ms in a hidden page, which has none. 'auto' holds a runtime keepalive meanwhile: without one, the first call
  // the thread's event loop runs ends the thread.
  gl_frame__async: 'auto',
  gl_frame: () => new Promise((resolve) => {
    const frame = requestAnimationFrame(() => {
      clearTimeout(timer);
      resolve();
    });
    const timer = setTimeout(() => {
      cancelAnimationFrame(frame);
      resolve();
    }, 100);
  }),
  // Copies of the atlas levels the game uploads, 790 MB, for it to save. They stay out of wasm memory, which would
  // keep their size for good. Without room for them the game saves nothing.
  $glCopies: 'new Map()',
  gl_keep__deps: ['$glCopies'],
  gl_keep__sig: 'iiipppppp',
  gl_keep: (texture, level, size, at, row, width, data, len) => {
    const key = texture * 32 + level;
    let copy = glCopies.get(key);
    try {
      if (!copy) glCopies.set(key, (copy = new Uint8Array(size)));
    } catch {
      glCopies.clear();
      return 0;
    }
    for (let i = 0; i < len; i += width, at += row) copy.set(HEAPU8.subarray(data + i, data + Math.min(i + width, len)), at);
    return 1;
  },
  gl_kept__deps: ['$glCopies'],
  gl_kept__sig: 'iiip',
  gl_kept: (texture, level, data) => {
    const key = texture * 32 + level;
    const copy = glCopies.get(key);
    if (copy) HEAPU8.set(copy, data);
    return +glCopies.delete(key);
  },
  gl_forget__deps: ['$glCopies'],
  gl_forget: () => glCopies.clear(),
  gl_invalid_operation__deps: ['$GL'],
  gl_invalid_operation: () => GL.recordError({{{ cDefs.GL_INVALID_OPERATION }}}),
  gl_color_mask_i__deps: ['$GL'],
  gl_color_mask_i: (i, r, g, b, a) =>
    GL.currentContext.GLctx.getExtension('OES_draw_buffers_indexed').colorMaskiOES(i, !!r, !!g, !!b, !!a),
});
