// Stand-ins for the GPU, for the build's own runs of the game in Node
addToLibrary({
  $nullContext: () => {
    const limits = {
      0x0D33: 16384, // MAX_TEXTURE_SIZE
      0x8073: 2048, // MAX_3D_TEXTURE_SIZE
      0x88FF: 2048, // MAX_ARRAY_TEXTURE_LAYERS
      0x8872: 16, // MAX_TEXTURE_IMAGE_UNITS
      0x8B4D: 32, // MAX_COMBINED_TEXTURE_IMAGE_UNITS
      0x8869: 16, // MAX_VERTEX_ATTRIBS
      0x8A30: 65536, // MAX_UNIFORM_BLOCK_SIZE
      0x8A34: 256, // UNIFORM_BUFFER_OFFSET_ALIGNMENT
      0x1F00: 'none', // VENDOR
      0x1F01: 'none', // RENDERER
      0x1F02: 'WebGL 2.0', // VERSION
      0x8B8C: 'WebGL GLSL ES 3.00', // SHADING_LANGUAGE_VERSION
    };
    const calls = {
      getParameter: (name) => limits[name] ?? 0,
      getSupportedExtensions: () => ['WEBGL_compressed_texture_s3tc'],
      getExtension: (name) => (/s3tc/.test(name) ? {} : null),
      getShaderParameter: () => 1,
      getProgramParameter: (program, name) => +(name == 0x8B82), // LINK_STATUS
      getShaderInfoLog: () => '',
      getProgramInfoLog: () => '',
      getUniformBlockIndex: () => 0,
      getError: () => 0,
      checkFramebufferStatus: () => 0x8CD5, // FRAMEBUFFER_COMPLETE
    };
    if (process.env.TEXTURES) {
      const [fs, { createHash }] = ['fs', 'crypto'].map((m) => process.getBuiltinModule(m));
      const out = fs.openSync(process.env.TEXTURES, 'a');
      const log = (args, rows) => {
        const hash = createHash('md5');
        for (const row of rows) hash.update(row);
        fs.writeSync(out, `${args.join(' ')} ${hash.digest('hex')}\n`);
      };
      let rowLength = 0;
      calls.pixelStorei = (name, value) => { if (name == 0x0CF2) rowLength = value; }; // UNPACK_ROW_LENGTH
      const channels = { 0x1903: 1, 0x1906: 1, 0x1909: 1, 0x8227: 2, 0x1907: 3, 0x1908: 4, 0x8D94: 1, 0x8228: 2, 0x8D99: 4 };
      for (const [name, size] of [['texImage2D', 3], ['texSubImage2D', 4], ['texImage3D', 3], ['texSubImage3D', 5]]) {
        calls[name] = (...args) => {
          const i = args.findIndex((a) => ArrayBuffer.isView(a));
          if (i < 0) return;
          const heap = args[i].subarray(args[i + 1] ?? 0);
          const [w, h, d] = [args[size], args[size + 1], name.endsWith('3D') ? args[size + 2] : 1];
          const format = args[i - 2], n = channels[format];
          if (format == 0x1903) return; // RED: glyph pages, which depend on timing
          if (!n) throw new Error(`${name}: format ${format}`);
          const stride = (rowLength || w) * n;
          log([name, ...args.slice(0, i)], Array.from({ length: h * d }, (_, y) => heap.subarray(y * stride, y * stride + w * n)));
        };
      }
      for (const name of ['compressedTexImage2D', 'compressedTexSubImage2D', 'compressedTexImage3D', 'compressedTexSubImage3D']) {
        calls[name] = (...args) => {
          const i = args.findIndex((a) => ArrayBuffer.isView(a));
          if (i < 0) return;
          const [heap, at = 0, length = heap.length] = args.slice(i);
          log([name, ...args.slice(0, i)], [heap.subarray(at, at + length)]);
        };
      }
    }
    // Emscripten keeps its own current* fields on the context.
    return new Proxy(calls, {
      get: (own, name) => own[name] ?? (/^current/.test(name) ? undefined : /^(create|getUniformLocation)/.test(name) ? () => ({}) : () => null),
    });
  },
  // a device with Chromium's features and limits on a desktop GPU
  $nullDevice__deps: ['malloc', 'gex_wgsl_cache_dump', 'record_digest'],
  $nullDevice__postset: `if (!ENVIRONMENT_IS_PTHREAD && process.argv[2] == 'webgpu') nullDevice();`,
  $nullDevice: () => {
    const stub = (own = {}) => new Proxy(own, {
      get: (own, name) => own[name] ?? (typeof name == 'symbol' || name == 'then' ? undefined : () => stub()),
    });
    const texture = ({ size }) => {
      const [width, height = 1, depthOrArrayLayers = 1] = Array.isArray(size) ? size : [size.width, size.height, size.depthOrArrayLayers];
      return stub({ width, height, depthOrArrayLayers });
    };
    const per = (names, value) => Object.fromEntries(names.map((name) => [name, value]));
    Module.winkDevice = stub({
      features: new Set(['texture-compression-bc', 'texture-compression-bc-sliced-3d', 'depth32float-stencil8',
        'rg11b10ufloat-renderable', 'depth-clip-control', 'float32-filterable', 'float32-blendable', 'clip-distances',
        'dual-source-blending', 'timestamp-query', 'indirect-first-instance', 'texture-formats-tier1', 'texture-formats-tier2']),
      limits: {
        ...per(['maxTextureDimension1D', 'maxTextureDimension2D'], 16384),
        ...per(['maxTextureDimension3D', 'maxTextureArrayLayers'], 2048),
        ...per(['maxStorageBuffersPerShaderStage', 'maxStorageBuffersInVertexStage', 'maxStorageBuffersInFragmentStage', 'maxSamplersPerShaderStage'], 16),
        ...per(['maxStorageTexturesPerShaderStage', 'maxStorageTexturesInVertexStage', 'maxStorageTexturesInFragmentStage',
          'maxDynamicStorageBuffersPerPipelineLayout', 'maxColorAttachments', 'maxVertexBuffers'], 8),
        ...per(['minUniformBufferOffsetAlignment', 'minStorageBufferOffsetAlignment'], 32),
        ...per(['maxComputeInvocationsPerWorkgroup', 'maxComputeWorkgroupSizeX', 'maxComputeWorkgroupSizeY'], 1024),
        ...per(['maxBufferSize', 'maxStorageBufferBindingSize'], 2 ** 31),
        maxBindGroups: 4, maxBindGroupsPlusVertexBuffers: 24, maxBindingsPerBindGroup: 1000,
        maxUniformBuffersPerShaderStage: 12, maxInterStageShaderVariables: 28, maxVertexAttributes: 30,
        maxDynamicUniformBuffersPerPipelineLayout: 10, maxSampledTexturesPerShaderStage: 48,
        maxColorAttachmentBytesPerSample: 128, maxComputeWorkgroupSizeZ: 64, maxComputeWorkgroupStorageSize: 65536,
        maxComputeWorkgroupsPerDimension: 65535, maxUniformBufferBindingSize: 65536, maxVertexBufferArrayStride: 2048,
      },
      adapterInfo: { vendor: '', architecture: '', device: '', description: '', subgroupMinSize: 0, subgroupMaxSize: 0 },
      lost: new Promise(() => {}),
      queue: stub({ onSubmittedWorkDone: async () => {} }),
      popErrorScope: async () => null,
      createBuffer: ({ size }) => stub({
        size, mapState: 'unmapped', mapAsync: async () => {}, getMappedRange: (at = 0, n = size - at) => new ArrayBuffer(n),
      }),
      createTexture: texture,
      createShaderModule: () => stub({ getCompilationInfo: async () => ({ messages: [] }) }),
      createRenderPipelineAsync: async () => stub(),
      createComputePipelineAsync: async () => stub(),
    });
    const size = [1280, 720];
    Module.winkCanvas = { getContext: () => stub({ getCurrentTexture: () => texture({ size }) }) };
    Object.defineProperty(navigator, 'gpu', { value: { wgslLanguageFeatures: new Set(), getPreferredCanvasFormat: () => 'bgra8unorm' } });
    process.on('SIGTERM', () => {
      const length = _malloc(4);
      const blob = {{{ from64Expr("_gex_wgsl_cache_dump(0, " + to64('length') + ")") }}};
      const n = {{{ makeGetValue('length', 0, 'u32') }}};
      const sum = new BigUint64Array([_record_digest({{{ to64('blob') }}}, n)]);
      process.getBuiltinModule('fs').writeFileSync(process.env.SHADERS, new Uint8Array([...new Uint8Array(sum.buffer), ...HEAPU8.slice(blob, blob + n)]));
      process.exit();
    });
  },
  emscripten_webgl_create_context__deps: ['$GL', '$nullContext', '$nullDevice'],
  emscripten_webgl_create_context: (target, attributes) => GL.registerContext(nullContext(), { majorVersion: 2, enableExtensionsByDefault: true }),
  emscripten_set_canvas_element_size: (target, width, height) => 0,
  emscripten_get_element_css_size: (target, width, height) => -1,
  gl_frame: (vsync) => {},
  emscripten_sample_gamepad_data: () => 0,
  emscripten_get_num_gamepads: () => 0,
  emscripten_set_gamepadconnected_callback_on_thread: (data, capture, callback, thread) => 0,
  emscripten_set_gamepaddisconnected_callback_on_thread: (data, capture, callback, thread) => 0,
});
