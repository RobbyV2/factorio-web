{
  u64 from_ = x30 - @_ZN23GraphicsInterfaceOpenGL11drawIndexedERK12DrawBindingsP11VideoBufferS4_jj;
  if (from_ == 0xf4 || from_ == 0x138) {
    u64 options_ = MEM(U64, MEM(U64, @global, 0), 520);
    if (options_ && MEM(U8, options_, 1752) == 3 && MEM(U8, options_, 2072) == 3) {
      MEM(U64, MEM(U64, MEM(U64, @global, 0), 472), 152) = 5ull << 61;
      x0 = 0;
      x1 = 1;
      x2 = 0;
      goto now_end;
    }
  }
}
