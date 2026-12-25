{
  u64 from_ = x30 - @_ZN23GraphicsInterfaceOpenGL11drawIndexedERK12DrawBindingsP11VideoBufferS4_jj;
  if (from_ <= 0x138) {
    u64 options_ = MEM(U64, MEM(U64, @global, 0), 520);
    if (options_ && MEM(U8, options_, 1752) == 3 && MEM(U8, options_, 2072) == 3) {
      MEM(U64, MEM(U64, MEM(U64, @global, 0), 472), 152) = 5ull << 61;
      x1 = 0;
      x2 = 0;
      // the call would leave these with any value
      c->x[3] = c->x[4] = c->x[5] = c->x[6] = c->x[7] = c->x[8] = 0;
      c->v[0] = c->v[1] = c->v[2] = c->v[3] = c->v[4] = c->v[5] = c->v[6] = c->v[7] = (v128){};
      goto now_end;
    }
  }
}
