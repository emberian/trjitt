// Included from GLSL and C. Units are 32-bit words unless otherwise noted.
#define TX_WORDS 72
#define META_WORDS 24
#define FRAME_WORDS(metas, lines, pages)                                       \
  (96 + 48 * (metas) + 416 + 128 + 704 + 272 + 20 * (lines) + 256 +            \
   1056 * (pages))
#define SMALL_FRAME FRAME_WORDS(16, 32, 12)
#define DIRECT_FRAME FRAME_WORDS(16, 32, 72)
#define FULL_FRAME FRAME_WORDS(64, 2048, 128)
#define QUOTE_FRAME FRAME_WORDS(64, 512, 32)
