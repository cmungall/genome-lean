# Ungapped blocks and conservative unique-source assembly mapping.
import Base
import ./Coord.bend as C

type Block is Data:
  Block{src: C.Span, dst: C.Span, strand: C.Strand}

type Chain is Data:
  Chain{source: C.Space, target: C.Space, blocks: List<&2, Block>}

def source(b: Block) -> C.Span:
  Block{src, dst, strand} = b
  src

def target(b: Block) -> C.Span:
  Block{src, dst, strand} = b
  dst

def orientation(b: Block) -> C.Strand:
  Block{src, dst, strand} = b
  strand

def valid(+b: Block) -> Bool:
  C.region(source(b)) && C.region(target(b)) &&
    Nat.is_eq(C.spanLength(source(b)), C.spanLength(target(b)))

def inverse(b: Block) -> Block:
  Block{src, dst, strand} = b
  Block{dst, src, strand}

# Arithmetic helper; callers must check validity and source containment.
def mapContained(b: Block, +x: C.Span) -> C.Span:
  Block{+src, +dst, strand} = b
  match strand:
    case C.Plus{}:
      C.Span{C.spanSpace(dst), C.spanLo(dst) + (C.spanLo(x) - C.spanLo(src)),
        C.spanLo(dst) + (C.spanHi(x) - C.spanLo(src))}
    case C.Minus{}:
      C.Span{C.spanSpace(dst), C.spanHi(dst) - (C.spanHi(x) - C.spanLo(src)),
        C.spanHi(dst) - (C.spanLo(x) - C.spanLo(src))}

def mapSpanChecked(ok: Bool, b: Block, x: C.Span) -> Maybe<&2, C.Span>:
  match ok:
    case False{}: None{}
    case True{}: Some{mapContained(b, x)}

def mapSpan(+b: Block, +x: C.Span) -> Maybe<&2, C.Span>:
  mapSpanChecked(valid(b) && C.contains(source(b), x), b, x)

def validBlocks(bs: List<&2, Block>, +srcSpace: C.Space, +dstSpace: C.Space) -> Bool:
  match bs:
    case Nil{}: True{}
    case Con{+b, rest}:
      valid(b) && C.spaceEq(C.spanSpace(source(b)), srcSpace) &&
        C.spaceEq(C.spanSpace(target(b)), dstSpace) && validBlocks(rest, srcSpace, dstSpace)

def validChain(c: Chain) -> Bool:
  Chain{srcSpace, dstSpace, bs} = c
  validBlocks(bs, srcSpace, dstSpace)

def hitsBoundary(empty: Bool, b: Block, x: C.Span) -> Bool:
  match empty:
    case True{}: C.contains(source(b), x)
    case False{}: C.overlaps(source(b), x)

def keepHit(ok: Bool, b: Block, rest: List<&2, Block>) -> List<&2, Block>:
  match ok:
    case True{}: b <> rest
    case False{}: rest

def sourceHits(bs: List<&2, Block>, +x: C.Span) -> List<&2, Block>:
  match bs:
    case Nil{}: []
    case Con{+b, rest}:
      keepHit(hitsBoundary(Nat.is_eq(C.spanLength(x), 0n), b, x), b, sourceHits(rest, x))

def addCandidate(hit: Maybe<&2, C.Span>, rest: List<&2, C.Span>) -> List<&2, C.Span>:
  match hit:
    case None{}: rest
    case Some{x}: x <> rest

def candidates(bs: List<&2, Block>, +x: C.Span) -> List<&2, C.Span>:
  match bs:
    case Nil{}: []
    case Con{b, rest}: addCandidate(mapSpan(b, x), candidates(rest, x))

def uniqueHit(hits: List<&2, Block>, x: C.Span) -> Maybe<&2, C.Span>:
  match hits:
    case Con{b, Nil{}}: mapSpan(b, x)
    case _: None{}

def mapChainChecked(ok: Bool, c: Chain, +x: C.Span) -> Maybe<&2, C.Span>:
  match ok:
    case False{}: None{}
    case True{}:
      Chain{srcSpace, dstSpace, bs} = c
      uniqueHit(sourceHits(bs, x), x)

def mapChain(+c: Chain, +x: C.Span) -> Maybe<&2, C.Span>:
  Chain{+srcSpace, dstSpace, bs} = c
  mapChainChecked(validChain(c) && C.valid(x) && C.spaceEq(srcSpace, C.spanSpace(x)), c, x)
