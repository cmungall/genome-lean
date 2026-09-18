import VersoManual
import Genome.Seq.Base

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Reading Lean as a biologist" =>
%%%
tag := "introduction"
htmlSplit := .never
%%%

A biological model needs both objects and claims about those objects. Lean
lets us write a DNA sequence as data, a coordinate convention as definitions,
and a statement about sequence slicing as a proposition with a checked proof.
The proof establishes the proposition we wrote. Choosing whether that
proposition expresses the intended biology is still our responsibility.

# Definitions describe a model
%%%
tag := "intro-definitions"
%%%

The keyword `def` introduces a definition. A colon separates a name or argument
from its type, and `:=` gives its value or body. Here is a small predicate on
lengths:

```lean
def tutorialWholeCodons (length : Nat) : Prop :=
  length % 3 = 0
```

`Nat` means a nonnegative integer. `Prop` is the type of propositions: statements
that can have proofs. This definition says exactly that a length is divisible
by three. It says nothing about a start codon, a stop codon, the reading frame,
or whether an annotation is a complete coding sequence. Naming a predicate
does not add any biological assumptions to its definition.

The expression `tutorialWholeCodons 9` applies the predicate to one value.
To compute the underlying arithmetic condition, we can ask its decision procedure:

```lean (name := wholeCodonsOutput)
#eval decide (9 % 3 = 0)
```
```leanOutput wholeCodonsOutput
true
```

`#eval` runs code and displays its result. This manual checks that the displayed
output matches the result, so changing a definition can also break an outdated
example in the documentation.

# Theorems supply checked evidence
%%%
tag := "intro-theorems"
%%%

A `theorem` gives a name to a proved proposition. Its body can be a proof term,
or a tactic script beginning with `by`. Tactics construct proof terms, which
Lean checks.

```lean
theorem tutorialNineWholeCodons :
    tutorialWholeCodons 9 := by
  unfold tutorialWholeCodons
  decide

theorem tutorialTenNotWholeCodons :
    ¬ tutorialWholeCodons 10 := by
  unfold tutorialWholeCodons
  decide
```

The symbol `¬` means negation. These two theorems check one positive and one
negative case. `unfold` exposes the arithmetic in our definition. The `decide`
tactic evaluates a decision procedure and produces
evidence for a proposition that it can decide. It is useful for small concrete
examples. It does not invent missing assumptions or establish a different,
more general statement than the one in the theorem.

An anonymous `example` is also checked by Lean, but does not provide a reusable
named theorem. This manual uses named theorems for its proof examples so they
are retained in the compiled modules and included in the dependency audit.

# A function and a property of every input
%%%
tag := "intro-general-theorems"
%%%

The genomic library has a type `Genome.Base` with the four constructors `A`,
`C`, `G`, and `T`. Its complement function pairs adenine with thymine and
cytosine with guanine. We can use that function directly:

```lean (name := complementOutput)
#eval Genome.Base.complement Genome.Base.A
```
```leanOutput complementOutput
Genome.Base.T
```

Dot notation is another way to write the same application. For a base `b`,
`b.complement` means `Genome.Base.complement b`.

```lean
def tutorialComplementTwice (b : Genome.Base) :
    Genome.Base :=
  b.complement.complement

theorem tutorialDoubleComplementA :
    tutorialComplementTwice Genome.Base.A =
      Genome.Base.A := by
  rfl
```

`rfl` proves equality when both sides agree after unfolding definitions and
performing computation. Here both sides reduce to the constructor `A`.

Checking adenine alone does not establish a property of every base. A theorem
with an arbitrary argument does:

```lean
theorem tutorialDoubleComplement (b : Genome.Base) :
    tutorialComplementTwice b = b := by
  cases b <;> rfl
```

`cases b` considers all constructors of the type. The operator `<;>` applies
the next tactic to every resulting case. Because this alphabet has exactly
four constructors, these four cases cover every possible `Genome.Base`.
RNA bases and ambiguity codes are outside this type; the theorem does not
make claims about representations it does not contain.

The library already provides this result. We can reuse it through the
simplifier instead of repeating the four cases:

```lean
theorem tutorialDoubleComplementViaLibrary
    (b : Genome.Base) :
    tutorialComplementTwice b = b := by
  simp [tutorialComplementTwice]
```

`simp` rewrites using established simplification rules. The bracketed name
asks it to unfold our definition; the library's complement theorem then
removes the double complement. A declaration marked `@[simp]` registers such
a rule for later proofs.

# Invariants travel with data
%%%
tag := "intro-invariants"
%%%

Some library structures contain both ordinary data and proofs. A genomic
`Span S` contains endpoints and proofs that they are ordered and within the
coordinate space `S`. A `Sequence S` contains bases and a proof that their
length agrees with `S.length`. Functions receiving these structures can use
those facts without asking the caller to check them again.

This design is useful for trusted internal representations. An external file
can still contain malformed coordinates or inconsistent lengths; a parser
and validator must check that input before constructing the corresponding
proof-bearing values. A proof about an internal value does not automatically
validate the file from which someone intended to construct it.

# What the checks establish
%%%
tag := "intro-checks"
%%%

Concrete checked cases provide readable examples and regression coverage.
General theorems establish properties for all inputs satisfying their stated
conditions. Neither replaces reviewing the definitions and hypotheses: an
atom-balanced reaction need not be feasible in a cell, just as divisibility
by three does not establish a valid CDS annotation.

Run `just test` for the library and its domain-local examples. Run
`just docs` for the API reference and these tutorials, including the
documentation proof audit. The documentation tools are installed in a
separate Lake package, so using the biological library does not require them.
