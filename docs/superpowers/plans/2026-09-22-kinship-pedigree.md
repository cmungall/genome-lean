# Kinship Pedigree Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add a `Kinship` domain that models a pedigree as a genetic parentage graph with an acyclicity witness, derives family relations from it with proofs, interprets the KIN v1 biological vocabulary over those relations, and checks everything by `decide` on small example families.

**Architecture:** One structure, `Kinship.Pedigree Ind`, holds optional egg and sperm parents, a generation witness, and optional birth and zygote labels. Four library modules derive relations from it (parentage, ancestry, sibling/grandparent/cousin relations, multiple births); a `KIN` layer maps terms to relations in the style of `Genome/SO`; example modules check expected values with `decide`. Nothing imports `Genome` or `Biochemistry`.

**Tech Stack:** Lean 4.24.0, Mathlib v4.24.0 (pinned in `lake-manifest.json`), Lake, `just test` (`scripts/check.sh`). All code below was compiled against the pinned toolchain before this plan was written; the proofs are known to work as given.

**Spec:** `docs/superpowers/specs/2026-09-22-kinship-pedigree-design.md`. One deviation: the two zygote proof fields quantify over individuals only (`∀ a b, zygote a ≠ none → zygote a = zygote b → …`) rather than over a zygote label `z : Nat`, so that `decide` can discharge them over a finite type. The meaning is identical.

**Conventions you must follow** (from `AGENTS.md`):
- Two-space indentation, four-space continuation lines, lines under 100 characters.
- `UpperCamelCase` for types, modules and Prop-valued relations; `lowerCamelCase` for functions.
- Every public definition gets a `/-- … -/` docstring; every module starts with a `/-! … -/` overview.
- Compiler warnings are errors. An unused pattern variable fails the build; use `_`.
- Never `sorry`, `admit`, `native_decide`, `decide +native`, or a new `axiom`.
- Every new `.lean` file must be imported directly in `Tests/All.lean` in the same commit that creates it, or `just test` fails.

**Commands:**
- Build one module: `lake build +Kinship.Pedigree` (the `+` prefix names a module).
- Full verification: `just test` (runs `scripts/check.sh`: source grep, full build, axiom audit). Takes about a minute with a warm cache. Expected final lines:
  ```
  Build completed successfully (N jobs).
  Audited N declarations across N first-party modules; only standard Lean axioms are used.
  ```
- If `lake` is not on `PATH`, `just` adds `~/.elan/bin` itself; for direct `lake` calls use `export PATH="$PATH:$HOME/.elan/bin"`.

---

### Task 1: Register the `Kinship` library

**Files:**
- Modify: `lakefile.toml`
- Create: `Kinship.lean`
- Modify: `Tests/All.lean`

- [ ] **Step 1: Add the library to `lakefile.toml`**

Replace the `defaultTargets` line and append a library block so the file reads:

```toml
name = "genomelean"
version = "0.1.0"
defaultTargets = ["Genome", "Biochemistry", "Kinship", "GenomeLean", "Tests"]

[leanOptions]
warningAsError = true

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "v4.24.0"

[[lean_lib]]
name = "Genome"
globs = ["Genome", "Genome.+"]

[[lean_lib]]
name = "Biochemistry"
globs = ["Biochemistry", "Biochemistry.+"]

[[lean_lib]]
name = "Kinship"
globs = ["Kinship", "Kinship.+"]

[[lean_lib]]
name = "GenomeLean"

[[lean_lib]]
name = "Tests"
globs = ["Tests.+"]
```

- [ ] **Step 2: Create the root module `Kinship.lean`**

```lean
/-! Public kinship library. Checked usage examples are collected by `Tests.All`. -/
```

(Imports are added as each module lands.)

- [ ] **Step 3: Import it from `Tests/All.lean`**

Insert after the `import Biochemistry.Examples.ATPHydrolysis` line:

```lean
import Kinship
```

- [ ] **Step 4: Verify**

Run: `just test`
Expected: ends with `Audited 1896 declarations across 32 first-party modules; only standard Lean axioms are used.` (32 modules, up from 31).

- [ ] **Step 5: Commit**

```bash
git add lakefile.toml Kinship.lean Tests/All.lean
git commit -m "Register the Kinship library

Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>"
```

---

### Task 2: Core structure and parent relations

**Files:**
- Create: `Kinship/Pedigree.lean`
- Modify: `Kinship.lean`, `Tests/All.lean`

- [ ] **Step 1: Create `Kinship/Pedigree.lean`**

```lean
import Mathlib.Tactic

/-!
# Pedigrees as genetic parentage graphs

A `Pedigree` records, for each individual of a caller-supplied type, an optional egg
parent and an optional sperm parent, together with a `generation` function that
strictly increases from parent to child. That witness rules out cycles by
construction and is decidable over a finite individual type.

Design choices for generality: unknown parents are `none`; the egg and sperm parent
may be the same individual, so selfing pedigrees are representable; nothing refers
to sex. Multiple-birth data is optional (`Kinship.MultipleBirth`).

The GA4GH Pedigree Standard v1 draft and the KIN ontology v1 draft are the source of
requirements; `Kinship.KIN` interprets KIN terms over the relations derived here.
-/

namespace Kinship

/-- A genetic pedigree over individuals `Ind`. `birth` and `zygote` label multiple-birth
events and zygotes; `none` means unknown or not recorded. A shared zygote forces a shared
birth and identical genetic parents. A shared birth forces neither, because embryo
transfer can produce multiple-birth siblings with different genetic parents. -/
structure Pedigree (Ind : Type*) where
  eggParent : Ind → Option Ind
  spermParent : Ind → Option Ind
  generation : Ind → Nat
  birth : Ind → Option Nat
  zygote : Ind → Option Nat
  eggParent_generation : ∀ c p, eggParent c = some p → generation p < generation c
  spermParent_generation : ∀ c p, spermParent c = some p → generation p < generation c
  zygote_birth : ∀ a b, zygote a ≠ none → zygote a = zygote b →
    birth a = birth b ∧ birth a ≠ none
  zygote_parents : ∀ a b, zygote a ≠ none → zygote a = zygote b →
    eggParent a = eggParent b ∧ spermParent a = spermParent b

namespace Pedigree

variable {Ind : Type*} (P : Pedigree Ind)

/-- `p` contributed the egg from which `c` developed. -/
def EggParentOf (p c : Ind) : Prop := P.eggParent c = some p

/-- `p` contributed the sperm from which `c` developed. -/
def SpermParentOf (p c : Ind) : Prop := P.spermParent c = some p

/-- `p` is a genetic parent of `c`, in either role. -/
def ParentOf (p c : Ind) : Prop := P.EggParentOf p c ∨ P.SpermParentOf p c

/-- The converse of `ParentOf`, in the subject-to-object order used by KIN. -/
def ChildOf (c p : Ind) : Prop := P.ParentOf p c

/-- An individual with no recorded parent. -/
def Founder (x : Ind) : Prop := P.eggParent x = none ∧ P.spermParent x = none

section
variable [DecidableEq Ind]

instance (p c : Ind) : Decidable (P.EggParentOf p c) := inferInstanceAs (Decidable (_ = _))
instance (p c : Ind) : Decidable (P.SpermParentOf p c) := inferInstanceAs (Decidable (_ = _))
instance (p c : Ind) : Decidable (P.ParentOf p c) := inferInstanceAs (Decidable (_ ∨ _))
instance (c p : Ind) : Decidable (P.ChildOf c p) := inferInstanceAs (Decidable (P.ParentOf p c))
instance (x : Ind) : Decidable (P.Founder x) := inferInstanceAs (Decidable (_ ∧ _))

end

/-- Each individual has at most one egg parent. -/
theorem eggParentOf_unique {p q c : Ind} (hp : P.EggParentOf p c) (hq : P.EggParentOf q c) :
    p = q := by
  unfold EggParentOf at hp hq
  rw [hp] at hq
  exact Option.some.inj hq

/-- Each individual has at most one sperm parent. -/
theorem spermParentOf_unique {p q c : Ind} (hp : P.SpermParentOf p c)
    (hq : P.SpermParentOf q c) : p = q := by
  unfold SpermParentOf at hp hq
  rw [hp] at hq
  exact Option.some.inj hq

theorem parentOf_generation_lt {p c : Ind} (h : P.ParentOf p c) :
    P.generation p < P.generation c := by
  rcases h with h | h
  · exact P.eggParent_generation c p h
  · exact P.spermParent_generation c p h

theorem parentOf_irrefl (x : Ind) : ¬ P.ParentOf x x :=
  fun h => lt_irrefl _ (P.parentOf_generation_lt h)

theorem parentOf_asymm {p c : Ind} (h : P.ParentOf p c) : ¬ P.ParentOf c p :=
  fun h' => lt_asymm (P.parentOf_generation_lt h) (P.parentOf_generation_lt h')

theorem founder_not_child {x p : Ind} (hx : P.Founder x) : ¬ P.ParentOf p x := by
  rintro (h | h)
  · simp [EggParentOf, hx.1] at h
  · simp [SpermParentOf, hx.2] at h

end Pedigree
end Kinship
```

- [ ] **Step 2: Register the module**

`Kinship.lean` becomes:

```lean
import Kinship.Pedigree

/-! Public kinship library. Checked usage examples are collected by `Tests.All`. -/
```

In `Tests/All.lean`, after `import Kinship` add:

```lean
import Kinship.Pedigree
```

- [ ] **Step 3: Build the module**

Run: `lake build +Kinship.Pedigree`
Expected: `Build completed successfully` with no warnings.

- [ ] **Step 4: Run the full verification**

Run: `just test`
Expected: success; the audit line reports 33 first-party modules.

- [ ] **Step 5: Commit**

```bash
git add Kinship/Pedigree.lean Kinship.lean Tests/All.lean
git commit -m "Add Kinship.Pedigree with genetic parentage and an acyclicity witness

Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>"
```

---

### Task 3: Ancestry, executable search, and consanguinity

**Files:**
- Create: `Kinship/Ancestry.lean`
- Modify: `Kinship.lean`, `Tests/All.lean`

- [ ] **Step 1: Create `Kinship/Ancestry.lean`**

```lean
import Kinship.Pedigree
import Mathlib.Logic.Relation

/-!
# Ancestry

`AncestorOf` is the transitive closure of `ParentOf`. `ancestorSearch` is an executable
fuel-bounded search, written by structural recursion on the fuel because definitions
by well-founded recursion do not reduce under `decide`. `ancestorSearch_iff` proves the
search agrees with the closure once the fuel reaches the descendant's generation, which
gives decidability. `Consanguineous` means two distinct individuals with a common
ancestor-or-self.
-/

namespace Kinship
namespace Pedigree

variable {Ind : Type*} (P : Pedigree Ind)

/-- `a` is a strict ancestor of `c`: a nonempty chain of parent links. -/
def AncestorOf (a c : Ind) : Prop := Relation.TransGen P.ParentOf a c

theorem parentOf_ancestorOf {a c : Ind} (h : P.ParentOf a c) : P.AncestorOf a c :=
  Relation.TransGen.single h

theorem ancestorOf_trans {a b c : Ind} (h₁ : P.AncestorOf a b) (h₂ : P.AncestorOf b c) :
    P.AncestorOf a c :=
  Relation.TransGen.trans h₁ h₂

theorem ancestorOf_generation_lt {a c : Ind} (h : P.AncestorOf a c) :
    P.generation a < P.generation c := by
  induction h with
  | single h => exact P.parentOf_generation_lt h
  | tail _ h ih => exact lt_trans ih (P.parentOf_generation_lt h)

theorem ancestorOf_irrefl (x : Ind) : ¬ P.AncestorOf x x :=
  fun h => lt_irrefl _ (P.ancestorOf_generation_lt h)

theorem ancestorOf_asymm {a c : Ind} (h : P.AncestorOf a c) : ¬ P.AncestorOf c a :=
  fun h' => lt_asymm (P.ancestorOf_generation_lt h) (P.ancestorOf_generation_lt h')

/-- An ancestor is a parent or an ancestor of a parent. -/
theorem ancestorOf_iff_parentOf_or {a c : Ind} :
    P.AncestorOf a c ↔ P.ParentOf a c ∨ ∃ p, P.ParentOf p c ∧ P.AncestorOf a p := by
  constructor
  · intro h
    cases h with
    | single h => exact Or.inl h
    | tail h₁ h₂ => exact Or.inr ⟨_, h₂, h₁⟩
  · rintro (h | ⟨p, hp, ha⟩)
    · exact Relation.TransGen.single h
    · exact Relation.TransGen.tail ha hp

theorem founder_no_ancestor {x a : Ind} (hx : P.Founder x) : ¬ P.AncestorOf a x := by
  intro h
  rcases P.ancestorOf_iff_parentOf_or.mp h with h | ⟨p, hp, _⟩
  · exact P.founder_not_child hx h
  · exact P.founder_not_child hx hp

section
variable [Fintype Ind] [DecidableEq Ind]

/-- Fuel-bounded search for `a` among the ancestors of `c`. Structural recursion on the
fuel lets the kernel evaluate it inside `decide`. -/
def ancestorSearch : Nat → Ind → Ind → Bool
  | 0, _, _ => false
  | n + 1, a, c =>
      decide (P.ParentOf a c) || decide (∃ p, P.ParentOf p c ∧ ancestorSearch n a p = true)

/-- With fuel at least the descendant's generation, the search is exact. -/
theorem ancestorSearch_iff {a : Ind} : ∀ {fuel : Nat} {c : Ind}, P.generation c ≤ fuel →
    (P.ancestorSearch fuel a c = true ↔ P.AncestorOf a c)
  | 0, c, hc => by
      simp only [ancestorSearch, Bool.false_eq_true, false_iff]
      intro h
      have := P.ancestorOf_generation_lt h
      omega
  | n + 1, c, hc => by
      rw [P.ancestorOf_iff_parentOf_or]
      simp only [ancestorSearch, Bool.or_eq_true, decide_eq_true_eq]
      apply or_congr_right
      apply exists_congr
      intro p
      apply and_congr_right
      intro hp
      have hpg := P.parentOf_generation_lt hp
      exact ancestorSearch_iff (by omega)

instance (a c : Ind) : Decidable (P.AncestorOf a c) :=
  decidable_of_iff (P.ancestorSearch (P.generation c) a c = true) (P.ancestorSearch_iff le_rfl)

end

/-- Reflexive closure of `AncestorOf`. -/
def AncestorOrSelf (a c : Ind) : Prop := a = c ∨ P.AncestorOf a c

/-- Distinct individuals sharing a common ancestor-or-self. -/
def Consanguineous (a b : Ind) : Prop :=
  a ≠ b ∧ ∃ x, P.AncestorOrSelf x a ∧ P.AncestorOrSelf x b

section
variable [Fintype Ind] [DecidableEq Ind]

instance (a c : Ind) : Decidable (P.AncestorOrSelf a c) := inferInstanceAs (Decidable (_ ∨ _))
instance (a b : Ind) : Decidable (P.Consanguineous a b) := inferInstanceAs (Decidable (_ ∧ _))

end

theorem ancestorOrSelf_refl (x : Ind) : P.AncestorOrSelf x x := Or.inl rfl

theorem consanguineous_symm {a b : Ind} (h : P.Consanguineous a b) : P.Consanguineous b a :=
  ⟨h.1.symm, let ⟨x, hx⟩ := h.2; ⟨x, hx.2, hx.1⟩⟩

theorem consanguineous_irrefl (x : Ind) : ¬ P.Consanguineous x x := fun h => h.1 rfl

theorem parentOf_consanguineous {p c : Ind} (h : P.ParentOf p c) : P.Consanguineous p c :=
  ⟨fun e => P.parentOf_irrefl c (e ▸ h), p, P.ancestorOrSelf_refl p,
    Or.inr (P.parentOf_ancestorOf h)⟩

theorem ancestorOf_consanguineous {a c : Ind} (h : P.AncestorOf a c) : P.Consanguineous a c :=
  ⟨fun e => P.ancestorOf_irrefl c (e ▸ h), a, P.ancestorOrSelf_refl a, Or.inr h⟩

end Pedigree
end Kinship
```

- [ ] **Step 2: Register the module**

Add `import Kinship.Ancestry` after `import Kinship.Pedigree` in both `Kinship.lean` and `Tests/All.lean`.

- [ ] **Step 3: Build and verify**

Run: `lake build +Kinship.Ancestry` then `just test`
Expected: both succeed; 34 first-party modules audited.

- [ ] **Step 4: Commit**

```bash
git add Kinship/Ancestry.lean Kinship.lean Tests/All.lean
git commit -m "Add ancestry closure with a decidable fuel-bounded search

Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>"
```

---

### Task 4: Sibling, grandparent, parental-sibling and cousin relations

**Files:**
- Create: `Kinship/Relations.lean`
- Modify: `Kinship.lean`, `Tests/All.lean`

- [ ] **Step 1: Create `Kinship/Relations.lean`**

```lean
import Kinship.Ancestry

/-!
# Derived family relations

Every relation here is defined from `ParentOf`, `EggParentOf` and `SpermParentOf`.
Full sibling means the same two parents in either role, so the children of a
reciprocal cross are full siblings. Half sibling is sibling and not full sibling; the
maternal and paternal refinements are role-based and do not cover a parent shared in
different roles. Cousin follows the KIN chain child ∘ sibling ∘ parent, so half cousins
are cousins. Maternal and paternal cousin are directed from the subject's perspective
and are not symmetric. Cousin and parental sibling are not irreflexive after
consanguineous matings, so their consanguinity theorems take `a ≠ b`.
-/

namespace Kinship
namespace Pedigree

variable {Ind : Type*} (P : Pedigree Ind)

/-- Distinct individuals sharing at least one known parent. -/
def SiblingOf (a b : Ind) : Prop := a ≠ b ∧ ∃ p, P.ParentOf p a ∧ P.ParentOf p b

/-- Distinct individuals with the same two known parents, in either role. -/
def FullSiblingOf (a b : Ind) : Prop :=
  a ≠ b ∧ P.eggParent a ≠ none ∧ P.spermParent a ≠ none ∧
    ((P.eggParent a = P.eggParent b ∧ P.spermParent a = P.spermParent b) ∨
      (P.eggParent a = P.spermParent b ∧ P.spermParent a = P.eggParent b))

/-- Siblings that are not full siblings. -/
def HalfSiblingOf (a b : Ind) : Prop := P.SiblingOf a b ∧ ¬ P.FullSiblingOf a b

/-- Half siblings sharing their egg parent. -/
def MaternalHalfSiblingOf (a b : Ind) : Prop :=
  a ≠ b ∧ P.eggParent a = P.eggParent b ∧ P.eggParent a ≠ none ∧ ¬ P.FullSiblingOf a b

/-- Half siblings sharing their sperm parent. -/
def PaternalHalfSiblingOf (a b : Ind) : Prop :=
  a ≠ b ∧ P.spermParent a = P.spermParent b ∧ P.spermParent a ≠ none ∧ ¬ P.FullSiblingOf a b

def GrandparentOf (g c : Ind) : Prop := ∃ p, P.ParentOf g p ∧ P.ParentOf p c
/-- A parent of the egg parent. -/
def MaternalGrandparentOf (g c : Ind) : Prop := ∃ m, P.ParentOf g m ∧ P.EggParentOf m c
/-- A parent of the sperm parent. -/
def PaternalGrandparentOf (g c : Ind) : Prop := ∃ f, P.ParentOf g f ∧ P.SpermParentOf f c
def GrandchildOf (c g : Ind) : Prop := P.GrandparentOf g c

def GreatGrandparentOf (g c : Ind) : Prop := ∃ p, P.GrandparentOf g p ∧ P.ParentOf p c
def MaternalGreatGrandparentOf (g c : Ind) : Prop :=
  ∃ m, P.GrandparentOf g m ∧ P.EggParentOf m c
def PaternalGreatGrandparentOf (g c : Ind) : Prop :=
  ∃ f, P.GrandparentOf g f ∧ P.SpermParentOf f c
def GreatGrandchildOf (c g : Ind) : Prop := P.GreatGrandparentOf g c

/-- A sibling of a parent (aunt or uncle). -/
def ParentalSiblingOf (u c : Ind) : Prop := ∃ p, P.SiblingOf u p ∧ P.ParentOf p c
def MaternalParentalSiblingOf (u c : Ind) : Prop := ∃ m, P.SiblingOf u m ∧ P.EggParentOf m c
def PaternalParentalSiblingOf (u c : Ind) : Prop := ∃ f, P.SiblingOf u f ∧ P.SpermParentOf f c
/-- A child of a sibling (niece or nephew). -/
def NiblingOf (n u : Ind) : Prop := P.ParentalSiblingOf u n

/-- First cousins: a parent of `a` is a sibling of a parent of `b`. -/
def CousinOf (a b : Ind) : Prop := ∃ p q, P.ParentOf p a ∧ P.SiblingOf p q ∧ P.ParentOf q b
/-- A cousin through the egg parent of `a`; directed, not symmetric. -/
def MaternalCousinOf (a b : Ind) : Prop :=
  ∃ m q, P.EggParentOf m a ∧ P.SiblingOf m q ∧ P.ParentOf q b
/-- A cousin through the sperm parent of `a`; directed, not symmetric. -/
def PaternalCousinOf (a b : Ind) : Prop :=
  ∃ f q, P.SpermParentOf f a ∧ P.SiblingOf f q ∧ P.ParentOf q b

section
variable [Fintype Ind] [DecidableEq Ind]

instance (a b : Ind) : Decidable (P.SiblingOf a b) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Ind) : Decidable (P.FullSiblingOf a b) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Ind) : Decidable (P.HalfSiblingOf a b) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Ind) : Decidable (P.MaternalHalfSiblingOf a b) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Ind) : Decidable (P.PaternalHalfSiblingOf a b) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (g c : Ind) : Decidable (P.GrandparentOf g c) := inferInstanceAs (Decidable (∃ _, _))
instance (g c : Ind) : Decidable (P.MaternalGrandparentOf g c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (g c : Ind) : Decidable (P.PaternalGrandparentOf g c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (c g : Ind) : Decidable (P.GrandchildOf c g) :=
  inferInstanceAs (Decidable (P.GrandparentOf g c))
instance (g c : Ind) : Decidable (P.GreatGrandparentOf g c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (g c : Ind) : Decidable (P.MaternalGreatGrandparentOf g c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (g c : Ind) : Decidable (P.PaternalGreatGrandparentOf g c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (c g : Ind) : Decidable (P.GreatGrandchildOf c g) :=
  inferInstanceAs (Decidable (P.GreatGrandparentOf g c))
instance (u c : Ind) : Decidable (P.ParentalSiblingOf u c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (u c : Ind) : Decidable (P.MaternalParentalSiblingOf u c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (u c : Ind) : Decidable (P.PaternalParentalSiblingOf u c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (n u : Ind) : Decidable (P.NiblingOf n u) :=
  inferInstanceAs (Decidable (P.ParentalSiblingOf u n))
instance (a b : Ind) : Decidable (P.CousinOf a b) := inferInstanceAs (Decidable (∃ _, _))
instance (a b : Ind) : Decidable (P.MaternalCousinOf a b) := inferInstanceAs (Decidable (∃ _, _))
instance (a b : Ind) : Decidable (P.PaternalCousinOf a b) := inferInstanceAs (Decidable (∃ _, _))

end

theorem siblingOf_symm {a b : Ind} (h : P.SiblingOf a b) : P.SiblingOf b a :=
  ⟨h.1.symm, let ⟨p, hp⟩ := h.2; ⟨p, hp.2, hp.1⟩⟩

theorem siblingOf_irrefl (x : Ind) : ¬ P.SiblingOf x x := fun h => h.1 rfl

theorem fullSiblingOf_irrefl (x : Ind) : ¬ P.FullSiblingOf x x := fun h => h.1 rfl

theorem fullSiblingOf_symm {a b : Ind} (h : P.FullSiblingOf a b) : P.FullSiblingOf b a := by
  obtain ⟨hne, he, hs, hcase⟩ := h
  refine ⟨hne.symm, ?_, ?_, ?_⟩
  all_goals rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [← h1]
  · rwa [← h2]
  · rwa [← h2]
  · rwa [← h1]
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

/-- Transitivity for distinct individuals; `a ≠ c` is unavoidable for an irreflexive
symmetric relation, since `a R b` and `b R a` would otherwise give `a R a`. -/
theorem fullSiblingOf_trans {a b c : Ind} (hab : P.FullSiblingOf a b) (hbc : P.FullSiblingOf b c)
    (hac : a ≠ c) : P.FullSiblingOf a c := by
  obtain ⟨_, he, hs, h₁⟩ := hab
  obtain ⟨_, _, _, h₂⟩ := hbc
  refine ⟨hac, he, hs, ?_⟩
  rcases h₁ with ⟨e₁, s₁⟩ | ⟨e₁, s₁⟩ <;> rcases h₂ with ⟨e₂, s₂⟩ | ⟨e₂, s₂⟩
  · exact Or.inl ⟨e₁.trans e₂, s₁.trans s₂⟩
  · exact Or.inr ⟨e₁.trans e₂, s₁.trans s₂⟩
  · exact Or.inr ⟨e₁.trans s₂, s₁.trans e₂⟩
  · exact Or.inl ⟨e₁.trans s₂, s₁.trans e₂⟩

theorem fullSiblingOf_siblingOf {a b : Ind} (h : P.FullSiblingOf a b) : P.SiblingOf a b := by
  obtain ⟨hne, he, _, hcase⟩ := h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp he
  refine ⟨hne, p, Or.inl hp, ?_⟩
  rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl (by unfold EggParentOf; rw [← h1]; exact hp)
  · exact Or.inr (by unfold SpermParentOf; rw [← h1]; exact hp)

theorem halfSiblingOf_symm {a b : Ind} (h : P.HalfSiblingOf a b) : P.HalfSiblingOf b a :=
  ⟨P.siblingOf_symm h.1, fun h' => h.2 (P.fullSiblingOf_symm h')⟩

theorem halfSiblingOf_irrefl (x : Ind) : ¬ P.HalfSiblingOf x x := fun h => h.1.1 rfl

theorem halfSiblingOf_siblingOf {a b : Ind} (h : P.HalfSiblingOf a b) : P.SiblingOf a b := h.1

theorem maternalHalfSiblingOf_symm {a b : Ind} (h : P.MaternalHalfSiblingOf a b) :
    P.MaternalHalfSiblingOf b a :=
  ⟨h.1.symm, h.2.1.symm, by rw [← h.2.1]; exact h.2.2.1,
    fun h' => h.2.2.2 (P.fullSiblingOf_symm h')⟩

theorem paternalHalfSiblingOf_symm {a b : Ind} (h : P.PaternalHalfSiblingOf a b) :
    P.PaternalHalfSiblingOf b a :=
  ⟨h.1.symm, h.2.1.symm, by rw [← h.2.1]; exact h.2.2.1,
    fun h' => h.2.2.2 (P.fullSiblingOf_symm h')⟩

theorem maternalHalfSiblingOf_halfSiblingOf {a b : Ind} (h : P.MaternalHalfSiblingOf a b) :
    P.HalfSiblingOf a b := by
  obtain ⟨hne, heq, hn, hnf⟩ := h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hn
  exact ⟨⟨hne, p, Or.inl hp, Or.inl (by unfold EggParentOf; rw [← heq]; exact hp)⟩, hnf⟩

theorem paternalHalfSiblingOf_halfSiblingOf {a b : Ind} (h : P.PaternalHalfSiblingOf a b) :
    P.HalfSiblingOf a b := by
  obtain ⟨hne, heq, hn, hnf⟩ := h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hn
  exact ⟨⟨hne, p, Or.inr hp, Or.inr (by unfold SpermParentOf; rw [← heq]; exact hp)⟩, hnf⟩

theorem grandparentOf_of_parentOf_parentOf {g p c : Ind} (h₁ : P.ParentOf g p)
    (h₂ : P.ParentOf p c) : P.GrandparentOf g c := ⟨p, h₁, h₂⟩

theorem maternalGrandparentOf_of_parentOf_eggParentOf {g m c : Ind} (h₁ : P.ParentOf g m)
    (h₂ : P.EggParentOf m c) : P.MaternalGrandparentOf g c := ⟨m, h₁, h₂⟩

theorem paternalGrandparentOf_of_parentOf_spermParentOf {g f c : Ind} (h₁ : P.ParentOf g f)
    (h₂ : P.SpermParentOf f c) : P.PaternalGrandparentOf g c := ⟨f, h₁, h₂⟩

theorem maternalGrandparentOf_grandparentOf {g c : Ind} (h : P.MaternalGrandparentOf g c) :
    P.GrandparentOf g c := let ⟨m, h₁, h₂⟩ := h; ⟨m, h₁, Or.inl h₂⟩

theorem paternalGrandparentOf_grandparentOf {g c : Ind} (h : P.PaternalGrandparentOf g c) :
    P.GrandparentOf g c := let ⟨f, h₁, h₂⟩ := h; ⟨f, h₁, Or.inr h₂⟩

theorem grandparentOf_ancestorOf {g c : Ind} (h : P.GrandparentOf g c) : P.AncestorOf g c :=
  let ⟨_, h₁, h₂⟩ := h; Relation.TransGen.tail (Relation.TransGen.single h₁) h₂

theorem greatGrandparentOf_of_grandparentOf_parentOf {g p c : Ind} (h₁ : P.GrandparentOf g p)
    (h₂ : P.ParentOf p c) : P.GreatGrandparentOf g c := ⟨p, h₁, h₂⟩

theorem maternalGreatGrandparentOf_greatGrandparentOf {g c : Ind}
    (h : P.MaternalGreatGrandparentOf g c) : P.GreatGrandparentOf g c :=
  let ⟨m, h₁, h₂⟩ := h; ⟨m, h₁, Or.inl h₂⟩

theorem paternalGreatGrandparentOf_greatGrandparentOf {g c : Ind}
    (h : P.PaternalGreatGrandparentOf g c) : P.GreatGrandparentOf g c :=
  let ⟨f, h₁, h₂⟩ := h; ⟨f, h₁, Or.inr h₂⟩

theorem greatGrandparentOf_ancestorOf {g c : Ind} (h : P.GreatGrandparentOf g c) :
    P.AncestorOf g c :=
  let ⟨_, h₁, h₂⟩ := h; Relation.TransGen.tail (P.grandparentOf_ancestorOf h₁) h₂

theorem maternalParentalSiblingOf_parentalSiblingOf {u c : Ind}
    (h : P.MaternalParentalSiblingOf u c) : P.ParentalSiblingOf u c :=
  let ⟨m, h₁, h₂⟩ := h; ⟨m, h₁, Or.inl h₂⟩

theorem paternalParentalSiblingOf_parentalSiblingOf {u c : Ind}
    (h : P.PaternalParentalSiblingOf u c) : P.ParentalSiblingOf u c :=
  let ⟨f, h₁, h₂⟩ := h; ⟨f, h₁, Or.inr h₂⟩

theorem cousinOf_of_childOf_siblingOf_parentOf {a p q b : Ind} (h₁ : P.ChildOf a p)
    (h₂ : P.SiblingOf p q) (h₃ : P.ParentOf q b) : P.CousinOf a b := ⟨p, q, h₁, h₂, h₃⟩

theorem cousinOf_symm {a b : Ind} (h : P.CousinOf a b) : P.CousinOf b a :=
  let ⟨p, q, hp, hs, hq⟩ := h; ⟨q, p, hq, P.siblingOf_symm hs, hp⟩

theorem maternalCousinOf_cousinOf {a b : Ind} (h : P.MaternalCousinOf a b) : P.CousinOf a b :=
  let ⟨m, q, hm, hs, hq⟩ := h; ⟨m, q, Or.inl hm, hs, hq⟩

theorem paternalCousinOf_cousinOf {a b : Ind} (h : P.PaternalCousinOf a b) : P.CousinOf a b :=
  let ⟨f, q, hf, hs, hq⟩ := h; ⟨f, q, Or.inr hf, hs, hq⟩

theorem siblingOf_consanguineous {a b : Ind} (h : P.SiblingOf a b) : P.Consanguineous a b :=
  let ⟨hne, p, hpa, hpb⟩ := h
  ⟨hne, p, Or.inr (P.parentOf_ancestorOf hpa), Or.inr (P.parentOf_ancestorOf hpb)⟩

theorem grandparentOf_consanguineous {g c : Ind} (h : P.GrandparentOf g c) :
    P.Consanguineous g c :=
  P.ancestorOf_consanguineous (P.grandparentOf_ancestorOf h)

theorem parentalSiblingOf_consanguineous {u c : Ind} (h : P.ParentalSiblingOf u c)
    (hne : u ≠ c) : P.Consanguineous u c :=
  let ⟨_, ⟨_, r, hru, hrp⟩, hpc⟩ := h
  ⟨hne, r, Or.inr (P.parentOf_ancestorOf hru),
    Or.inr (Relation.TransGen.tail (Relation.TransGen.single hrp) hpc)⟩

theorem cousinOf_consanguineous {a b : Ind} (h : P.CousinOf a b) (hne : a ≠ b) :
    P.Consanguineous a b :=
  let ⟨_, _, hpa, ⟨_, r, hrp, hrq⟩, hqb⟩ := h
  ⟨hne, r, Or.inr (Relation.TransGen.tail (Relation.TransGen.single hrp) hpa),
    Or.inr (Relation.TransGen.tail (Relation.TransGen.single hrq) hqb)⟩

end Pedigree
end Kinship
```

- [ ] **Step 2: Register the module**

Add `import Kinship.Relations` after `import Kinship.Ancestry` in both `Kinship.lean` and `Tests/All.lean`.

- [ ] **Step 3: Build and verify**

Run: `lake build +Kinship.Relations` then `just test`
Expected: both succeed; 35 first-party modules audited.

- [ ] **Step 4: Commit**

```bash
git add Kinship/Relations.lean Kinship.lean Tests/All.lean
git commit -m "Add derived sibling, grandparent, parental-sibling and cousin relations

Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>"
```

---

### Task 5: Multiple births

**Files:**
- Create: `Kinship/MultipleBirth.lean`
- Modify: `Kinship.lean`, `Tests/All.lean`

- [ ] **Step 1: Create `Kinship/MultipleBirth.lean`**

```lean
import Kinship.Relations

/-!
# Multiple births

Relations on the optional `birth` and `zygote` labels. Twins with unknown zygosity are
multiple-birth siblings and neither monozygotic nor polyzygotic. Under this pairwise
reading polyzygotic is not transitive (a monozygotic pair plus a third triplet), and
multiple-birth siblings need not be full siblings (embryo transfer); both are checked
in `Kinship.Examples.Triplets`.
-/

namespace Kinship
namespace Pedigree

variable {Ind : Type*} (P : Pedigree Ind)

/-- Distinct individuals from the same recorded birth event. -/
def MultipleBirthSiblingOf (a b : Ind) : Prop :=
  a ≠ b ∧ P.birth a ≠ none ∧ P.birth a = P.birth b

/-- Distinct individuals from the same recorded zygote. -/
def MonozygoticSiblingOf (a b : Ind) : Prop :=
  a ≠ b ∧ P.zygote a ≠ none ∧ P.zygote a = P.zygote b

/-- Multiple-birth siblings with known, distinct zygotes. -/
def PolyzygoticSiblingOf (a b : Ind) : Prop :=
  P.MultipleBirthSiblingOf a b ∧ P.zygote a ≠ none ∧ P.zygote b ≠ none ∧
    P.zygote a ≠ P.zygote b

section
variable [DecidableEq Ind]

instance (a b : Ind) : Decidable (P.MultipleBirthSiblingOf a b) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Ind) : Decidable (P.MonozygoticSiblingOf a b) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Ind) : Decidable (P.PolyzygoticSiblingOf a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

end

theorem multipleBirthSiblingOf_symm {a b : Ind} (h : P.MultipleBirthSiblingOf a b) :
    P.MultipleBirthSiblingOf b a :=
  ⟨h.1.symm, by rw [← h.2.2]; exact h.2.1, h.2.2.symm⟩

/-- Transitivity for distinct individuals. -/
theorem multipleBirthSiblingOf_trans {a b c : Ind} (hab : P.MultipleBirthSiblingOf a b)
    (hbc : P.MultipleBirthSiblingOf b c) (hac : a ≠ c) : P.MultipleBirthSiblingOf a c :=
  ⟨hac, hab.2.1, hab.2.2.trans hbc.2.2⟩

theorem monozygoticSiblingOf_symm {a b : Ind} (h : P.MonozygoticSiblingOf a b) :
    P.MonozygoticSiblingOf b a :=
  ⟨h.1.symm, by rw [← h.2.2]; exact h.2.1, h.2.2.symm⟩

/-- Transitivity for distinct individuals. -/
theorem monozygoticSiblingOf_trans {a b c : Ind} (hab : P.MonozygoticSiblingOf a b)
    (hbc : P.MonozygoticSiblingOf b c) (hac : a ≠ c) : P.MonozygoticSiblingOf a c :=
  ⟨hac, hab.2.1, hab.2.2.trans hbc.2.2⟩

theorem monozygoticSiblingOf_multipleBirthSiblingOf {a b : Ind}
    (h : P.MonozygoticSiblingOf a b) : P.MultipleBirthSiblingOf a b :=
  let hb := P.zygote_birth a b h.2.1 h.2.2
  ⟨h.1, hb.2, hb.1⟩

theorem monozygoticSiblingOf_shares_parents {a b : Ind} (h : P.MonozygoticSiblingOf a b) :
    P.eggParent a = P.eggParent b ∧ P.spermParent a = P.spermParent b :=
  P.zygote_parents a b h.2.1 h.2.2

/-- Monozygotic siblings with known parents are full siblings. -/
theorem monozygoticSiblingOf_fullSiblingOf {a b : Ind} (h : P.MonozygoticSiblingOf a b)
    (he : P.eggParent a ≠ none) (hs : P.spermParent a ≠ none) : P.FullSiblingOf a b :=
  ⟨h.1, he, hs, Or.inl (P.monozygoticSiblingOf_shares_parents h)⟩

theorem polyzygoticSiblingOf_symm {a b : Ind} (h : P.PolyzygoticSiblingOf a b) :
    P.PolyzygoticSiblingOf b a :=
  ⟨P.multipleBirthSiblingOf_symm h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩

theorem polyzygoticSiblingOf_multipleBirthSiblingOf {a b : Ind}
    (h : P.PolyzygoticSiblingOf a b) : P.MultipleBirthSiblingOf a b := h.1

theorem not_monozygoticSiblingOf_of_polyzygoticSiblingOf {a b : Ind}
    (h : P.PolyzygoticSiblingOf a b) : ¬ P.MonozygoticSiblingOf a b :=
  fun hm => h.2.2.2 hm.2.2

end Pedigree
end Kinship
```

- [ ] **Step 2: Register the module**

Add `import Kinship.MultipleBirth` after `import Kinship.Relations` in both `Kinship.lean` and `Tests/All.lean`.

- [ ] **Step 3: Build and verify**

Run: `lake build +Kinship.MultipleBirth` then `just test`
Expected: both succeed; 36 first-party modules audited.

- [ ] **Step 4: Commit**

```bash
git add Kinship/MultipleBirth.lean Kinship.lean Tests/All.lean
git commit -m "Add multiple-birth sibling relations

Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>"
```

---

### Task 6: KIN vocabulary and interpretation

**Files:**
- Create: `Kinship/KIN/Terms.lean`, `Kinship/KIN/Realizes.lean`
- Modify: `Kinship.lean`, `Tests/All.lean`

- [ ] **Step 1: Create `Kinship/KIN/Terms.lean`**

```lean
/-!
# Interpreted KIN terms

The subset of the KIN ontology v1 draft that `Kinship.KIN.Realizes` interprets. Names
follow the KIN labels without the `is` prefix and `Of` suffix; identifiers are listed in
`docs/kinship.md`. Donor, gestational-carrier, mitochondrial-donor, social and deprecated
terms are not interpreted.
-/

namespace Kinship

inductive KINTerm where
  | biologicalRelative
  | biologicalParent | biologicalChild | biologicalMother | biologicalFather
  | biologicalSibling | fullSibling | halfSibling | maternalHalfSibling | paternalHalfSibling
  | multipleBirthSibling | monozygoticMultipleBirthSibling | polyzygoticMultipleBirthSibling
  | biologicalGrandparent | biologicalMaternalGrandparent | biologicalPaternalGrandparent
  | biologicalGrandchild
  | biologicalGreatGrandparent | biologicalMaternalGreatGrandparent
  | biologicalPaternalGreatGrandparent | biologicalGreatGrandchild
  | biologicalParentalSibling | biologicalMaternalParentalSibling
  | biologicalPaternalParentalSibling | biologicalNibling
  | biologicalCousin | biologicalMaternalCousin | biologicalPaternalCousin
  deriving DecidableEq, Repr

end Kinship
```

- [ ] **Step 2: Create `Kinship/KIN/Realizes.lean`**

```lean
import Kinship.MultipleBirth
import Kinship.KIN.Terms

/-!
# KIN interpretation

`Realizes P term a b` maps a KIN term and an ordered pair, subject `a` to object `b`, to
the derived relation. `biologicalRelative` is interpreted as consanguineous or
monozygotic, because monozygotic siblings with unrecorded parents share a genome but no
recorded ancestor. Mother and father are interpreted as egg and sperm parent; the
gestational component of KIN's mother is outside this genetic-only version.

The theorems check the axioms the KIN v1 draft states, inverse pairs, symmetry,
transitivity for distinct individuals, property chains and subproperty edges, against
the model instead of restating them. Divergences are documented in `docs/kinship.md` and
checked as counterexamples in `Kinship.Examples`.
-/

namespace Kinship

variable {Ind : Type*}

def Realizes (P : Pedigree Ind) : KINTerm → Ind → Ind → Prop
  | .biologicalRelative, a, b => P.Consanguineous a b ∨ P.MonozygoticSiblingOf a b
  | .biologicalParent, a, b => P.ParentOf a b
  | .biologicalChild, a, b => P.ChildOf a b
  | .biologicalMother, a, b => P.EggParentOf a b
  | .biologicalFather, a, b => P.SpermParentOf a b
  | .biologicalSibling, a, b => P.SiblingOf a b
  | .fullSibling, a, b => P.FullSiblingOf a b
  | .halfSibling, a, b => P.HalfSiblingOf a b
  | .maternalHalfSibling, a, b => P.MaternalHalfSiblingOf a b
  | .paternalHalfSibling, a, b => P.PaternalHalfSiblingOf a b
  | .multipleBirthSibling, a, b => P.MultipleBirthSiblingOf a b
  | .monozygoticMultipleBirthSibling, a, b => P.MonozygoticSiblingOf a b
  | .polyzygoticMultipleBirthSibling, a, b => P.PolyzygoticSiblingOf a b
  | .biologicalGrandparent, a, b => P.GrandparentOf a b
  | .biologicalMaternalGrandparent, a, b => P.MaternalGrandparentOf a b
  | .biologicalPaternalGrandparent, a, b => P.PaternalGrandparentOf a b
  | .biologicalGrandchild, a, b => P.GrandchildOf a b
  | .biologicalGreatGrandparent, a, b => P.GreatGrandparentOf a b
  | .biologicalMaternalGreatGrandparent, a, b => P.MaternalGreatGrandparentOf a b
  | .biologicalPaternalGreatGrandparent, a, b => P.PaternalGreatGrandparentOf a b
  | .biologicalGreatGrandchild, a, b => P.GreatGrandchildOf a b
  | .biologicalParentalSibling, a, b => P.ParentalSiblingOf a b
  | .biologicalMaternalParentalSibling, a, b => P.MaternalParentalSiblingOf a b
  | .biologicalPaternalParentalSibling, a, b => P.PaternalParentalSiblingOf a b
  | .biologicalNibling, a, b => P.NiblingOf a b
  | .biologicalCousin, a, b => P.CousinOf a b
  | .biologicalMaternalCousin, a, b => P.MaternalCousinOf a b
  | .biologicalPaternalCousin, a, b => P.PaternalCousinOf a b

instance [Fintype Ind] [DecidableEq Ind] (P : Pedigree Ind) (t : KINTerm) (a b : Ind) :
    Decidable (Realizes P t a b) := by
  cases t <;> dsimp only [Realizes] <;> infer_instance

namespace Realizes

variable (P : Pedigree Ind)

/-! ### Inverse pairs declared by KIN v1 -/

theorem parent_child_inverse (a b : Ind) :
    Realizes P .biologicalParent a b ↔ Realizes P .biologicalChild b a := Iff.rfl

theorem grandparent_grandchild_inverse (a b : Ind) :
    Realizes P .biologicalGrandparent a b ↔ Realizes P .biologicalGrandchild b a := Iff.rfl

theorem greatGrandparent_greatGrandchild_inverse (a b : Ind) :
    Realizes P .biologicalGreatGrandparent a b ↔ Realizes P .biologicalGreatGrandchild b a :=
  Iff.rfl

theorem parentalSibling_nibling_inverse (a b : Ind) :
    Realizes P .biologicalParentalSibling a b ↔ Realizes P .biologicalNibling b a := Iff.rfl

/-! ### Symmetry declared by KIN v1 and holding here -/

theorem relative_symm {a b : Ind} (h : Realizes P .biologicalRelative a b) :
    Realizes P .biologicalRelative b a :=
  h.elim (fun h => Or.inl (P.consanguineous_symm h))
    (fun h => Or.inr (P.monozygoticSiblingOf_symm h))
theorem sibling_symm {a b : Ind} (h : Realizes P .biologicalSibling a b) :
    Realizes P .biologicalSibling b a := P.siblingOf_symm h
theorem fullSibling_symm {a b : Ind} (h : Realizes P .fullSibling a b) :
    Realizes P .fullSibling b a := P.fullSiblingOf_symm h
theorem halfSibling_symm {a b : Ind} (h : Realizes P .halfSibling a b) :
    Realizes P .halfSibling b a := P.halfSiblingOf_symm h
theorem maternalHalfSibling_symm {a b : Ind} (h : Realizes P .maternalHalfSibling a b) :
    Realizes P .maternalHalfSibling b a := P.maternalHalfSiblingOf_symm h
theorem paternalHalfSibling_symm {a b : Ind} (h : Realizes P .paternalHalfSibling a b) :
    Realizes P .paternalHalfSibling b a := P.paternalHalfSiblingOf_symm h
theorem multipleBirthSibling_symm {a b : Ind} (h : Realizes P .multipleBirthSibling a b) :
    Realizes P .multipleBirthSibling b a := P.multipleBirthSiblingOf_symm h
theorem monozygotic_symm {a b : Ind} (h : Realizes P .monozygoticMultipleBirthSibling a b) :
    Realizes P .monozygoticMultipleBirthSibling b a := P.monozygoticSiblingOf_symm h
theorem polyzygotic_symm {a b : Ind} (h : Realizes P .polyzygoticMultipleBirthSibling a b) :
    Realizes P .polyzygoticMultipleBirthSibling b a := P.polyzygoticSiblingOf_symm h
theorem cousin_symm {a b : Ind} (h : Realizes P .biologicalCousin a b) :
    Realizes P .biologicalCousin b a := P.cousinOf_symm h

/-! ### Transitivity declared by KIN v1, for distinct individuals -/

theorem fullSibling_trans {a b c : Ind} (hab : Realizes P .fullSibling a b)
    (hbc : Realizes P .fullSibling b c) (hac : a ≠ c) : Realizes P .fullSibling a c :=
  P.fullSiblingOf_trans hab hbc hac
theorem multipleBirthSibling_trans {a b c : Ind} (hab : Realizes P .multipleBirthSibling a b)
    (hbc : Realizes P .multipleBirthSibling b c) (hac : a ≠ c) :
    Realizes P .multipleBirthSibling a c := P.multipleBirthSiblingOf_trans hab hbc hac
theorem monozygotic_trans {a b c : Ind} (hab : Realizes P .monozygoticMultipleBirthSibling a b)
    (hbc : Realizes P .monozygoticMultipleBirthSibling b c) (hac : a ≠ c) :
    Realizes P .monozygoticMultipleBirthSibling a c := P.monozygoticSiblingOf_trans hab hbc hac

/-! ### Property chains declared by KIN v1 -/

theorem grandparent_chain {a b c : Ind} (h₁ : Realizes P .biologicalParent a b)
    (h₂ : Realizes P .biologicalParent b c) : Realizes P .biologicalGrandparent a c :=
  ⟨b, h₁, h₂⟩
theorem maternalGrandparent_chain {a b c : Ind} (h₁ : Realizes P .biologicalParent a b)
    (h₂ : Realizes P .biologicalMother b c) : Realizes P .biologicalMaternalGrandparent a c :=
  ⟨b, h₁, h₂⟩
theorem paternalGrandparent_chain {a b c : Ind} (h₁ : Realizes P .biologicalParent a b)
    (h₂ : Realizes P .biologicalFather b c) : Realizes P .biologicalPaternalGrandparent a c :=
  ⟨b, h₁, h₂⟩
theorem greatGrandparent_chain {a b c : Ind} (h₁ : Realizes P .biologicalGrandparent a b)
    (h₂ : Realizes P .biologicalParent b c) : Realizes P .biologicalGreatGrandparent a c :=
  ⟨b, h₁, h₂⟩
theorem cousin_chain {a p q b : Ind} (h₁ : Realizes P .biologicalChild a p)
    (h₂ : Realizes P .biologicalSibling p q) (h₃ : Realizes P .biologicalParent q b) :
    Realizes P .biologicalCousin a b := ⟨p, q, h₁, h₂, h₃⟩

/-! ### Subproperty edges among interpreted terms -/

theorem parent_of_mother {a b : Ind} (h : Realizes P .biologicalMother a b) :
    Realizes P .biologicalParent a b := Or.inl h
theorem parent_of_father {a b : Ind} (h : Realizes P .biologicalFather a b) :
    Realizes P .biologicalParent a b := Or.inr h
theorem sibling_of_fullSibling {a b : Ind} (h : Realizes P .fullSibling a b) :
    Realizes P .biologicalSibling a b := P.fullSiblingOf_siblingOf h
theorem sibling_of_halfSibling {a b : Ind} (h : Realizes P .halfSibling a b) :
    Realizes P .biologicalSibling a b := h.1
theorem halfSibling_of_maternalHalfSibling {a b : Ind}
    (h : Realizes P .maternalHalfSibling a b) : Realizes P .halfSibling a b :=
  P.maternalHalfSiblingOf_halfSiblingOf h
theorem halfSibling_of_paternalHalfSibling {a b : Ind}
    (h : Realizes P .paternalHalfSibling a b) : Realizes P .halfSibling a b :=
  P.paternalHalfSiblingOf_halfSiblingOf h
theorem multipleBirthSibling_of_monozygotic {a b : Ind}
    (h : Realizes P .monozygoticMultipleBirthSibling a b) :
    Realizes P .multipleBirthSibling a b := P.monozygoticSiblingOf_multipleBirthSiblingOf h
theorem fullSibling_of_monozygotic {a b : Ind}
    (h : Realizes P .monozygoticMultipleBirthSibling a b) (he : P.eggParent a ≠ none)
    (hs : P.spermParent a ≠ none) : Realizes P .fullSibling a b :=
  P.monozygoticSiblingOf_fullSiblingOf h he hs
theorem multipleBirthSibling_of_polyzygotic {a b : Ind}
    (h : Realizes P .polyzygoticMultipleBirthSibling a b) :
    Realizes P .multipleBirthSibling a b := h.1
theorem grandparent_of_maternalGrandparent {a b : Ind}
    (h : Realizes P .biologicalMaternalGrandparent a b) :
    Realizes P .biologicalGrandparent a b := P.maternalGrandparentOf_grandparentOf h
theorem grandparent_of_paternalGrandparent {a b : Ind}
    (h : Realizes P .biologicalPaternalGrandparent a b) :
    Realizes P .biologicalGrandparent a b := P.paternalGrandparentOf_grandparentOf h
theorem greatGrandparent_of_maternalGreatGrandparent {a b : Ind}
    (h : Realizes P .biologicalMaternalGreatGrandparent a b) :
    Realizes P .biologicalGreatGrandparent a b :=
  P.maternalGreatGrandparentOf_greatGrandparentOf h
theorem greatGrandparent_of_paternalGreatGrandparent {a b : Ind}
    (h : Realizes P .biologicalPaternalGreatGrandparent a b) :
    Realizes P .biologicalGreatGrandparent a b :=
  P.paternalGreatGrandparentOf_greatGrandparentOf h
theorem parentalSibling_of_maternalParentalSibling {a b : Ind}
    (h : Realizes P .biologicalMaternalParentalSibling a b) :
    Realizes P .biologicalParentalSibling a b := P.maternalParentalSiblingOf_parentalSiblingOf h
theorem parentalSibling_of_paternalParentalSibling {a b : Ind}
    (h : Realizes P .biologicalPaternalParentalSibling a b) :
    Realizes P .biologicalParentalSibling a b := P.paternalParentalSiblingOf_parentalSiblingOf h
theorem cousin_of_maternalCousin {a b : Ind} (h : Realizes P .biologicalMaternalCousin a b) :
    Realizes P .biologicalCousin a b := P.maternalCousinOf_cousinOf h
theorem cousin_of_paternalCousin {a b : Ind} (h : Realizes P .biologicalPaternalCousin a b) :
    Realizes P .biologicalCousin a b := P.paternalCousinOf_cousinOf h

/-- Every interpreted term except the two birth-event terms implies `biologicalRelative`.
The `a ≠ b` hypothesis matters only for the parental-sibling, nibling and cousin terms,
which are not irreflexive. -/
theorem relative_of {t : KINTerm} (ht₁ : t ≠ .multipleBirthSibling)
    (ht₂ : t ≠ .polyzygoticMultipleBirthSibling) {a b : Ind} (hne : a ≠ b)
    (h : Realizes P t a b) : Realizes P .biologicalRelative a b := by
  cases t <;> simp only [Realizes] at h ⊢
  case biologicalRelative => exact h
  case biologicalParent => exact Or.inl (P.parentOf_consanguineous h)
  case biologicalChild => exact Or.inl (P.consanguineous_symm (P.parentOf_consanguineous h))
  case biologicalMother => exact Or.inl (P.parentOf_consanguineous (Or.inl h))
  case biologicalFather => exact Or.inl (P.parentOf_consanguineous (Or.inr h))
  case biologicalSibling => exact Or.inl (P.siblingOf_consanguineous h)
  case fullSibling => exact Or.inl (P.siblingOf_consanguineous (P.fullSiblingOf_siblingOf h))
  case halfSibling => exact Or.inl (P.siblingOf_consanguineous h.1)
  case maternalHalfSibling =>
    exact Or.inl (P.siblingOf_consanguineous (P.maternalHalfSiblingOf_halfSiblingOf h).1)
  case paternalHalfSibling =>
    exact Or.inl (P.siblingOf_consanguineous (P.paternalHalfSiblingOf_halfSiblingOf h).1)
  case multipleBirthSibling => exact absurd rfl ht₁
  case monozygoticMultipleBirthSibling => exact Or.inr h
  case polyzygoticMultipleBirthSibling => exact absurd rfl ht₂
  case biologicalGrandparent => exact Or.inl (P.grandparentOf_consanguineous h)
  case biologicalMaternalGrandparent =>
    exact Or.inl (P.grandparentOf_consanguineous (P.maternalGrandparentOf_grandparentOf h))
  case biologicalPaternalGrandparent =>
    exact Or.inl (P.grandparentOf_consanguineous (P.paternalGrandparentOf_grandparentOf h))
  case biologicalGrandchild =>
    exact Or.inl (P.consanguineous_symm (P.grandparentOf_consanguineous h))
  case biologicalGreatGrandparent =>
    exact Or.inl (P.ancestorOf_consanguineous (P.greatGrandparentOf_ancestorOf h))
  case biologicalMaternalGreatGrandparent =>
    exact Or.inl (P.ancestorOf_consanguineous
      (P.greatGrandparentOf_ancestorOf (P.maternalGreatGrandparentOf_greatGrandparentOf h)))
  case biologicalPaternalGreatGrandparent =>
    exact Or.inl (P.ancestorOf_consanguineous
      (P.greatGrandparentOf_ancestorOf (P.paternalGreatGrandparentOf_greatGrandparentOf h)))
  case biologicalGreatGrandchild =>
    exact Or.inl (P.consanguineous_symm
      (P.ancestorOf_consanguineous (P.greatGrandparentOf_ancestorOf h)))
  case biologicalParentalSibling => exact Or.inl (P.parentalSiblingOf_consanguineous h hne)
  case biologicalMaternalParentalSibling =>
    exact Or.inl (P.parentalSiblingOf_consanguineous
      (P.maternalParentalSiblingOf_parentalSiblingOf h) hne)
  case biologicalPaternalParentalSibling =>
    exact Or.inl (P.parentalSiblingOf_consanguineous
      (P.paternalParentalSiblingOf_parentalSiblingOf h) hne)
  case biologicalNibling =>
    exact Or.inl (P.consanguineous_symm (P.parentalSiblingOf_consanguineous h hne.symm))
  case biologicalCousin => exact Or.inl (P.cousinOf_consanguineous h hne)
  case biologicalMaternalCousin =>
    exact Or.inl (P.cousinOf_consanguineous (P.maternalCousinOf_cousinOf h) hne)
  case biologicalPaternalCousin =>
    exact Or.inl (P.cousinOf_consanguineous (P.paternalCousinOf_cousinOf h) hne)

end Realizes
end Kinship
```

- [ ] **Step 3: Register the modules**

`Kinship.lean` becomes:

```lean
import Kinship.Pedigree
import Kinship.Ancestry
import Kinship.Relations
import Kinship.MultipleBirth
import Kinship.KIN.Terms
import Kinship.KIN.Realizes

/-! Public kinship library. Checked usage examples are collected by `Tests.All`. -/
```

In `Tests/All.lean`, after `import Kinship.MultipleBirth` add:

```lean
import Kinship.KIN.Terms
import Kinship.KIN.Realizes
```

- [ ] **Step 4: Build and verify**

Run: `lake build +Kinship.KIN.Realizes` then `just test`
Expected: both succeed; 38 first-party modules audited.

- [ ] **Step 5: Commit**

```bash
git add Kinship/KIN Kinship.lean Tests/All.lean
git commit -m "Interpret the KIN v1 biological vocabulary over derived relations

Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>"
```

---

### Task 7: Three-generation example

**Files:**
- Create: `Kinship/Examples/ThreeGenerations.lean`
- Modify: `Tests/All.lean`

- [ ] **Step 1: Create `Kinship/Examples/ThreeGenerations.lean`**

```lean
import Kinship.KIN.Realizes

/-!
Two founder grandparents `gm` and `gf` have a daughter `mo` and a son `un`. `mo` and the
founder `fa` have children `ch1` and `ch2`; `un` and the founder `au` have `cz`. Every
expected value below is stated independently of the definitions.
-/

namespace Kinship.Examples.ThreeGenerations

inductive Person where
  | gm | gf | mo | un | fa | au | ch1 | ch2 | cz
  deriving DecidableEq, Fintype, Repr

open Person

def family : Kinship.Pedigree Person where
  eggParent := fun | mo | un => some gm | ch1 | ch2 => some mo | cz => some au | _ => none
  spermParent := fun | mo | un => some gf | ch1 | ch2 => some fa | cz => some un | _ => none
  generation := fun | gm | gf | fa | au => 0 | mo | un => 1 | ch1 | ch2 | cz => 2
  birth := fun _ => none
  zygote := fun _ => none
  eggParent_generation := by decide
  spermParent_generation := by decide
  zygote_birth := by decide
  zygote_parents := by decide

theorem acyclic : ∀ x, ¬ family.AncestorOf x x := by decide

theorem parent : family.ParentOf mo ch1 := by decide
theorem not_parent : ¬ family.ParentOf fa mo := by decide
theorem egg_parent : family.EggParentOf gm mo := by decide
theorem sperm_parent : family.SpermParentOf gf mo := by decide
theorem generation_ch1 : family.generation ch1 = 2 := by decide
theorem founder_gm : family.Founder gm := by decide
theorem not_founder_mo : ¬ family.Founder mo := by decide

theorem gm_ancestor : family.AncestorOf gm ch1 := by decide
theorem not_descendant : ¬ family.AncestorOf ch1 gm := by decide
theorem not_ancestor : ¬ family.AncestorOf fa cz := by decide

theorem full_siblings : family.FullSiblingOf ch1 ch2 := by decide
theorem parents_full_siblings : family.FullSiblingOf mo un := by decide
theorem not_siblings : ¬ family.SiblingOf ch1 cz := by decide
theorem not_half_siblings : ¬ family.HalfSiblingOf ch1 ch2 := by decide

theorem grandparent : family.GrandparentOf gm ch1 := by decide
theorem maternal_grandparent : family.MaternalGrandparentOf gm ch1 := by decide
theorem not_paternal_grandparent : ¬ family.PaternalGrandparentOf gm ch1 := by decide
theorem paternal_grandparent : family.PaternalGrandparentOf gf cz := by decide
theorem not_maternal_grandparent : ¬ family.MaternalGrandparentOf gf cz := by decide
theorem no_great_grandparents : ∀ g c, ¬ family.GreatGrandparentOf g c := by decide

theorem parental_sibling : family.ParentalSiblingOf un ch1 := by decide
theorem maternal_parental_sibling : family.MaternalParentalSiblingOf un ch1 := by decide
theorem nibling : family.NiblingOf ch1 un := by decide
theorem not_parental_sibling : ¬ family.ParentalSiblingOf fa cz := by decide

theorem cousins : family.CousinOf ch1 cz := by decide
theorem maternal_cousin : family.MaternalCousinOf ch1 cz := by decide
/-- KIN v1 declares maternal cousin symmetric; from `cz`'s side the line is paternal. -/
theorem maternal_cousin_not_symmetric : ¬ family.MaternalCousinOf cz ch1 := by decide
theorem paternal_cousin_back : family.PaternalCousinOf cz ch1 := by decide

theorem cousins_consanguineous : family.Consanguineous ch1 cz := by decide
theorem founders_unrelated : ¬ family.Consanguineous gm gf := by decide
theorem in_laws_unrelated : ¬ family.Consanguineous fa au := by decide

theorem realizes_cousin : Kinship.Realizes family .biologicalCousin ch1 cz := by decide
theorem realizes_maternal_grandparent :
    Kinship.Realizes family .biologicalMaternalGrandparent gm ch1 := by decide
theorem realizes_nibling : Kinship.Realizes family .biologicalNibling ch1 un := by decide
theorem not_realizes_maternal_cousin :
    ¬ Kinship.Realizes family .biologicalMaternalCousin cz ch1 := by decide
theorem realizes_child : Kinship.Realizes family .biologicalChild ch1 mo :=
  (Kinship.Realizes.parent_child_inverse family mo ch1).mp parent
theorem realizes_relative : Kinship.Realizes family .biologicalRelative ch1 cz :=
  Kinship.Realizes.relative_of family (by decide) (by decide) (by decide) realizes_cousin

end Kinship.Examples.ThreeGenerations
```

- [ ] **Step 2: Register the module**

In `Tests/All.lean`, after `import Kinship.KIN.Realizes` add:

```lean
import Kinship.Examples.ThreeGenerations
```

Do not add it to `Kinship.lean`; public roots exclude examples.

- [ ] **Step 3: Confirm the checks are real**

Temporarily change `theorem founders_unrelated : ¬ family.Consanguineous gm gf` to `theorem founders_unrelated : family.Consanguineous gm gf`, then run `lake build +Kinship.Examples.ThreeGenerations`.
Expected: an error on that line of the form `tactic 'decide' proved that the proposition … is false`. Restore the `¬` before continuing.

- [ ] **Step 4: Build and verify**

Run: `lake build +Kinship.Examples.ThreeGenerations` then `just test`
Expected: both succeed; 39 first-party modules audited.

- [ ] **Step 5: Commit**

```bash
git add Kinship/Examples/ThreeGenerations.lean Tests/All.lean
git commit -m "Add a checked three-generation kinship example

Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>"
```

---

### Task 8: Half-sibling example

**Files:**
- Create: `Kinship/Examples/HalfSiblings.lean`
- Modify: `Tests/All.lean`

- [ ] **Step 1: Create `Kinship/Examples/HalfSiblings.lean`**

```lean
import Kinship.KIN.Realizes

/-!
Father `f1` has `a` with `m1` and `b` with `m2`; `m2` also has `c` with `f2`. `a` and `b`
are paternal half siblings, `b` and `c` maternal half siblings, and `a` and `c` are
unrelated, which is the counterexample to transitivity of sibling and half sibling.
`a1` and `b1`, children of `a` and `b` with founders, are half cousins.
-/

namespace Kinship.Examples.HalfSiblings

inductive Person where
  | f1 | f2 | m1 | m2 | x | y | a | b | c | a1 | b1
  deriving DecidableEq, Fintype, Repr

open Person

def family : Kinship.Pedigree Person where
  eggParent := fun | a => some m1 | b | c => some m2 | a1 => some x | b1 => some y | _ => none
  spermParent := fun | a | b => some f1 | c => some f2 | a1 => some a | b1 => some b | _ => none
  generation := fun | f1 | f2 | m1 | m2 | x | y => 0 | a | b | c => 1 | a1 | b1 => 2
  birth := fun _ => none
  zygote := fun _ => none
  eggParent_generation := by decide
  spermParent_generation := by decide
  zygote_birth := by decide
  zygote_parents := by decide

theorem acyclic : ∀ p, ¬ family.AncestorOf p p := by decide

theorem paternal_half : family.PaternalHalfSiblingOf a b := by decide
theorem not_maternal_half : ¬ family.MaternalHalfSiblingOf a b := by decide
theorem maternal_half : family.MaternalHalfSiblingOf b c := by decide
theorem half : family.HalfSiblingOf a b := by decide
theorem not_full : ¬ family.FullSiblingOf a b := by decide

theorem sibling_not_transitive :
    family.SiblingOf a b ∧ family.SiblingOf b c ∧ ¬ family.SiblingOf a c := by decide
theorem half_sibling_not_transitive :
    family.HalfSiblingOf a b ∧ family.HalfSiblingOf b c ∧ ¬ family.HalfSiblingOf a c := by
  decide

/-- Half cousins are cousins under the KIN chain, which goes through `SiblingOf`. -/
theorem half_cousins : family.CousinOf a1 b1 := by decide
theorem half_cousins_consanguineous : family.Consanguineous a1 b1 := by decide
theorem unrelated_mothers : ¬ family.Consanguineous m1 m2 := by decide

theorem realizes_paternal_half :
    Kinship.Realizes family .paternalHalfSibling a b := by decide

end Kinship.Examples.HalfSiblings
```

- [ ] **Step 2: Register, build, verify**

Add `import Kinship.Examples.HalfSiblings` after `import Kinship.Examples.ThreeGenerations` in `Tests/All.lean`.
Run: `lake build +Kinship.Examples.HalfSiblings` then `just test`
Expected: both succeed; 40 first-party modules audited.

- [ ] **Step 3: Commit**

```bash
git add Kinship/Examples/HalfSiblings.lean Tests/All.lean
git commit -m "Add a checked half-sibling and half-cousin example

Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>"
```

---

### Task 9: Selfing example

**Files:**
- Create: `Kinship/Examples/Selfing.lean`
- Modify: `Tests/All.lean`

- [ ] **Step 1: Create `Kinship/Examples/Selfing.lean`**

```lean
import Kinship.KIN.Realizes

/-!
A plant pedigree. Founder `x` selfs to give `s1` and `s2`; `s1` selfs to give `s3`.
`r1` and `r2` are a reciprocal cross of `x` and `y`. `c1` has egg parent `x` and sperm
parent `z`; `c2` has egg parent `w` and sperm parent `x`, so `c1` and `c2` share `x` in
different roles.
-/

namespace Kinship.Examples.Selfing

inductive Plant where
  | x | y | z | w | s1 | s2 | s3 | r1 | r2 | c1 | c2
  deriving DecidableEq, Fintype, Repr

open Plant

def garden : Kinship.Pedigree Plant where
  eggParent := fun
    | s1 | s2 | r1 | c1 => some x | s3 => some s1 | r2 => some y | c2 => some w | _ => none
  spermParent := fun
    | s1 | s2 | r2 | c2 => some x | s3 => some s1 | r1 => some y | c1 => some z | _ => none
  generation := fun | x | y | z | w => 0 | s1 | s2 | r1 | r2 | c1 | c2 => 1 | s3 => 2
  birth := fun _ => none
  zygote := fun _ => none
  eggParent_generation := by decide
  spermParent_generation := by decide
  zygote_birth := by decide
  zygote_parents := by decide

theorem acyclic : ∀ p, ¬ garden.AncestorOf p p := by decide

theorem selfed : garden.EggParentOf x s1 ∧ garden.SpermParentOf x s1 := by decide
theorem same_parent_both_roles : garden.eggParent s1 = garden.spermParent s1 := by decide
theorem selfed_full_siblings : garden.FullSiblingOf s1 s2 := by decide
/-- The children of a reciprocal cross share both parents. -/
theorem reciprocal_full_siblings : garden.FullSiblingOf r1 r2 := by decide
theorem grandchild_through_both_lines :
    garden.MaternalGrandparentOf x s3 ∧ garden.PaternalGrandparentOf x s3 := by decide
theorem ancestor : garden.AncestorOf x s3 := by decide

/-- A parent shared in different roles gives a half sibling that is neither maternal
nor paternal. -/
theorem cross_role_half_siblings :
    garden.HalfSiblingOf c1 c2 ∧ ¬ garden.MaternalHalfSiblingOf c1 c2 ∧
      ¬ garden.PaternalHalfSiblingOf c1 c2 := by decide
theorem maternal_half_siblings : garden.MaternalHalfSiblingOf c1 s1 := by decide

theorem consanguineous : garden.Consanguineous s1 r1 := by decide
theorem founders_unrelated : ¬ garden.Consanguineous x y := by decide

end Kinship.Examples.Selfing
```

- [ ] **Step 2: Register, build, verify**

Add `import Kinship.Examples.Selfing` after `import Kinship.Examples.HalfSiblings` in `Tests/All.lean`.
Run: `lake build +Kinship.Examples.Selfing` then `just test`
Expected: both succeed; 41 first-party modules audited.

- [ ] **Step 3: Commit**

```bash
git add Kinship/Examples/Selfing.lean Tests/All.lean
git commit -m "Add a checked selfing and reciprocal-cross example

Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>"
```

---

### Task 10: Triplets example

**Files:**
- Create: `Kinship/Examples/Triplets.lean`
- Modify: `Tests/All.lean`

- [ ] **Step 1: Create `Kinship/Examples/Triplets.lean`**

```lean
import Kinship.KIN.Realizes

/-!
`m` and `f` have triplets `t1`, `t2`, `t3`, where `t1` and `t2` share a zygote, and twins
`u1`, `u2` of unknown zygosity. `e1` and `e2` are born together after transfer of two
embryos with different genetic parents.
-/

namespace Kinship.Examples.Triplets

inductive Person where
  | m | f | t1 | t2 | t3 | u1 | u2 | p | q | r | s | e1 | e2
  deriving DecidableEq, Fintype, Repr

open Person

def births : Kinship.Pedigree Person where
  eggParent := fun | t1 | t2 | t3 | u1 | u2 => some m | e1 => some p | e2 => some r | _ => none
  spermParent := fun | t1 | t2 | t3 | u1 | u2 => some f | e1 => some q | e2 => some s | _ => none
  generation := fun | m | f | p | q | r | s => 0 | _ => 1
  birth := fun | t1 | t2 | t3 => some 1 | u1 | u2 => some 2 | e1 | e2 => some 3 | _ => none
  zygote := fun | t1 | t2 => some 1 | t3 => some 2 | e1 => some 3 | e2 => some 4 | _ => none
  eggParent_generation := by decide
  spermParent_generation := by decide
  zygote_birth := by decide
  zygote_parents := by decide

theorem acyclic : ∀ x, ¬ births.AncestorOf x x := by decide

theorem monozygotic : births.MonozygoticSiblingOf t1 t2 := by decide
theorem multiple_birth : births.MultipleBirthSiblingOf t1 t3 := by decide
theorem monozygotic_full_siblings : births.FullSiblingOf t1 t2 :=
  births.monozygoticSiblingOf_fullSiblingOf monozygotic (by decide) (by decide)

/-- KIN v1 declares polyzygotic transitive; under the pairwise reading it is not. -/
theorem polyzygotic_not_transitive :
    births.PolyzygoticSiblingOf t1 t3 ∧ births.PolyzygoticSiblingOf t3 t2 ∧
      ¬ births.PolyzygoticSiblingOf t1 t2 := by decide

theorem unknown_zygosity :
    births.MultipleBirthSiblingOf u1 u2 ∧ ¬ births.MonozygoticSiblingOf u1 u2 ∧
      ¬ births.PolyzygoticSiblingOf u1 u2 := by decide

/-- KIN v1 places multiple-birth sibling under full sibling; embryo transfer breaks it. -/
theorem embryo_transfer :
    births.MultipleBirthSiblingOf e1 e2 ∧ ¬ births.FullSiblingOf e1 e2 ∧
      ¬ births.SiblingOf e1 e2 ∧ ¬ births.Consanguineous e1 e2 := by decide
theorem not_relative : ¬ Kinship.Realizes births .biologicalRelative e1 e2 := by decide

theorem realizes_polyzygotic :
    Kinship.Realizes births .polyzygoticMultipleBirthSibling t1 t3 := by decide

end Kinship.Examples.Triplets
```

- [ ] **Step 2: Register, build, verify**

Add `import Kinship.Examples.Triplets` after `import Kinship.Examples.Selfing` in `Tests/All.lean`.
Run: `lake build +Kinship.Examples.Triplets` then `just test`
Expected: both succeed; 42 first-party modules audited.

- [ ] **Step 3: Commit**

```bash
git add Kinship/Examples/Triplets.lean Tests/All.lean
git commit -m "Add a checked multiple-birth example with KIN counterexamples

Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>"
```

---

### Task 11: Model contract `docs/kinship.md`

**Files:**
- Create: `docs/kinship.md`

- [ ] **Step 1: Create `docs/kinship.md`**

```markdown
# Kinship model

`Kinship.Pedigree Ind` records genetic parentage over a caller-supplied individual
type: an optional egg parent and an optional sperm parent per individual, and a
`generation` function that strictly increases from parent to child. The generation
witness makes the parent graph acyclic by construction and is decidable over a
finite type. Optional `birth` and `zygote` labels record multiple births.

The GA4GH Pedigree Standard v1 draft and the KIN ontology v1 draft supplied the
requirements and the vocabulary. The model is tree-first; KIN terms are an
interpretation over derived relations, as `Genome/SO` does for SO terms.

## Generality choices

- Unknown parents are `none`. A founder has both parents unknown.
- The egg and sperm parent may be the same individual, so selfing is representable.
- Nothing refers to sex. Mother and father in the KIN interpretation mean egg
  parent and sperm parent.
- A shared zygote forces a shared birth and identical genetic parents. A shared
  birth forces neither, because embryo transfer can produce multiple-birth
  siblings with different genetic parents.

## Relations

All relations are in `namespace Kinship.Pedigree` and are decidable given
`DecidableEq Ind`, plus `Fintype Ind` where a quantifier is involved. "Known"
means the `Option` is `some`.

| Relation | Meaning |
| --- | --- |
| `EggParentOf p c`, `SpermParentOf p c` | `p` is the egg or sperm parent of `c` |
| `ParentOf p c` | either role; `ChildOf` is its converse |
| `AncestorOf a c` | transitive closure of `ParentOf`; decided by `ancestorSearch` |
| `AncestorOrSelf a c` | `a = c` or ancestor |
| `Consanguineous a b` | distinct, with a common ancestor-or-self |
| `SiblingOf a b` | distinct, sharing at least one known parent |
| `FullSiblingOf a b` | distinct, the same two known parents in either role |
| `HalfSiblingOf a b` | sibling and not full sibling |
| `MaternalHalfSiblingOf`, `PaternalHalfSiblingOf` | half siblings sharing the egg or sperm parent |
| `GrandparentOf g c` and maternal/paternal variants | parent of a parent; the variant names the line through `c`'s egg or sperm parent |
| `GreatGrandparentOf g c` and variants | grandparent of a parent |
| `GrandchildOf`, `GreatGrandchildOf` | converses |
| `ParentalSiblingOf u c` and variants | sibling of a parent of `c` |
| `NiblingOf n u` | converse of `ParentalSiblingOf` |
| `CousinOf a b` and maternal/paternal variants | a parent of `a` is a sibling of a parent of `b`; the variant names `a`'s line and is directed |
| `MultipleBirthSiblingOf a b` | distinct, same recorded birth |
| `MonozygoticSiblingOf a b` | distinct, same recorded zygote |
| `PolyzygoticSiblingOf a b` | same birth, known and distinct zygotes |

Consequences worth knowing:

- Full sibling includes the children of a reciprocal cross.
- A parent shared in different roles gives a half sibling that is neither
  maternal nor paternal (`Kinship.Examples.Selfing`).
- Cousin goes through `SiblingOf`, which includes half siblings, so half cousins
  are cousins.
- Cousin and parental sibling are not irreflexive: after a mating between
  siblings an individual is its own cousin, and after a mating between parent
  and child an individual is its own parental sibling. Theorems about those
  relations take `a ≠ b` where needed.
- Transitivity of full sibling, multiple-birth sibling and monozygotic sibling
  is stated for distinct individuals, which is unavoidable for an irreflexive
  symmetric relation.
- Twins with unknown zygosity are multiple-birth siblings and neither
  monozygotic nor polyzygotic.

## KIN interpretation

`Kinship.Realizes P term a b` is ordered from subject `a` to object `b`, as
GA4GH directs its `Relationship` records. Identifiers are from the KIN v1 draft
([ga4gh/pedigree_family_history_terminology#55](https://github.com/ga4gh/pedigree_family_history_terminology/pull/55)).

| Term | KIN id | Relation |
| --- | --- | --- |
| biologicalRelative | KIN_002 | `Consanguineous ∨ MonozygoticSiblingOf` |
| biologicalParent | KIN_200 | `ParentOf` |
| biologicalChild | KIN_032 | `ChildOf` |
| biologicalMother | KIN_027 | `EggParentOf` |
| biologicalFather | KIN_028 | `SpermParentOf` |
| biologicalSibling | KIN_007 | `SiblingOf` |
| fullSibling | KIN_008 | `FullSiblingOf` |
| halfSibling | KIN_012 | `HalfSiblingOf` |
| maternalHalfSibling | KIN_054 | `MaternalHalfSiblingOf` |
| paternalHalfSibling | KIN_055 | `PaternalHalfSiblingOf` |
| multipleBirthSibling | KIN_009 | `MultipleBirthSiblingOf` |
| monozygoticMultipleBirthSibling | KIN_010 | `MonozygoticSiblingOf` |
| polyzygoticMultipleBirthSibling | KIN_011 | `PolyzygoticSiblingOf` |
| biologicalGrandparent | KIN_207 | `GrandparentOf` |
| biologicalMaternalGrandparent | KIN_208 | `MaternalGrandparentOf` |
| biologicalPaternalGrandparent | KIN_209 | `PaternalGrandparentOf` |
| biologicalGrandchild | KIN_036 | `GrandchildOf` |
| biologicalGreatGrandparent | KIN_210 | `GreatGrandparentOf` |
| biologicalMaternalGreatGrandparent | KIN_211 | `MaternalGreatGrandparentOf` |
| biologicalPaternalGreatGrandparent | KIN_212 | `PaternalGreatGrandparentOf` |
| biologicalGreatGrandchild | KIN_047 | `GreatGrandchildOf` |
| biologicalParentalSibling | KIN_201 | `ParentalSiblingOf` |
| biologicalMaternalParentalSibling | KIN_202 | `MaternalParentalSiblingOf` |
| biologicalPaternalParentalSibling | KIN_203 | `PaternalParentalSiblingOf` |
| biologicalNibling | KIN_215 | `NiblingOf` |
| biologicalCousin | KIN_204 | `CousinOf` |
| biologicalMaternalCousin | KIN_205 | `MaternalCousinOf` |
| biologicalPaternalCousin | KIN_206 | `PaternalCousinOf` |

Approximation: KIN defines biological mother as egg provider and gestational
carrier, and separates ovum and sperm donors from mother and father. This
version records genetic parentage only, so mother means egg parent, father
means sperm parent, and maternal and paternal variants follow the egg and sperm
lines. `biologicalRelative` includes monozygotic siblings because they share a
genome even when no ancestor is recorded.

Not interpreted: `isRelativeOf` (KIN_001, includes social relatives), sperm
donor (KIN_004), gestational carrier (KIN_005), surrogate ovum donor (KIN_006),
mitochondrial donor (KIN_029), ovum donor (KIN_038), the social subtree under
`isSocialLegalRelativeOf` (KIN_019), and all deprecated terms.

`Kinship/KIN/Realizes.lean` checks, against the model, the inverse pairs, the
symmetry and transitivity declarations that hold, the five property chains, and
the subproperty edges among interpreted terms.

## Divergences from the KIN and GA4GH v1 drafts

The first three are backed by checked counterexamples in `Kinship/Examples/`;
the last two are consequences of the representation.

1. KIN_205 and KIN_206 (maternal and paternal cousin) are declared symmetric.
   From the other cousin's perspective the line may differ, so the model treats
   them as directed (`ThreeGenerations.maternal_cousin_not_symmetric`).
2. KIN_011 (polyzygotic multiple-birth sibling) is declared transitive. Under
   the pairwise reading it is not; under a birth-event reading it would be, and
   the draft does not say which is meant (`Triplets.polyzygotic_not_transitive`).
3. KIN_009 (multiple-birth sibling) is a subproperty of KIN_008 (full sibling).
   Embryo transfer breaks this; the model keeps them independent
   (`Triplets.embryo_transfer`).
4. The GA4GH documentation says an OWL reasoner can detect parent-child cycles.
   OWL 2 DL cannot declare a transitive ancestor relation irreflexive, so the
   model carries acyclicity as the `generation` witness instead.
5. KIN_008, 009 and 010 are declared symmetric and transitive. Under OWL
   semantics anyone with a full sibling is then their own full sibling. The
   model keeps these relations irreflexive and states transitivity for distinct
   individuals only.

## Deferred

- Gestational carrier and donor roles, which would make KIN_004, 005, 006, 027,
  028, 029 and 038 exact; they attach as further optional parent fields.
- Social and legal relations (KIN_019 subtree), as a separate relation set.
- Sex, gender, names, dates, population descriptors, external identifiers,
  pedigree status and narrative, as attributes outside the relational core.
- GA4GH `Relationship` records, the tree-versus-relationship consistency rule,
  and reduced-form normalization, as an adapter once the v1 draft lands.
- Kinship and inbreeding coefficients over `ℚ` by recursion on `generation`.
- Mendelian consistency of genotypes against `Genome.Variant`, as an explicit
  integration module.
- A PED format adapter under `Kinship/Format/`.
```

- [ ] **Step 2: Commit**

```bash
git add docs/kinship.md
git commit -m "Document the kinship model contract and KIN divergences

Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>"
```

---

### Task 12: README and organization docs

**Files:**
- Modify: `README.md`
- Modify: `docs/organization.md`

- [ ] **Step 1: Update the README introduction**

Replace the first paragraph of `README.md`:

```markdown
A Lean 4 library of checked biological models, organized into independent
`Genome`, `Biochemistry`, and `Kinship` domains. Genomics covers finite
coordinates, interval relations, splicing, coding sequences, reference-checked
edits, and partial assembly mappings. Biochemistry starts with exact reaction
stoichiometry and conservation of atoms and charge. Kinship models pedigrees as
acyclic genetic parentage graphs with derived family relations.
```

Also change the sentence `Import the public domain libraries with `import Genome` or `import Biochemistry`,` to `Import the public domain libraries with `import Genome`, `import Biochemistry`, or `import Kinship`,` and the sentence starting `` `Genome/` and `Biochemistry/` are sibling domain roots`` to `` `Genome/`, `Biochemistry/`, and `Kinship/` are sibling domain roots``.

- [ ] **Step 2: Add a Kinship section after the "Biochemistry MVP" section**

Insert before the `## Genomic acceptance example` heading:

```markdown
## Kinship

A `Kinship.Pedigree` records an optional egg parent and sperm parent per
individual and a generation witness that makes the parent graph acyclic by
construction. Ancestor, sibling, half and full sibling, grandparent, parental
sibling, cousin, consanguinity, and multiple-birth relations are derived from it
with proofs and decided by a fuel-bounded search. The
[KIN ontology](Kinship/KIN/Realizes.lean) biological subset is interpreted over
those relations, and the axioms KIN states are checked as theorems. Checked
examples cover [three generations](Kinship/Examples/ThreeGenerations.lean),
[half siblings](Kinship/Examples/HalfSiblings.lean),
[selfing and reciprocal crosses](Kinship/Examples/Selfing.lean), and
[multiple births](Kinship/Examples/Triplets.lean), including counterexamples to
three axioms in the KIN v1 draft. See [the kinship model](docs/kinship.md).
```

- [ ] **Step 3: Update `docs/organization.md`**

In the directory tree, after the `Biochemistry/` block and before `Tests/`, insert:

```text
Kinship.lean                  public kinship imports
Kinship/
  Pedigree.lean Ancestry.lean Relations.lean MultipleBirth.lean
  KIN/                        KIN vocabulary and interpretation
  Examples/                   checked pedigree examples
```

In the "Dependency direction" paragraph, change `In particular, `Biochemistry` does not import `Genome`.` to `In particular, neither `Biochemistry` nor `Kinship` imports `Genome`, and neither imports the other.`

- [ ] **Step 4: Final verification**

Run: `just test`
Expected: success, 42 first-party modules audited, only standard axioms.

Run: `git status --short`
Expected: only `README.md` and `docs/organization.md` modified.

- [ ] **Step 5: Commit**

```bash
git add README.md docs/organization.md
git commit -m "Describe the Kinship domain in the README and organization docs

Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>"
```
