import Equilateral.WalshSpectrum
import Mathlib.Data.Finset.SymmDiff

/-!
# Interfaces for the subquadratic construction

A profile consists of scalar tables, two ways of reading them, and a collection
of binary apertures. A local chart describes the spectrum *after* the profile is
implemented by actual coordinate tables.
-/

noncomputable section

open scoped Classical symmDiff

namespace Equilateral.Lower

/-- The two halves of a tag are dual to one another. -/
abbrev Tag (E : Type) [AddCommGroup E] [Module (ZMod 2) E] := E × Label E

variable {E : Type} [AddCommGroup E] [Module (ZMod 2) E]

/-- The canonical quadratic form on the tag space. -/
def chirp (t : Tag E) : ZMod 2 := t.2 t.1

/-- The polar form identifies tag frequencies with tags. -/
def polar (β t : Tag E) : ZMod 2 := β.2 t.1 + t.2 β.1

/-- A lookup reads one atom. A signed sum reads a full chirped Walsh coefficient. -/
def readTag [Fintype E] (lookup : Bool) (P : Tag E → ℝ) (β : Tag E) : Atom :=
  if lookup then D (P β)
  else ∑ t : Tag E, walshSign (chirp t + polar β t) • D (P t)

/-- The basic data of a family of stage rows. A channel has one fixed
symmetric-difference mask, scale and sign character, common to all stages. -/
structure Profile (K I E C : Type) [AddCommGroup I] [Module (ZMod 2) I]
    [AddCommGroup E] [Module (ZMod 2) E] where
  S : I → Finset K
  Z : C → Finset K
  lookup : C → Bool
  b : C → Label I
  gain : C → ℝ
  gain_pos : ∀ c, 0 < gain c
  P : C → I → Tag E → ℝ

namespace Profile

variable {K I C : Type} [AddCommGroup I] [Module (ZMod 2) I] [Fintype E]
    [DecidableEq K] (R : Profile K I E C)

/-- The scalar row at a tag, before marker signs and the common normalization. -/
def v (β : Tag E) (i : I) (c : C) : Atom :=
  (chi i (R.b c) * R.gain c * (2 : ℝ) ^ (R.S i ∆ R.Z c).card) •
    readTag (R.lookup c) (R.P c i) β

def Orthogonal [Fintype C] (p T : ℝ) : Prop :=
  ∀ β i j, (∑ c, Q p (R.v β i c) (R.v β j c)) = if i = j then T else 0

/-- A sparse channel needs to be projected only on this support. -/
def Supported (c : C) (β : Tag E) : Prop := ∃ i, R.v β i c ≠ 0

end Profile

/-- The local chart has one exceptional line. The zero of the macro contributes
nothing to the diagonal. At regular frequencies the rows of each channel have
support in a translated copy of its tag support. -/
structure LocalChart (W R G Z C : Type) [Field W] [Module (ZMod 2) W] [Fintype W]
    [AddCommGroup R] [Module (ZMod 2) R] [Fintype R]
    [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]
    [AddCommGroup Z] [Module (ZMod 2) Z] [Fintype Z] [Fintype C]
    (p T : ℝ) (supp : C → Z → Prop) where
  P : C → Label (((W × W) × (R × G)) × Z) → ℝ
  at_zero : ∀ r g z, tableDiagonal p P (((0,0),(r,g)),z) = 0
  regular : ∀ a s r g z, s ≠ 0 → tableDiagonal p P (((a,s),(r,g)),z) = T
  cap : ∀ f, tableDiagonal p P f ≤ 4 * T
  orthogonal : ∀ a s r g g' z, s ≠ 0 → g ≠ g' →
    tableGram p P (((a,s),(r,g)),z) (((a,s),(r,g')),z) = 0
  support : ∀ a s r, s ≠ 0 → ∃ β : Z, ∀ c g z,
    row (P c) (((a,s),(r,g)),z) ≠ 0 → supp c (z+β)

end Equilateral.Lower
