import Equilateral.LowerWord
import Equilateral.LowerEstimates

/-!
# Specification of the supplementary lookup channels

The input is the diagonal energy of the main channel. The supplementary
channels bring the diagonal to six and have a prescribed response to a
single newly failed test.
-/

noncomputable section
open scoped Classical
namespace Equilateral.Lower.Plan

open Stage
variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

/-- The diagonal energy of the normalized main rows. -/
structure Energy where
  val : P.Cube → P.Word → Stage J b → ℝ
  continuous : ∀ β i, Continuous fun x => val x β i
  range : ∀ x ∈ P.box, ∀ β i, val x β i ∈ Set.Icc 0 3
  good : ∀ x ∈ P.box, ∀ β i v, P.fail v β = none →
    val x (P.clip (v.val+1) β) i = val x (P.clip v.val β) i
  change : ∀ x ∈ P.box, ∀ β i (v : Fin J),
    |val x (P.clip (v.val+1) β) i - val x (P.clip v.val β) i| ≤
      64 * P.ε ^ 2 * frac b v ^ 9

variable [NeZero J]

/-- Lookup rows and the estimates needed for the simultaneous face argument. -/
structure Lookup (A : P.Energy) (mask : Masks P.U P.u P.L) where
  C : Type
  [finC : Fintype C]
  Z : C → Type
  [addZ : ∀ c, AddCommGroup (Z c)]
  [modZ : ∀ c, Module (ZMod 2) (Z c)]
  [finZ : ∀ c, Fintype (Z c)]
  R : P.Cube → Profile (Slot P.U P.L) (Stage J b) P.S.E C
  common : ∀ x, (R x).S = mask.S
  π : ∀ c, Tag P.S.E →ₗ[ZMod 2] Z c
  support : ∀ x ∈ P.box, ∀ c, Set.InjOn (π c) {β | (R x).Supported c β}
  cost : ∑ c, Fintype.card (Z c) ≤ 10 * Fintype.card (Tag P.S.E)
  pair : P.Cube → P.Word → Stage J b → Stage J b → ℝ
  pair_eq : ∀ x ∈ P.box, ∀ β i k, pair x β i k =
    ∑ c, Q p ((R x).v (P.S.e β) i c) ((R x).v (P.S.e β) k c)
  continuous : ∀ β i k, Continuous fun x => pair x β i k
  diag : ∀ x ∈ P.box, ∀ β i, A.val x β i + pair x β i i = 6
  small : ∀ x ∈ P.box, ∀ β i k, P.n k < P.n i →
    |pair x (P.clip (level i k).val β) i k| * (P.H i / P.H k) ≤ 100 * P.ε
  good : ∀ x ∈ P.box, ∀ β i k v, P.fail v β = none →
    pair x (P.clip (v.val+1) β) i k = pair x (P.clip v.val β) i k
  faces : ∀ x ∈ P.box, ∀ β i k v, P.n k < P.n i → level i k ≤ v → P.fail v β ≠ none →
    ∀ s : ℝ, |s| = 1 → x (i,k,P.clip (v.val+1) β,some v) = s →
    P.ε * frac b v ^ 6 ≤
      s * (pair x (P.clip (v.val+1) β) i k - pair x (P.clip v.val β) i k)

attribute [instance] Lookup.finC Lookup.addZ Lookup.modZ Lookup.finZ

end Equilateral.Lower.Plan
