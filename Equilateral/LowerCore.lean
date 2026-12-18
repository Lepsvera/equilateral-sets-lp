import Equilateral.LowerLookup

/-!
# Interface between the main table and the supplementary channels

The main table uses a full tag transform and a common slow aperture. Its
pairing function is given on words so that one new failure can be studied
at a time. At the last differing digit of two stages the corresponding
main control has a definite signed response on the two faces of the cube.
-/

noncomputable section
namespace Equilateral.Lower.Plan

open Stage
variable {p : ℝ} {b M J : ℕ} [NeZero J] (P : Plan p b M J)

/-- The normalized main channel and the estimates for the face argument. -/
structure Core where
  f : P.Cube → Stage J b → Tag P.S.E → ℝ
  pair : P.Cube → P.Word → Stage J b → Stage J b → ℝ
  pair_eq : ∀ x β i k, pair x β i k = Q p
    ((P.H i)⁻¹ • readTag false (f x i) (P.S.e β))
    ((P.H k)⁻¹ • readTag false (f x k) (P.S.e β))
  continuous : ∀ β i k, Continuous fun x => pair x β i k
  energy : P.Energy
  diag : ∀ x β i, energy.val x β i = pair x β i i
  good : ∀ x ∈ P.box, ∀ β i k v, P.fail v β = none →
    pair x (P.clip (v.val+1) β) i k = pair x (P.clip v.val β) i k
  history : ∀ x ∈ P.box, ∀ β i k (n : ℕ), n ≤ J →
    pair x (P.clip n β) i k = pair x (P.hist n β) i k
  change : ∀ x ∈ P.box, ∀ β i k (v : Fin J),
    |pair x (P.clip (v.val+1) β) i k - pair x (P.clip v.val β) i k| ≤
      64 * P.ε ^ 2 * frac b v ^ 9
  faces : ∀ x ∈ P.box, ∀ β i k, P.n k < P.n i → ∀ s : ℝ, |s| = 1 →
    x (i,k,P.hist (level i k).val β,none) = s →
    200 * P.ε ≤ s * pair x (P.clip (level i k).val β) i k * (P.H i / P.H k)

end Equilateral.Lower.Plan
