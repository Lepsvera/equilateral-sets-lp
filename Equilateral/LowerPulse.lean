import Equilateral.LowerChannels

/-!
# Reading the gains in the physical profile
-/
noncomputable section
open scoped Classical symmDiff
open Finset
namespace Equilateral.Lower.Plan
open Stage

private theorem mask_gain {a L u c : ℕ} (h : a + 2 * L * u = c) :
    ((2:ℝ)^c)⁻¹ * 2^a = (((2:ℝ)^(2*u))^L)⁻¹ := by
  rw [← h, pow_add, ← pow_mul, show 2 * L * u = 2 * u * L by ring]
  field_simp

variable {p : ℝ} {b M J : ℕ} [NeZero J] (P : Plan p b M J)
    (A : P.Energy) (mask : Masks P.U P.u P.L)

theorem profile_none (x : P.Cube) (β : P.Word) (i : Stage J b) :
    (P.profile A mask x).v (P.S.e β) i none =
      (1 * (P.H i^P.L)⁻¹) • D (pulse p 1 (P.H i^P.L) (P.denseRadius A x β i)) := by
  have h : ((2:ℝ)^mask.cFast)⁻¹ * 2^(mask.S i ∆ mask.fast).card = (P.H i^P.L)⁻¹ :=
    mask_gain (mask.fast_card i)
  simp [Profile.v, profile, readTag, lookupInput, h]

theorem profile_some (x : P.Cube) (β : P.Word) (i : Stage J b)
    (v : Fin J) (a : (P.S.A v).Name) (r s : Res b v) (o : Bool) :
    (P.profile A mask x).v (P.S.e β) i (some ⟨v,a,r,s,o⟩) =
      (chi i (edgeLabel r s o) * (P.Hhigh i v^P.L)⁻¹) •
        D (if P.fail v β = some a then
          pulse p (P.edgeWeight v r s) (P.Hhigh i v ^ P.L) (P.edgeRadius x β v r s o i)
          else 0) := by
  have h : ((2:ℝ)^mask.cSparse v)⁻¹ * 2^(mask.S i ∆ mask.sparse v).card =
      (P.Hhigh i v^P.L)⁻¹ := mask_gain (mask.sparse_card i v)
  simp [Profile.v, profile, readTag, lookupInput, mul_assoc, h]

theorem profile_none_pair (x : P.Cube) (β : P.Word) (i k : Stage J b) :
    Q p ((P.profile A mask x).v (P.S.e β) i none)
      ((P.profile A mask x).v (P.S.e β) k none) = P.dense A x β i k := by
  have hi := pow_pos (P.Hpos i) P.L
  have hk := pow_pos (P.Hpos k) P.L
  rw [P.profile_none,P.profile_none,pulse_pair P.ppos zero_le_one hi hk, one_mul, one_mul, one_mul]
  rfl

theorem profile_some_pair (x : P.Cube) (β : P.Word) (i k : Stage J b)
    (v : Fin J) (a : (P.S.A v).Name) (r s : Res b v) (o : Bool) :
    Q p ((P.profile A mask x).v (P.S.e β) i (some ⟨v,a,r,s,o⟩))
      ((P.profile A mask x).v (P.S.e β) k (some ⟨v,a,r,s,o⟩)) =
        if P.fail v β = some a then P.edge x β v r s o i k else 0 := by
  rw [P.profile_some, P.profile_some]
  by_cases hf : P.fail v β = some a
  · simp only [ite_eq_left hf]
    exact pulse_pair P.ppos (P.edgeWeight_nonneg v r s)
      (pow_pos (P.Hhigh_pos _ _) _) (pow_pos (P.Hhigh_pos _ _) _) _ _ _ _
  · simp [hf]

theorem profile_pair (x : P.Cube) (β : P.Word) (i k : Stage J b) :
    P.dense A x β i k + P.sparse x β i k =
      ∑ c, Q p ((P.profile A mask x).v (P.S.e β) i c)
        ((P.profile A mask x).v (P.S.e β) k c) := by
  rw [Fintype.sum_option, P.profile_none_pair, Fintype.sum_sigma]
  apply congrArg (P.dense A x β i k + ·)
  refine sum_congr rfl fun v _ ↦ ?_
  simp only [Fintype.sum_prod_type, P.profile_some_pair]
  cases _hf : P.fail v β with
  | none => simp
  | some a =>
    simp only [Option.some.injEq, reduceCtorEq, ite_false]
    rw [sum_eq_single a]
    · simp only [ite_true, band]
    · intro a' _ hne
      simp [hne.symm]
    · simp

end Equilateral.Lower.Plan
