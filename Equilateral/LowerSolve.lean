import Equilateral.LowerEquations
import Equilateral.LowerProjection
import Equilateral.BinarySize

/-!
# The complete scalar profile

One channel uses the slow aperture and all tags. The supplementary
channels keep their own projections. The mask identities give exactly
the normalization used in the coupled equations.
-/

noncomputable section
open scoped Classical symmDiff
open Finset
namespace Equilateral.Lower.Plan
open Stage

variable {p : ℝ} {b M J : ℕ} [NeZero J] (P : Plan p b M J) (T : P.Core)
  {mask : Masks P.U P.u P.L} (R : P.Lookup T.energy mask)

namespace Solve

def profile (x : P.Cube) : Profile (Slot P.U P.L) (Stage J b) P.S.E (Option R.C) where
  S := mask.S
  Z := fun | none => ∅ | some c => (R.R x).Z c
  lookup := fun | none => false | some c => (R.R x).lookup c
  b := fun | none => 0 | some c => (R.R x).b c
  gain := fun | none => ((2:ℝ)^mask.cSlow)⁻¹ | some c => (R.R x).gain c
  gain_pos := by
    rintro (_|c)
    · exact inv_pos.mpr (by positivity)
    · exact (R.R x).gain_pos c
  P := fun | none => T.f x | some c => (R.R x).P c

theorem v_none (x : P.Cube) (β : Tag P.S.E) (i : Stage J b) :
    (profile P T R x).v β i none = (P.H i)⁻¹ • readTag false (T.f x i) β := by
  have hc : (mask.S i).card + 2 * P.n i = mask.cSlow := mask.slow_card i
  have h : ((2:ℝ)^mask.cSlow)⁻¹ * 2^(mask.S i).card = (P.H i)⁻¹ := by
    rw [← hc, pow_add, H]
    field_simp
  have hempty : mask.S i ∆ (∅ : Finset (Slot P.U P.L)) = mask.S i := by
    ext; simp [mem_symmDiff]
  simp [profile, Profile.v, hempty, h]

theorem v_some (x : P.Cube) (β : Tag P.S.E) (i : Stage J b) (c : R.C) :
    (profile P T R x).v β i (some c) = (R.R x).v β i c := by
  simp only [profile, Profile.v, R.common]

theorem pairing (x : P.Cube) (hx : x ∈ P.box) (β : P.Word) (i k : Stage J b) :
    (∑ c, Q p ((profile P T R x).v (P.S.e β) i c) ((profile P T R x).v (P.S.e β) k c)) =
      pair P T R x β i k := by
  rw [Fintype.sum_option, pair, T.pair_eq, R.pair_eq _ hx]
  simp only [v_none, v_some]

theorem orthogonal (x : P.Cube) (hx : x ∈ P.box) (hz : system P T R x = 0) :
    (profile P T R x).Orthogonal p 6 := by
  intro β i k
  obtain ⟨β,rfl⟩ := P.S.e.surjective β
  by_cases h : i = k
  · subst k
    rw [ite_eq_left rfl, pairing P T R x hx, pair, ← T.diag]
    exact R.diag x hx β i
  rw [ite_eq_right h]
  rcases lt_or_gt_of_ne (P.n_injective.ne h) with hik | hik
  · simp_rw [Q_comm p ((profile P T R x).v _ i _)]
    rw [pairing P T R x hx]
    exact pair_zero P T R hx hz hik β
  · rw [pairing P T R x hx]
    exact pair_zero P T R hx hz hik β

def proj (x : P.Cube) (hx : x ∈ P.box) (c : Option R.C) :
    Projection (Tag P.S.E) ((profile P T R x).Supported c) := by
  cases c with
  | none =>
    exact { Z := Tag P.S.E, π := LinearMap.id, support := fun _ _ _ _ h => h }
  | some c =>
    refine { Z := R.Z c, π := R.π c, support := ?_ }
    apply (R.support x hx c).mono
    intro β h
    obtain ⟨i,hi⟩ := h
    exact ⟨i, by rw [v_some] at hi; exact hi⟩

theorem proj_cost (x : P.Cube) (hx : x ∈ P.box) :
    (∑ c, Fintype.card (proj P T R x hx c).Z) ≤ 11 * Fintype.card (Tag P.S.E) := by
  rw [Fintype.sum_option]
  change Fintype.card (Tag P.S.E) + (∑ c, Fintype.card (R.Z c)) ≤ _
  have hc := R.cost
  omega

omit [NeZero J] in
theorem bits_E : bits P.S.E = ∑ j, (P.B.a j + P.B.t j) := by
  apply bits_from_card
  apply Nat.pow_left_injective (by decide : 2 ≠ 0)
  have h := Fintype.card_congr P.S.e
  rw [Fintype.card_pi, Fintype.card_prod, card_label, ← sq] at h
  simp_rw [Alphabet.size, ← pow_add, prod_pow, prod_pow_eq_pow_sum] at h
  exact h.symm

end Solve

/-- Package the exact scalar rows and all size bounds. -/
theorem assemble (mask : Masks P.U P.u P.L) (R : P.Lookup T.energy mask) :
    Nonempty (ScalarStage p ((2^b)^J) (2*P.L*M + M + 11)) := by
  obtain ⟨x,hx,hz⟩ := Solve.solve P T R
  refine ⟨{
    K := Slot P.U P.L
    I := Stage J b
    E := P.S.E
    C := Option R.C
    Z := fun c => (Solve.proj P T R x hx c).Z
    addZ := fun c => (Solve.proj P T R x hx c).addZ
    modZ := fun c => (Solve.proj P T R x hx c).modZ
    finZ := fun c => (Solve.proj P T R x hx c).finZ
    R := Solve.profile P T R x
    π := fun c => (Solve.proj P T R x hx c).π
    orthogonal := Solve.orthogonal P T R x hx hz
    support := fun c => (Solve.proj P T R x hx c).support
    stages := Stage.card J b
    slots := ?_
    tags := ?_
    cost := ?_ }⟩
  · rw [card_slot]
    calc
      _ ≤ 2 * P.L * (M * (2^b)^J) := Nat.mul_le_mul_left _ P.B.slots
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · change bits P.S.E ^ 2 ≤ _
    rw [Solve.bits_E]
    exact P.B.tags.trans (Nat.mul_le_mul_right _ (by omega))
  · exact (Solve.proj_cost P T R x hx).trans (Nat.mul_le_mul_right _ (by omega))

end Equilateral.Lower.Plan
