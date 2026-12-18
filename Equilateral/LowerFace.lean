import Equilateral.LowerNeighbors

/-!
# Signs on the faces of the main contact cube

At either endpoint of a control its contact pairs with the corresponding
older head with a fixed signed margin. The tail of that head, the remote
prefix and all remaining contacts use only a small fraction of the margin.
There is no need to differentiate the parameter-dependent correction.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan

open Stage
variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

/-- A sign can cost at most the absolute error in a signed lower bound. -/
private theorem signed_error {s x a : ℝ} (hs : |s| = 1) (hx : |x| ≤ a) :
    -a ≤ s*x :=
  (abs_le.mp (show |s*x| ≤ a by rw [abs_mul,hs,one_mul]; exact hx)).1

theorem contact_head (h : Estimates P.toConstants) (k : Stage J b) {s : ℝ} (hs : |s| = 1) :
    1000 * P.ε * P.H k ^ 2 ≤ s * Q p (contact P.δ (P.a k) s) (D (P.a k)) := by
  have he : Q p (contact P.δ (P.a k) 1) (D (P.a k)) =
      P.H k ^ 2 * Q p (contact P.δ 1 1) (D 1) := by
    have hd := Q_dilate_pos p (P.apos k) (contact P.δ 1 1) (D 1)
    rw [← contact_dilate, dilate_D, mul_one, P.a_pow] at hd
    exact hd
  have hh := mul_le_mul_of_nonneg_left h.face (sq_nonneg (P.H k))
  rw [mul_comm]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl|rfl
  · rw [one_mul, he]
    exact hh
  · rw [contact_neg, map_neg, LinearMap.neg_apply, neg_one_mul, neg_neg, he]
    exact hh

private theorem add_face_errors {s X Y Z U N ε : ℝ} (hs : |s| = 1)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hU : 0 ≤ U) (hN : 1 ≤ N)
    (hX : |X| ≤ ε^2 * U) (hY : |Y| ≤ N * ε^2 * U) (hZ : 900 * ε * U ≤ s*Z) :
    200 * ε * U ≤ s * (X + (N * Z + Y)) := by
  have hN' := zero_lt_one.trans_le hN
  have he : ε^2 ≤ ε := by nlinarith
  have hx := mul_le_mul_of_nonneg_right he hU
  have hy := mul_le_mul_of_nonneg_left hx hN'.le
  have hz := mul_le_mul_of_nonneg_left hZ hN'.le
  have hu := le_mul_of_one_le_left (mul_nonneg hε.le hU) hN
  linarith only [signed_error hs hX, signed_error hs hY, hx, hy, hz, hu, mul_nonneg hε.le hU]

variable [NeZero J]
namespace Main

variable {P} (T : P.Main) (h : Estimates P.toConstants)
  (x : P.Cube) (hx : x ∈ P.box) (β : P.Word) {i k : Stage J b} {s : ℝ}

include h hx in
theorem head_hit (k : Stage J b) (hs : |s| = 1) :
    900 * P.ε * P.H k^2 ≤ s * Q p (contact P.δ (P.a k) s) (T.row x β k J) := by
  have hm : s ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp hs.le
  have hq := (contact_weight P.ppos P.δpos P.δle (P.apos k) hm).Q_le
    (T.rest_bound x hx β k) P.ppos P.hq
  rw [P.a_half, map_sub] at hq
  have he : P.ε ^ 2 ≤ P.ε := by nlinarith [P.εpos,P.εle_one]
  have hmul := mul_le_mul_of_nonneg_right he (sq_nonneg (P.H k))
  linarith only [signed_error hs hq, hmul, P.contact_head h k hs,
    mul_nonneg P.εpos.le (sq_nonneg (P.H k))]

include h hx in
theorem raw_face (hik : P.n k < P.n i)
    (hg : ∀ j : Fin J, level i k ≤ j → P.fail j β = none)
    (hs : |s| = 1) (hface : P.contactControl i (level i k) x β k = s) :
    200 * P.ε * P.H k ^ 2 ≤ s * Q p (T.row x β i J) (T.row x β k J) := by
  have hk : k ∈ P.active i (level i k) := (P.mem_active _ _ _).mpr ⟨hik,le_rfl⟩
  rw [T.row_run x β i (level i k) hg, P.group_sum, map_add, LinearMap.add_apply,
    Q_sum_left, ← add_sum_erase _ _ hk]
  have he : Q p (P.entry x β i k) (T.row x β k J) =
      P.count (level i k).val * Q p (contact P.δ (P.a k) s) (T.row x β k J) := by
    rw [entry, hface, Q_smul_left]
  rw [he]
  exact add_face_errors hs P.εpos P.εle_one (sq_nonneg _) (P.count_ge _)
    ((T.before_bound h x hx β hik rfl).trans
      (mul_le_mul_of_nonneg_right (P.tol_sq _) (sq_nonneg _)))
    (T.neighbors h x hx β i k) (T.head_hit h x hx β k hs)

include h hx in
theorem faces (hik : P.n k < P.n i) (hs : |s| = 1)
    (hf : x (i,k,P.hist (level i k).val β,none) = s) :
    200 * P.ε ≤ s * T.pair x (P.clip (level i k).val β) i k * (P.H i / P.H k) := by
  have hk := P.Hpos k
  rw [T.pair_scale, le_div_iff₀ (by positivity)]
  apply T.raw_face h x hx _ hik (fun _ hj => P.fail_clip_ge _ hj) hs
  rwa [contactControl, P.hist_clip _ le_rfl]

/-- The single slow channel, packaged for the simultaneous cube argument. -/
def core : P.Core where
  f x i := T.f i x ∘ P.S.e.symm
  pair := T.pair
  pair_eq x β i k := by simp only [pair, normalized, row, P.raw_top]
  continuous := T.pair_continuous
  energy := T.energy
  diag _ _ _ := rfl
  good x _ β i k := T.pair_good x β i k
  history x _ β i k := T.pair_history x β i k
  change := T.pair_change
  faces x hx β _ _ hik _ hs hf := T.faces h x hx β hik hs hf

end Main

theorem core_exists (h : Estimates P.toConstants) : Nonempty P.Core := by
  obtain ⟨T⟩ := P.main_exists
  exact ⟨T.core h⟩

end Equilateral.Lower.Plan
