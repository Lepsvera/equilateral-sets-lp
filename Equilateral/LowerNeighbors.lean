import Equilateral.LowerRemote

/-!
# All contacts other than the selected one

A smaller scale is controlled by the positive semidefinite estimate.
A larger one uses cancellation of both moments. The gap always pays for
one full prefix at the level of the two scales being compared. When two
heads are contacted in the same band, their prefix multiplicities already
agree, so this single allowance covers every case.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan

open Stage
variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

theorem tol_frac (j : Fin J) : P.tol j ≤ P.ε^2 * frac b j ^ 2 := by
  exact (P.tol_le j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (frac_pos b j).le (frac_le b j) (by decide)) (sq_nonneg _))

theorem tol_sq (j : Fin J) : P.tol j ≤ P.ε^2 :=
  (P.tol_frac j).trans (mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (frac_pos b j).le (frac_le b j)))

theorem far_allowance (j : Fin J) :
    8 * (P.r j : ℝ) * P.remCost j ≤ P.tol j := by
  have hp := P.remCost_pos j
  have h : (8:ℝ) ≤ 128 * P.q j := by linarith [P.q_ge j]
  refine le_trans ?_ (P.remCost_small j)
  gcongr

theorem near_allowance (j : Fin J) :
    16 * (P.r j : ℝ) / P.sep j ≤ P.tol j := by
  have hs := P.sep_pos j
  have h₁ : (16:ℝ) ≤ 128 * P.C * P.q j := by nlinarith [P.q_ge j, P.hC]
  have h₂ : (P.r j : ℝ) ≤ (P.r j : ℝ)^4 :=
    le_self_pow₀ (P.r_ge j) (by decide)
  refine le_trans ?_ (P.gap_small j)
  gcongr

variable [NeZero J]

/-- All heads contacted from the given band onwards. -/
def active (i : Stage J b) (j : Fin J) :=
  univ.filter fun l : Stage J b => P.n l < P.n i ∧ j ≤ level i l

@[simp] theorem mem_active (i l : Stage J b) (j : Fin J) :
    l ∈ P.active i j ↔ P.n l < P.n i ∧ j ≤ level i l := by simp [active]

def entry (x : P.Cube) (β : P.Word) (i l : Stage J b) :=
  P.count (level i l).val • contact P.δ (P.a l) (P.contactControl i (level i l) x β l)

theorem group_sum (x : P.Cube) (β : P.Word) (i : Stage J b) (j : Fin J) :
    ∑ v ∈ tail J j.val, P.group i v x β = ∑ l ∈ P.active i j, P.entry x β i l := by
  unfold group anchors
  simp_rw [sum_filter]
  rw [sum_comm]
  unfold active
  rw [sum_filter]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : P.n l < P.n i ∧ j ≤ level i l
  · rw [ite_eq_left h, sum_eq_single (level i l), ite_eq_left ⟨h.1,rfl⟩]
    · rfl
    · intro v _ hv
      exact ite_eq_right (fun h' => hv h'.2.symm)
    · exact fun hn => (hn (mem_tail.mpr h.2)).elim
  · rw [ite_eq_right h]
    refine sum_eq_zero fun v hv => ite_eq_right ?_
    rintro ⟨hn,he⟩
    exact h ⟨hn, by rw [he]; exact mem_tail.mp hv⟩

theorem count_compare {i k l : Stage J b} (hl : l ∈ P.active i (level i k)) :
    P.count (level i l).val ≤ P.count (level i k).val * P.r (level k l) := by
  obtain ⟨hn,hj⟩ := (P.mem_active _ _ _).mp hl
  rcases eq_or_lt_of_le hj with he|he
  · rw [← he]
    exact le_mul_of_one_le_right (P.count_pos _).le (P.r_ge _)
  · have hil : i ≠ l := fun f => hn.ne (congrArg P.n f.symm)
    rw [(level_stable hil he).2.1]
    exact (P.count_le _).trans (le_mul_of_one_le_left (by positivity) (P.count_ge _))

namespace Main

variable {P} (T : P.Main) (h : Estimates P.toConstants)
  (x : P.Cube) (hx : x ∈ P.box) (β : P.Word) {i k l : Stage J b} {t : ℝ}

include h hx in
theorem larger_contact (hkl : P.n k < P.n l) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    (P.r (level k l) : ℝ) * |Q p (contact P.δ (P.a l) t) (T.row x β k J)| ≤
      P.tol (level k l) * P.H k ^ 2 := by
  rw [level_comm k l]
  let j := level l k
  have hs : P.ratio j * P.a k ≤ P.δ * P.a l := by
    calc
      _ ≤ (P.δ * P.sep j) * P.a k :=
        mul_le_mul_of_nonneg_right (P.ratio_le j) (P.apos k).le
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (P.a_scale (P.gap hkl)) P.δpos.le
  have hd : Distant p (P.a k) (contact P.δ (P.a l) t) (4 * P.remCost j) :=
    Distant.contact h (P.apos k) (P.ratio_ge j) (P.apos l) hs ht
  have he := hd.Q_le (P.apos k) (contact_neutral p P.δpos P.δle (P.apos l) ht)
    (T.row_coarse x hx β k)
  rw [P.a_half] at he
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (P.r j))).trans ?_
  calc
    _ = (8 * (P.r j : ℝ) * P.remCost j) * P.H k ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (P.far_allowance j) (sq_nonneg _)

include hx in
theorem smaller_contact (hlk : P.n l < P.n k) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    (P.r (level k l) : ℝ) * |Q p (contact P.δ (P.a l) t) (T.row x β k J)| ≤
      P.tol (level k l) * P.H k ^ 2 := by
  let j := level k l
  have hnear : P.H l ≤ P.H k / P.sep j := by
    rw [le_div_iff₀ (P.sep_pos j), mul_comm]
    exact P.H_scale (P.gap hlk)
  have he := (contact_weight P.ppos P.δpos P.δle (P.apos l) ht).Q_le
    (T.row_coarse x hx β k) P.ppos P.hq
  rw [P.a_half] at he
  have hk := P.Hpos k
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (P.r j))).trans ?_
  calc
    _ ≤ (P.r j : ℝ) * (2 * (4 * (P.H k / P.sep j)) * (2 * P.H k)) := by gcongr
    _ = (16 * (P.r j : ℝ) / P.sep j) * P.H k ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (P.near_allowance j) (sq_nonneg _)

include h hx in
theorem other_contact (hkl : k ≠ l) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    (P.r (level k l) : ℝ) * |Q p (contact P.δ (P.a l) t) (T.row x β k J)| ≤
      P.tol (level k l) * P.H k ^ 2 := by
  rcases lt_or_gt_of_ne (P.n_injective.ne hkl) with hl|hl
  · exact T.larger_contact h x hx β hl ht
  · exact T.smaller_contact x hx β hl ht

include h hx in
theorem neighbor (hl : l ∈ (P.active i (level i k)).erase k) :
    |Q p (P.entry x β i l) (T.row x β k J)| ≤
      (P.count (level i k).val * P.ε^2 * P.H k ^ 2) * frac b (level k l) ^ 2 := by
  obtain ⟨hne,ha⟩ := mem_erase.mp hl
  have hc := P.count_pos (level i k).val
  rw [entry, Q_smul_left, abs_mul, abs_of_pos (P.count_pos _)]
  refine (mul_le_mul_of_nonneg_right (P.count_compare ha) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (T.other_contact h x hx β hne.symm (P.mem_box hx _)) hc.le).trans ?_
  calc
    _ ≤ P.count (level i k).val * ((P.ε^2 * frac b (level k l) ^ 2) * P.H k ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (P.tol_frac _) (sq_nonneg _)) hc.le
    _ = _ := by ring

include h hx in
theorem neighbors (i k : Stage J b) :
    |∑ l ∈ (P.active i (level i k)).erase k, Q p (P.entry x β i l) (T.row x β k J)| ≤
      P.count (level i k).val * P.ε^2 * P.H k ^ 2 := by
  have hc := P.count_pos (level i k).val
  refine (abs_sum_le_sum_abs ..).trans (sum_level_le P.B.hb k _ (by positivity) _ ?_)
  exact fun l hl => T.neighbor h x hx β hl

end Main
end Equilateral.Lower.Plan
