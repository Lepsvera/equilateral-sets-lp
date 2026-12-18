import Equilateral.LowerEstimates

/-!
# Where the nonzero entries lie

A physical entry carries the scale of its head or one of the older heads
already contacted. Contractions reduce that scale by at most the running
product of the reset factors. At a new contact all earlier entries are
therefore far from the new head.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan

open Stage
variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

def lower (n : ℕ) := P.δ * ∏ l ∈ univ.filter (fun l : Fin J => l.val < n), P.B.R l

def ratio (j : Fin J) := P.lower (j.val+1) * P.sep j

@[simp] theorem lower_zero : P.lower 0 = P.δ := by simp [lower]

theorem lower_pos (n : ℕ) : 0 < P.lower n :=
  mul_pos P.δpos (prod_pos fun j _ => P.B.reset_pos j)

theorem lower_le (n : ℕ) : P.lower n ≤ P.δ :=
  mul_le_of_le_one_right P.δpos.le
    (prod_le_one₀ (fun j _ => (P.B.reset_pos j).le) fun j _ => P.B.reset_le j)

theorem lower_succ (j : Fin J) : P.lower (j.val+1) = P.B.R j * P.lower j.val := by
  have h : univ.filter (fun l : Fin J => l.val < j.val+1) =
      insert j (univ.filter (fun l : Fin J => l.val < j.val)) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [lower, h, prod_insert (by simp), lower, mul_left_comm]

theorem lower_anti (j : Fin J) : P.lower (j.val+1) ≤ P.lower j.val := by
  rw [P.lower_succ]
  exact mul_le_of_le_one_left (P.lower_pos _).le (P.B.reset_le _)

theorem lower_eq (j : Fin J) :
    P.lower (j.val+1) = P.δ * ∏ l ∈ univ.filter (· ≤ j), P.B.R l := by
  have h : univ.filter (fun l : Fin J => l.val < j.val+1) = univ.filter (· ≤ j) := by
    ext l
    simp
  rw [lower,h]

theorem ratio_ge (j : Fin J) : 2 ≤ P.ratio j := by
  rw [ratio, P.lower_eq]
  exact P.B.separated j

theorem ratio_le (j : Fin J) : P.ratio j ≤ P.δ * P.sep j :=
  mul_le_mul_of_nonneg_right (P.lower_le _) (P.sep_pos _).le

theorem ratio_small (j : Fin J) :
    128 * P.C * (P.q j : ℝ) * P.r j * P.ratio j ^ (p-2) ≤ P.tol j := by
  rw [ratio, P.lower_eq, q, r, tol, r]
  push_cast
  exact P.B.far_small j

theorem reset_small (j : Fin J) :
    128 * (P.q j : ℝ) * (P.r j : ℝ)^2 * P.B.R j ^ (p/2) ≤ P.tol j := by
  rw [q, r, tol, r]
  push_cast
  exact P.B.reset_small j

theorem gap_small (j : Fin J) :
    128 * P.C * (P.q j : ℝ) * (P.r j : ℝ)^4 / P.sep j ≤ P.tol j := by
  rw [q, r, sep, tol, r]
  push_cast
  exact P.B.gap_small j

theorem q_ge (j : Fin J) : 1 ≤ (P.q j : ℝ) := by exact_mod_cast P.qpos j
theorem r_ge (j : Fin J) : 1 ≤ (P.r j : ℝ) := by exact_mod_cast P.rpos j

variable [NeZero J] {i k l : Stage J b} {j : Fin J}

theorem a_mono (h : P.n k < P.n i) : P.a k ≤ P.a i :=
  (le_mul_of_one_le_left (P.apos k).le
    (show (1:ℝ) ≤ P.sep (level i k) by linarith [P.sep_lower (level i k)])).trans
    (P.a_scale (P.gap h))

/-- All nonzero values retain a lower bound from a scale that is already present. -/
def Radius (i : Stage J b) (n : ℕ) (y : ℝ) : Prop :=
  |y| ≤ P.a i ∧ (y = 0 ∨ ∃ l : Stage J b,
    (l = i ∨ (level i l).val < n) ∧ P.lower n * P.a l ≤ |y|)

theorem radius_zero (i : Stage J b) (n : ℕ) : P.Radius i n 0 :=
  ⟨by rw [abs_zero]; exact (P.apos _).le, .inl rfl⟩

theorem radius_head (i : Stage J b) : P.Radius i 0 (P.a i) := by
  unfold Radius
  rw [abs_of_pos (P.apos i), P.lower_zero]
  exact ⟨le_rfl, .inr ⟨i, .inl rfl, mul_le_of_le_one_left (P.apos _).le P.δle⟩⟩

theorem radius_neg {n : ℕ} {y : ℝ} (h : P.Radius i n y) : P.Radius i n (-y) := by
  simpa only [Radius, abs_neg, neg_eq_zero] using h

theorem radius_succ {y : ℝ} (h : P.Radius i j.val y) : P.Radius i (j.val+1) y := by
  refine ⟨h.1, h.2.imp_right ?_⟩
  rintro ⟨l,hl,hy⟩
  exact ⟨l,hl.imp_right (by omega), (mul_le_mul_of_nonneg_right (P.lower_anti j)
    (P.apos l).le).trans hy⟩

theorem radius_reset {y : ℝ} (h : P.Radius i j.val y) :
    P.Radius i (j.val+1) (P.B.R j * y) := by
  unfold Radius
  rw [abs_mul, abs_of_pos (P.B.reset_pos j), P.lower_succ]
  refine ⟨(mul_le_of_le_one_left (abs_nonneg _) (P.B.reset_le j)).trans h.1, ?_⟩
  rcases h.2 with rfl|⟨l,hl,hy⟩
  · exact .inl (mul_zero _)
  · exact .inr ⟨l, hl.imp_right (by omega), by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy (P.B.reset_pos _).le⟩

theorem radius_contact (h : P.n k < P.n i) (hj : level i k = j) {x : ℝ}
    (hx : x ∈ Set.Icc (-1:ℝ) 1) : P.Radius i (j.val+1) (P.a k * slide P.δ x) := by
  have hs := slide_mem P.δle hx
  unfold Radius
  rw [abs_of_pos (mul_pos (P.apos k) (P.δpos.trans_le hs.1))]
  refine ⟨(mul_le_of_le_one_right (P.apos k).le hs.2).trans (P.a_mono h),
    .inr ⟨k, .inr (by rw [hj]; omega), ?_⟩⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((P.lower_le _).trans hs.1) (P.apos k).le

theorem radius_far (h : P.n k < P.n i) (hj : level i k = j) {y : ℝ}
    (hy : P.Radius i j.val y) : y = 0 ∨ P.lower j.val * P.sep j * P.a k ≤ |y| := by
  rcases hy.2 with hz|⟨l,hl,hyl⟩
  · exact .inl hz
  · right
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (P.a_scale ?_) (P.lower_pos _).le) hyl
    rcases hl with rfl|hl
    · rw [← hj]; exact P.gap h
    · rw [← hj]; exact P.gap_stable h (by rw [hj]; exact hl)

end Equilateral.Lower.Plan
