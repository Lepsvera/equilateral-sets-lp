import Equilateral.UpperConstraints
import Equilateral.UpperMesh
import Equilateral.Metric

/-!
# Applying the small-error rank estimate

Translate a vertex to the origin. Every point now has total coordinate
mass at most one. The additive allowance of 1/n per coordinate can
therefore be charged uniformly, even at the smallest dyadic scale.
-/
noncomputable section
open Finset
namespace Equilateral.Upper

variable {p : ℝ} {n m : ℕ}

private theorem centered (hp : 0 < p) (hm : 0 < m) (h : HasConfig p n m) :
    ∃ x : Fin m → Fin n → ℝ, IsPowerEquilateral p 1 x ∧ ∀ i, ∑ j, |x i j|^p ≤ 1 := by
  obtain ⟨x,hx⟩ := h.unitPower hp.ne'
  let a : Fin m := ⟨0,hm⟩
  refine ⟨fun i j ↦ x i j - x a j, fun i k hik ↦ ?_, fun i ↦ ?_⟩
  · simpa only [powerDist,sub_sub_sub_cancel_right] using hx i k hik
  · change powerDist p (x i) (x a) ≤ 1
    by_cases hi : i = a
    · rw [hi,powerDist_self hp.ne']; exact zero_le_one
    · exact (hx i a hi).le

private theorem coordinate_le (hp : 0 < p) {x : Fin n → ℝ}
    (h : ∑ j, |x j|^p ≤ 1) (i : Fin n) : |x i| ≤ 1 := by
  have hi := (single_le_sum (s := univ) (f := fun j ↦ |x j|^p)
    (fun _ _ ↦ by positivity) (mem_univ i)).trans h
  exact le_of_not_gt fun hg ↦ hi.not_gt (Real.one_lt_rpow hg hp)

private theorem sum_errors (hn : 0 < n) {x e : Fin n → ℝ}
    (hx : ∑ j, |x j|^p ≤ 1)
    (he : ∀ j, e j ≤ accuracy p * (2^p * |x j|^p + (n:ℝ)⁻¹)) :
    ∑ j, e j ≤ 1 / 2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine (sum_le_sum fun j _ ↦ he j).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn'.ne']
  calc
    _ ≤ accuracy p * (2^p * 1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hx (by positivity)) _) (accuracy_pos _).le
    _ = _ := by unfold accuracy; field_simp

/-- The approximation space depends on the exponent and the moment order,
but the constant is uniform in both cardinality and dimension. -/
theorem log_of_nonneg (hp : 1 ≤ p) {d : ℕ} (h : ∀ μ, Vanishes d μ → 0 ≤ Q p μ μ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n m : ℕ, 0 < n → HasConfig p n m →
      m ≤ C * n * (Nat.log 2 n + 1) := by
  obtain ⟨C,hC,hmsh⟩ := mesh hp d
  refine ⟨2*(1+2*C), by positivity, fun n m hn hc ↦ ?_⟩
  by_cases hm : m = 0
  · rw [hm]; exact Nat.zero_le _
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨x,hx,hx'⟩ := centered hp' (Nat.pos_of_ne_zero hm) hc
  obtain ⟨H,_,y,hH,hw⟩ := hmsh n hn
  choose w hv he using fun i j ↦ hw (x i j) (coordinate_le hp' (hx' i) j)
  have hr := approx_rank hp' h hx y w hv (fun i ↦ sum_errors hn (hx' i) (he i))
  rw [Fintype.card_fin,Fintype.card_fin] at hr
  have hz : 1 ≤ n * depth n := Nat.mul_pos hn (Nat.succ_pos _)
  have hd : depth n + 1 ≤ 2 * depth n := by unfold depth; omega
  calc
    m ≤ 2 * (1 + n * Fintype.card H) := hr
    _ ≤ 2 * (n * depth n + n * (2 * depth n * C)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hz
        (Nat.mul_le_mul_left n (hH.trans (Nat.mul_le_mul_right _ hd))))
    _ = _ := by unfold depth; ring

end Equilateral.Upper
