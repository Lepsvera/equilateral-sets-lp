import Equilateral.LowerEdges

/-!
# Total weight and off-block estimates for one band

Only edges incident with the stage's residue contribute to its diagonal.
For two different blocks we use scale separation, even when the residues
happen to agree.
-/
noncomputable section
open scoped Classical
open Finset
open Set (Icc)
namespace Equilateral.Lower.Plan
open Stage

variable {p : ℝ} {b M J : ℕ} [NeZero J] (P : Plan p b M J)

include P in
omit [NeZero J] in
private theorem radius_pow {r : ℝ} (h : r = 0 ∨ r ∈ Icc (1:ℝ) 4) :
    0 ≤ 2 * |r|^p ∧ 2 * |r|^p ≤ 32 := by
  have h' : |r| ≤ 4 := by
    rcases h with rfl|h
    · norm_num
    · rw [abs_of_pos (zero_lt_one.trans_le h.1)]; exact h.2
  refine ⟨by positivity, ?_⟩
  have hp := Real.rpow_le_rpow (abs_nonneg _) h' P.ppos.le
  have hq := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) P.hq.le
  rw [Real.rpow_two] at hq
  linarith

theorem edge_self (x : P.Cube) (β : P.Word) (v : Fin J) (r s : Res b v)
    (o : Bool) (i : Stage J b) :
    P.edge x β v r s o i i = P.edgeWeight v r s *
      (2 * |P.edgeRadius x β v r s o i| ^ p) := by
  have hi := P.Hhigh_pos i v
  rw [edge, chi_mul_self, mul_one, div_self (by positivity), fast_self P.ppos]

theorem band_nonneg (x : P.Cube) (β : P.Word) (v : Fin J) (i : Stage J b) :
    0 ≤ P.band x β v i i := by
  refine sum_nonneg fun r _ ↦ sum_nonneg fun s _ ↦ sum_nonneg fun o _ ↦ ?_
  rw [P.edge_self]
  exact mul_nonneg (P.edgeWeight_nonneg _ _ _) (by positivity)

private theorem edge_le {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (v : Fin J)
    (r s : Res b v) (o : Bool) (i : Stage J b) :
    P.edge x β v r s o i i ≤
      (if r = res v i then 32 * P.edgeWeight v r s else 0) +
      (if s = res v i then 32 * P.edgeWeight v s r else 0) := by
  have hw := P.edgeWeight_nonneg v r s
  have ht := (P.radius_pow (P.edgeRadius_mem hx β v r s o i)).2
  rw [P.edge_self, P.edgeWeight_comm v s r]
  have hh := mul_le_mul_of_nonneg_left ht hw
  by_cases hr : r = res v i
  · rw [ite_eq_left hr]; split <;> linarith
  · rw [ite_eq_right hr]
    split
    · linarith
    · rename_i hs
      simp [edgeRadius, Ne.symm hr, Ne.symm hs, Real.zero_rpow P.ppos.ne']

theorem band_le {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (v : Fin J)
    (i : Stage J b) : P.band x β v i i ≤ 128 * P.allowance v := by
  have ht := P.sum_edgeWeight v (res v i)
  calc
    _ ≤ ∑ r, ∑ s, ∑ _o : Bool,
        ((if r = res v i then 32 * P.edgeWeight v r s else 0) +
        (if s = res v i then 32 * P.edgeWeight v s r else 0)) :=
      sum_le_sum fun r _ ↦ sum_le_sum fun s _ ↦ sum_le_sum fun o _ ↦ P.edge_le hx β v r s o i
    _ = 128 * ∑ s, P.edgeWeight v (res v i) s := by
      simp only [Fintype.sum_bool, sum_add_distrib]
      simp only [← ite_sum_zero, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
      ring
    _ ≤ _ := by gcongr

omit [NeZero J] in
private theorem abs_chi (i : Stage J b) (ℓ : Label (Stage J b)) : |chi i ℓ| = 1 := by
  rcases chi_sign i ℓ with h|h <;> simp [h]

variable (h : Estimates P.toConstants) {i k : Stage J b}

include h in
theorem edge_off {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (hi : P.n k < P.n i)
    {v : Fin J} (hv : v < level i k) (r s : Res b v) (o : Bool) :
    |P.edge x β v r s o i k| * (P.H i / P.H k) ≤ P.allowance v * P.tol (level i k) := by
  have hw := P.edgeWeight_nonneg v r s
  have ha := P.allowance_pos v
  have ht := P.tol_pos (level i k)
  rw [edge, abs_mul, abs_mul, abs_of_nonneg hw, abs_mul, abs_chi, abs_chi, one_mul,
    mul_one, mul_assoc]
  rcases P.edgeRadius_mem hx β v r s o i with hz|hs
  · rw [hz, fast_zero_right, abs_zero, zero_mul, mul_zero]; positivity
  rcases P.edgeRadius_mem hx β v r s o k with hz|hr
  · rw [hz, fast_zero_left, abs_zero, zero_mul, mul_zero]; positivity
  obtain ⟨hg,hg'⟩ := P.sparse_speed hi hv
  have he := (h.fastBound _ hg _ hr _ hr _ hs _ hs).1
  have hq := div_pos (P.Hpos i) (P.Hpos k)
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right he hq.le).trans hg') hw).trans
    (mul_le_mul_of_nonneg_right (P.edgeWeight_le v r s) ht.le)

private theorem abs_sum_scaled {α : Type} [Fintype α] (f : α → ℝ)
    {a t : ℝ} (ha : 0 ≤ a) (h : ∀ x, |f x| * a ≤ t) :
    |∑ x, f x| * a ≤ Fintype.card α * t := by
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) ha).trans ?_
  rw [sum_mul]
  simpa using sum_le_sum (s := univ) (fun x _ ↦ h x)

include h in
theorem band_off {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (hi : P.n k < P.n i)
    {v : Fin J} (hv : v < level i k) :
    |P.band x β v i k| * (P.H i / P.H k) ≤
      2 * P.ε * frac b v * P.tol (level i k) := by
  have ha := (div_pos (P.Hpos i) (P.Hpos k)).le
  refine (abs_sum_scaled _ ha (fun r ↦ abs_sum_scaled _ ha (fun s ↦
    abs_sum_scaled _ ha (fun o ↦ P.edge_off h hx β hi hv r s o)))).trans ?_
  have hpos : (0:ℝ) < width b v := by exact_mod_cast width_pos b v
  have hcard : Fintype.card (Res b v) = width b v := card_res v b
  rw [hcard, Fintype.card_bool, Nat.cast_ofNat]
  calc
    _ = 2 * P.ε * frac b v ^ 2 * P.tol (level i k) := by
      unfold allowance frac
      field_simp
    _ ≤ _ := by
      have he := P.εpos
      have ht := P.tol_pos (level i k)
      gcongr
      exact pow_le_of_le_one (frac_pos b v).le (frac_le b v) (by decide)

end Equilateral.Lower.Plan
