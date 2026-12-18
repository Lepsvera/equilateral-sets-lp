import Equilateral.LowerEdges

/-!
# The signed response on a face of the contact box

Inside a block a pair of distinct stages sees precisely its two ordered
edges. Only the orientation starting at the later stage varies. Its mixed
pairing is `±(3^p - 1)` times the edge weight at the two endpoints.
-/
noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan
open Stage

private theorem sum_two_edges {α : Type} [Fintype α] (f : α → α → ℝ)
    {a b : α} (hab : a ≠ b)
    (h : ∀ r s, f r s ≠ 0 → (r = a ∧ s = b) ∨ (r = b ∧ s = a)) :
    (∑ r, ∑ s, f r s) = f a b + f b a := by
  calc
    _ = ∑ r, ∑ s, ((if r = a then if s = b then f a b else 0 else 0) +
      (if r = b then if s = a then f b a else 0 else 0)) := by
        refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
        by_cases h₁ : r = a ∧ s = b
        · simp [h₁.1,h₁.2,hab]
        by_cases h₂ : r = b ∧ s = a
        · simp [h₂.1,h₂.2,hab.symm]
        have hz : f r s = 0 := by
          by_contra hn
          exact (h r s hn).elim h₁ h₂
        simp only [← ite_and, ite_eq_right h₁, ite_eq_right h₂, zero_add, hz]
    _ = _ := by simp [sum_add_distrib]

def response (p t : ℝ) : ℝ :=
  Q p (D 2) (D (2+t)) - Q p (D 2) (D (2 + -t))

@[simp] theorem response_zero (p : ℝ) : response p 0 = 0 := by simp [response]

theorem response_face {p s : ℝ} (hp : 1 ≤ p) (hs : |s| = 1) :
    2 ≤ s * response p s := by
  have hp' := zero_lt_one.trans_le hp
  have h₃ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hp
  rw [Real.rpow_one] at h₃
  have h : s = 1 ∨ s = -1 := by
    rcases le_total 0 s with h|h
    · exact .inl ((abs_of_nonneg h).symm.trans hs)
    · rw [abs_of_nonpos h] at hs
      exact .inr (by linarith)
  rcases h with rfl|rfl <;>
    norm_num [response, Q_D_D hp'] <;> linarith

variable {p : ℝ} {b M J : ℕ} [NeZero J] (P : Plan p b M J)
    {v : Fin J} {i k : Stage J b}

omit [NeZero J] in
private theorem high_ratio_one (hs : Same v i k) :
    P.Hhigh i v ^ P.L / P.Hhigh k v ^ P.L = 1 := by
  have he : P.Hhigh i v = P.Hhigh k v := by unfold Hhigh; rw [P.high_eq hs]
  rw [he, div_self (pow_pos (P.Hhigh_pos _ _) _).ne']

theorem edge_same_comm (x : P.Cube) (β : P.Word) (r s : Res b v) (o : Bool)
    (hs : Same v i k) :
    P.edge x β v r s o i k = P.edge x β v r s o k i := by
  rw [edge, edge, P.high_ratio_one hs, P.high_ratio_one hs.symm,
    fast_one, fast_one, Q_comm, mul_comm (chi i _)]

theorem edge_ends (x : P.Cube) (β : P.Word) (hs : Same v i k) (hne : i ≠ k) :
    (∑ o, P.edge x β v (res v i) (res v k) o i k) =
      P.edgeWeight v (res v i) (res v k) * response p (P.control x β v i k) := by
  have hr : res v i ≠ res v k := fun h ↦ hne (hs.eq_of_res_eq h)
  rw [Fintype.sum_bool]
  simp only [edge, edgeLabel_true, chi_zero, mul_one, edgeLabel_false hr,
    P.high_ratio_one hs, fast_one, edgeRadius, ite_true, ite_eq_right hr.symm,
    hs.setRes_res, Bool.false_eq_true, ite_false, response]
  ring

private theorem edge_support (x : P.Cube) (β : P.Word) (v : Fin J) (r s : Res b v)
    (hr : res v i ≠ res v k) (hn : (∑ o, P.edge x β v r s o i k) ≠ 0) :
    (r = res v i ∧ s = res v k) ∨ (r = res v k ∧ s = res v i) := by
  have hi : res v i = r ∨ res v i = s := by
    by_contra! h
    apply hn
    simp [edge, edgeRadius, h.1, h.2]
  have hk : res v k = r ∨ res v k = s := by
    by_contra! h
    apply hn
    simp [edge, edgeRadius, h.1, h.2]
  rcases hi with rfl|rfl <;> rcases hk with hk|hk
  · exact False.elim (hr hk.symm)
  · exact .inl ⟨rfl,hk.symm⟩
  · exact .inr ⟨hk.symm,rfl⟩
  · exact False.elim (hr hk.symm)

theorem band_response (x : P.Cube) (β : P.Word) (hi : P.n k < P.n i)
    (hv : level i k ≤ v) :
    P.band x β v i k = P.allowance v * frac b (level i k)^2 *
      response p (x (i,k,P.clip (v.val+1) β,some v)) := by
  have hn : i ≠ k := fun e ↦ hi.ne (congrArg P.n e.symm)
  have hs := (same_iff v hn).mpr hv
  have hr : res v i ≠ res v k := fun h ↦ hn (hs.eq_of_res_eq h)
  unfold band
  rw [sum_two_edges _ hr (fun r s ↦ P.edge_support x β v r s hr)]
  rw [P.edge_ends x β hs hn]
  have he := P.edge_ends x β hs.symm hn.symm
  simp_rw [P.edge_same_comm x β _ _ _ hs.symm] at he
  rw [he]
  simp only [control, ite_eq_left hi, ite_eq_right hi.not_gt, response_zero,
    mul_zero, add_zero, edgeWeight, ite_eq_right hr, pairLevel_res hs hn]

theorem band_face (x : P.Cube) (β : P.Word) (hi : P.n k < P.n i)
    (hv : level i k ≤ v) {s : ℝ} (hs : |s| = 1)
    (hx : x (i,k,P.clip (v.val+1) β,some v) = s) :
    2 * (P.allowance v * frac b (level i k)^2) ≤ s * P.band x β v i k := by
  rw [P.band_response x β hi hv, hx, mul_left_comm s, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (response_face P.hp hs)
    (mul_nonneg (P.allowance_pos _).le (sq_nonneg _))

end Equilateral.Lower.Plan
