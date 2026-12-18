import Equilateral.UpperForms
import Equilateral.UpperRank

/-!
# Rank bounds from constraints on coefficients

For the linear bound we impose vanishing moments on the original
coordinate measures. For the logarithmic bound we approximate each
point mass by a combination of fixed nodes, and impose vanishing of
the approximation instead. The residual then has a small diagonal.
-/
noncomputable section
open Finset
namespace Equilateral.Upper
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] {p : ℝ} {d : ℕ}

omit [Fintype J] in
private theorem raw_moments (x : I → J → ℝ) (v : I → ℝ)
    (h : constraints (fun i (a : J × Fin d) ↦ (x i a.1)^(a.2.val+1)) v = 0) (j : J) :
    Vanishes d (combine (fun i ↦ dirac (x i j)) v) := by
  obtain ⟨h₀,h₁⟩ := constraints_zero h
  intro r hr
  simp only [combine_apply, map_sum, map_smul, smul_eq_mul, moment_dirac]
  cases r with
  | zero => simpa using h₀
  | succ r => exact h₁ (j,⟨r,hr⟩)

theorem linear_of_nonpos (hp : 0 < p) (h : ∀ μ, Vanishes d μ → Q p μ μ ≤ 0)
    {x : I → J → ℝ} (hx : IsPowerEquilateral p 1 x) :
    Fintype.card I ≤ d * Fintype.card J + 1 := by
  let L := constraints (fun i (a : J × Fin d) ↦ (x i a.1)^(a.2.val+1))
  have hker : ∀ v, L v = 0 → v = 0 := by
    intro v hv
    apply norm_zero
    rw [← simplex_form hp hx (constraints_zero hv).1, totalForm_apply]
    exact sum_nonpos fun j _ ↦ h _ (raw_moments x v hv j)
  have hinj : Function.Injective L := by
    intro u v he
    exact sub_eq_zero.mp (hker _ (by rw [map_sub, he, sub_self]))
  have hl := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, dim_constraints, Fintype.card_prod,
    Fintype.card_fin, Nat.mul_comm, Nat.add_comm] at hl
  exact hl

def residue (x : I → J → ℝ) (y : H → ℝ) (w : I → J → H → ℝ) (i : I) (j : J) : Atom :=
  dirac (x i j) - ∑ l, w i j l • dirac (y l)

omit [Fintype J] in
private theorem cancel (x : I → J → ℝ) (y : H → ℝ) (w : I → J → H → ℝ) (v : I → ℝ)
    (h : constraints (fun i (a : J × H) ↦ w i a.1 a.2) v = 0) (j : J) :
    combine (fun i ↦ residue x y w i j) v = combine (fun i ↦ dirac (x i j)) v := by
  have hw (l : H) : ∑ i, v i * w i j l = 0 := (constraints_zero h).2 (j,l)
  simp only [combine_apply, residue, smul_sub, sum_sub_distrib, smul_sum, smul_smul]
  rw [sum_comm (s := univ) (t := univ)]
  simp only [← sum_smul, hw, zero_smul, sum_const_zero, sub_zero]

theorem approx_rank (hp : 0 < p) (h : ∀ μ, Vanishes d μ → 0 ≤ Q p μ μ)
    {x : I → J → ℝ} (hx : IsPowerEquilateral p 1 x)
    (y : H → ℝ) (w : I → J → H → ℝ) (hv : ∀ i j, Vanishes d (residue x y w i j))
    (he : ∀ i, (∑ j, Q p (residue x y w i j) (residue x y w i j)) ≤ 1/2) :
    Fintype.card I ≤ 2 * (1 + Fintype.card J * Fintype.card H) := by
  classical
  let L := constraints (fun i (a : J × H) ↦ w i a.1 a.2)
  let B := totalForm p (residue x y w)
  have hp₁ (v : I → ℝ) : 0 ≤ B v v := by
    unfold B
    rw [totalForm_apply]
    exact sum_nonneg fun j _ ↦ h _ (combine_vanish (fun i ↦ hv i j) v)
  have hp₂ (i : I) : B (Pi.single i 1) (Pi.single i 1) ≤ 1/2 := by
    unfold B
    rw [totalForm_single]
    exact he i
  have hp₃ (v : I → ℝ) (hl : L v = 0) : B v v = ∑ i, v i ^ 2 := by
    unfold B
    rw [← simplex_form hp hx (constraints_zero hl).1, totalForm_apply, totalForm_apply]
    simp only [cancel x y w v hl]
  have hr := half_rank L B hp₁ hp₂ hp₃
  rw [dim_constraints, Fintype.card_prod] at hr
  exact hr

end Equilateral.Upper
