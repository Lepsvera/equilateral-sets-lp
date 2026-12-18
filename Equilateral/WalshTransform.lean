import Equilateral.WalshBasic

/-!
# Reading scalar tables from an expansion

One can compute a row either by summing a character over each part of
the table or by presenting its inverse transform. The formulas here include
translation, restriction to a frequency subspace and the nonconstant rows
of an unanchored table.
-/

noncomputable section
open scoped Classical

namespace Equilateral

variable {F V I : Type} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- A nonconstant row is unchanged by anchoring the masses. -/
theorem row_unanchored (P : Label F → ℝ) {f : F} (hf : f ≠ 0) :
    row P f = (Fintype.card F : ℝ)⁻¹ • ∑ u : Label F, chi f u • dirac (P u) := by
  simp [row, D, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    sum_chi_label_of_ne_zero hf]

theorem row_zero (P : Label F → ℝ) :
    row P 0 = (Fintype.card F : ℝ)⁻¹ • ∑ u : Label F, D (P u) := by
  simp [row]

/-- Read the coefficients of an arbitrary finite Walsh expansion, allowing
the list of frequencies to have repetitions. -/
theorem row_of_expansion [Fintype I] (P : Label F → ℝ) (a : I → F) (v : I → Atom)
    (h : ∀ u, D (P u) = ∑ i, chi (a i) u • v i) (f : F) :
    row P f = ∑ i, if f = a i then v i else 0 := by
  have hn : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold row
  simp_rw [h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, chi_orthogonal_label]
  by_cases he : f = a i <;> simp [he, hn]

theorem row_unique (P : Label F → ℝ) (v : F → Atom)
    (h : ∀ u, D (P u) = ∑ f, chi f u • v f) (f : F) : row P f = v f := by
  simpa using row_of_expansion P id v h f

/-- A shift in the physical labels contributes only a scalar sign. -/
theorem row_translate (P : Label F → ℝ) (a : Label F) (f : F) :
    row (fun u => P (u + a)) f = chi f a • row P f := by
  refine row_unique _ (fun g => chi g a • row P g) (fun u => ?_) f
  simpa only [chi_add, smul_smul] using (walsh_inversion P (u + a)).symm

/-- A table pulled back to a larger label space is supported on the image
of the original frequencies. -/
theorem row_pullback (P : Label F → ℝ) (J : F →ₗ[ZMod 2] V) (w : V) :
    row (fun u : Label V => P (u.comp J)) w =
      ∑ f, if w = J f then row P f else 0 := by
  refine row_of_expansion _ J (row P) (fun u => ?_) w
  simpa only [chi_comp] using (walsh_inversion P (u.comp J)).symm

theorem row_pullback_at (P : Label F → ℝ) {J : F →ₗ[ZMod 2] V}
    (hJ : Function.Injective J) (f : F) :
    row (fun u : Label V => P (u.comp J)) (J f) = row P f := by
  simp [row_pullback P J, hJ.eq_iff]

theorem row_pullback_off (P : Label F → ℝ) {J : F →ₗ[ZMod 2] V} {w : V}
    (hw : w ∉ Set.range J) :
    row (fun u : Label V => P (u.comp J)) w = 0 := by
  have h : ∀ f, w ≠ J f := fun f he => hw ⟨f, he.symm⟩
  simp [row_pullback P J, h]

end Equilateral
