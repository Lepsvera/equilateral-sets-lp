import Equilateral.Basic
import Equilateral.WalshBasic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# From scalar tables to physical coordinates

The collision expression is linear in the matrix of pairings. We keep the zero
frequency in both terms of the distance formula until the last step. Thus
projecting each table separately and adding the answers commutes with every
cancellation, including the common histogram term.
-/

noncomputable section
open scoped Classical

namespace Equilateral

variable {F V W G C : Type} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F]

/-- Sum of the pairings that survive averaging in the ambient coordinates. -/
def collision (A : F → F → ℝ) (j k : F → V) (u v : Label F) : ℝ :=
  ∑ f, ∑ g, if j f = k g then chi f u * chi g v * A f g else 0

theorem collision_same (A : F → F → ℝ) (j : F → V) (hj : Function.Injective j)
    (u v : Label F) : collision A j j u v = ∑ f, chi f (u - v) * A f f := by
  simp [collision, hj.eq_iff, chi_sub]

theorem collision_self (A : F → F → ℝ) (j : F → V) (hj : Function.Injective j)
    (u : Label F) : collision A j j u u = ∑ f, A f f := by
  simp [collision_same A j hj]

theorem collision_sum [Fintype C] (A : C → F → F → ℝ) (j k : F → V) (u v : Label F) :
    ∑ c, collision (A c) j k u v = collision (fun f g => ∑ c, A c f g) j k u v := by
  unfold collision
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases he : j f = k g <;> simp [he, Finset.mul_sum]

/-- A projection is harmless if it creates no collisions of nonzero entries. -/
theorem collision_project (A : F → F → ℝ) (j k : F → V) (π : V → W)
    (hs : ∀ f g, A f g ≠ 0 → π (j f) = π (k g) → j f = k g)
    (u v : Label F) :
    collision A (π ∘ j) (π ∘ k) u v = collision A j k u v := by
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  by_cases ha : A f g = 0
  · simp [ha]
  · simp [show π (j f) = π (k g) ↔ j f = k g from ⟨hs f g ha, congrArg π⟩]

variable [AddCommGroup V] [Module (ZMod 2) V]

/-- The only nonvanishing mixed term is then the common histogram. -/
theorem collision_orthogonal (A : F → F → ℝ) (j k : F →ₗ[ZMod 2] V)
    (hj : Function.Injective j) (hk : Function.Injective k)
    (h : ∀ f g, f ≠ 0 → g ≠ 0 → j f = k g → A f g = 0)
    (u v : Label F) : collision A j k u v = A 0 0 := by
  unfold collision
  rw [Finset.sum_eq_single 0]
  · have hzero (g : F) : 0 = k g ↔ g = 0 := eq_comm.trans (k.map_eq_zero_iff hk)
    simp [hzero]
  · intro f _ hf
    refine Finset.sum_eq_zero fun g _ => ?_
    by_cases he : j f = k g
    · have hg : g ≠ 0 := by
        rintro rfl
        rw [map_zero] at he
        exact hf ((j.map_eq_zero_iff hj).mp he)
      simp [h f g hf hg he]
    · simp [he]
  · simp

variable [Fintype V]

/-- Pairing matrix of one scalar table, including the zero row. -/
def gram (p : ℝ) (P : Label F → ℝ) (f g : F) : ℝ := Q p (row P f) (row P g)

/-- The average of a product of two pulled-back characters is a collision test. -/
theorem walsh_mixed (p : ℝ) (P : Label F → ℝ) (j k : F →ₗ[ZMod 2] V)
    (u v : Label F) :
    (Fintype.card V : ℝ)⁻¹ *
      ∑ z : Label V, Q p (D (P (z.comp j + u))) (D (P (z.comp k + v))) =
      collision (gram p P) j k u v := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hexp (z : Label V) :
      Q p (D (P (z.comp j + u))) (D (P (z.comp k + v))) =
      ∑ f, ∑ g, chi (j f) z * chi (k g) z * (chi f u * chi g v * gram p P f g) := by
    rw [← walsh_inversion P (z.comp j + u), ← walsh_inversion P (z.comp k + v),
      Q_sum_left]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Q_smul_left, map_smul, smul_eq_mul, chi_add, chi_add, chi_comp, chi_comp]
    unfold gram
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_mul, chi_orthogonal_label]
  by_cases h : j f = k g <;> simp [h, hn]

/-- Physical block for one table. Its index set has size `|V|`. -/
def tablePoint (p : ℝ) (P : Label F → ℝ) (J : G → F →ₗ[ZMod 2] V)
    (a : G × Label F) (z : Label V) : ℝ :=
  ((Fintype.card V : ℝ)⁻¹) ^ (1 / p) * P (z.comp (J a.1) + a.2)

/-- The Walsh distance formula. The two zero-frequency terms cancel. -/
theorem walsh_distance {p : ℝ} (hp : 0 < p) (P : Label F → ℝ)
    (J : G → F →ₗ[ZMod 2] V) (hJ : ∀ a, Function.Injective (J a))
    (a b : G) (u v : Label F) :
    powerDist p (tablePoint p P J (a, u)) (tablePoint p P J (b, v)) =
      (∑ f, gram p P f f) - collision (gram p P) (J a) (J b) u v := by
  have hn : 0 ≤ (Fintype.card V : ℝ)⁻¹ := by positivity
  let x := fun z : Label V => P (z.comp (J a) + u)
  let y := fun z : Label V => P (z.comp (J b) + v)
  let M := fun (r s : Label V → ℝ) =>
    (Fintype.card V : ℝ)⁻¹ * ∑ z, Q p (D (r z)) (D (s z))
  have hxx : M x x = ∑ f, gram p P f f :=
    (walsh_mixed p P (J a) (J a) u u).trans (collision_self _ _ (hJ a) u)
  have hyy : M y y = ∑ f, gram p P f f :=
    (walsh_mixed p P (J b) (J b) v v).trans (collision_self _ _ (hJ b) v)
  have hxy : M x y = collision (gram p P) (J a) (J b) u v :=
    walsh_mixed p P (J a) (J b) u v
  have hpol : M x x + M y y - 2 * M x y =
      2 * ((Fintype.card V : ℝ)⁻¹ * powerDist p x y) := by
    unfold M powerDist
    rw [← mul_add, mul_left_comm 2, ← mul_sub, mul_left_comm 2]
    congr 1
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => Q_polarization hp (x z) (y z)
  change powerDist p (fun z => ((Fintype.card V : ℝ)⁻¹) ^ (1 / p) * x z)
      (fun z => ((Fintype.card V : ℝ)⁻¹) ^ (1 / p) * y z) = _
  rw [powerDist_scale, abs_of_nonneg (Real.rpow_nonneg hn _), one_div,
    Real.rpow_inv_rpow hn hp.ne']
  rw [hxx, hyy, hxy] at hpol
  linarith

end Equilateral
