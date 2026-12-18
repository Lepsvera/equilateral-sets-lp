import Equilateral.NegativeType
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Bounds for lists of anchored atoms

A list is measured by the sum of the absolute coefficients times the
half-powers of the radii. We express this estimate by testing linear
functionals instead of choosing a representation of a signed measure. This
makes cancellation of equal atoms automatic.
-/

noncomputable section
open Finset
namespace Equilateral.Lower

/-- A measure is controlled on radii up to `a` with total half-power weight `w`. -/
def Weight (p a : ℝ) (μ : Atom) (w : ℝ) : Prop :=
  ∀ (L : Atom →ₗ[ℝ] ℝ) (c : ℝ), 0 ≤ c →
    (∀ x : ℝ, |x| ≤ a → |L (D x)| ≤ c * |x| ^ (p / 2)) → |L μ| ≤ c * w

variable {p a a' x w w' : ℝ} {μ ν : Atom}

namespace Weight

theorem nonneg (h : Weight p a μ w) : 0 ≤ w := by
  simpa using h 0 1 zero_le_one (fun x _ => by simp; positivity)

theorem mass_zero (h : Weight p a μ w) : mass μ = 0 := by
  have ht := h mass 0 le_rfl (fun _ _ => by simp)
  simpa using ht

theorem mono (h : Weight p a μ w) (hw : w ≤ w') : Weight p a μ w' :=
  fun L c hc hL => (h L c hc hL).trans (mul_le_mul_of_nonneg_left hw hc)

theorem enlarge (h : Weight p a μ w) (ha : a ≤ a') : Weight p a' μ w :=
  fun L c hc hL => h L c hc (fun _ hx => hL _ (hx.trans ha))

theorem zero (p a : ℝ) : Weight p a 0 0 := fun _ _ _ _ => by simp

theorem atom (p : ℝ) (hx : |x| ≤ a) : Weight p a (D x) (|x| ^ (p / 2)) :=
  fun _ _ _ hL => hL x hx

theorem atom_le (hp : 0 ≤ p) (hx : |x| ≤ a) : Weight p a (D x) (a ^ (p / 2)) :=
  (atom p hx).mono (Real.rpow_le_rpow (abs_nonneg x) hx (by positivity))

theorem smul (h : Weight p a μ w) (t : ℝ) : Weight p a (t • μ) (|t| * w) := by
  intro L c hc hL
  rw [map_smul, smul_eq_mul, abs_mul, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h L c hc hL) (abs_nonneg _)

theorem sign (h : Weight p a μ w) {t : ℝ} (ht : |t| = 1) : Weight p a (t • μ) w := by
  simpa only [ht, one_mul] using h.smul t

theorem add (h : Weight p a μ w) (h' : Weight p a ν w') :
    Weight p a (μ + ν) (w + w') := by
  intro L c hc hL
  rw [map_add, mul_add]
  exact (abs_add_le _ _).trans (add_le_add (h L c hc hL) (h' L c hc hL))

theorem sub (h : Weight p a μ w) (h' : Weight p a ν w') :
    Weight p a (μ - ν) (w + w') := by
  rw [sub_eq_add_neg]
  exact h.add (by simpa using h'.sign (show |(-1:ℝ)| = 1 by norm_num))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Atom} {b : ι → ℝ}
    (h : ∀ i ∈ s, Weight p a (f i) (b i)) : Weight p a (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  intro L c hc hL
  rw [map_sum, Finset.mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => h i hi L c hc hL)

theorem sum_const {ι : Type*} {s : Finset ι} {f : ι → Atom}
    (h : ∀ i ∈ s, Weight p a (f i) w) : Weight p a (∑ i ∈ s, f i) (s.card * w) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using sum (b := fun _ => w) h

theorem Q_atom_bound (hp : 0 < p) (hq : p < 2) (x y : ℝ) :
    |Q p (D x) (D y)| ≤ 2 * |x| ^ (p / 2) * |y| ^ (p / 2) := by
  have h := Q_sq_le hp hq (mass_D x) (mass_D y)
  rw [Q_D_self hp, Q_D_self hp] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, ← Real.rpow_mul_natCast (abs_nonneg x),
    ← Real.rpow_mul_natCast (abs_nonneg y), Nat.cast_ofNat, div_mul_cancel₀ _ (two_ne_zero' ℝ)]
  exact h.trans_eq (by ring)

theorem Q_atom (h : Weight p a μ w) (hp : 0 < p) (hq : p < 2) (y : ℝ) :
    |Q p (D y) μ| ≤ 2 * |y| ^ (p / 2) * w :=
  h (Q p (D y)) _ (by positivity) (fun x _ => Q_atom_bound hp hq y x)

theorem Q_le (h : Weight p a μ w) (h' : Weight p a' ν w') (hp : 0 < p) (hq : p < 2) :
    |Q p μ ν| ≤ 2 * w * w' := by
  apply h' (Q p μ) (2 * w) (mul_nonneg (by norm_num) h.nonneg)
  intro y _
  rw [Q_comm, mul_right_comm]
  exact h.Q_atom hp hq y

end Weight

/-- Pairings of moving scalar tables are continuous even when some atom
locations coincide. -/
theorem continuous_pairing {X ι κ : Type} [TopologicalSpace X]
    (hp : 0 < p) (s : Finset ι) (t : Finset κ) (c : ι → ℝ) (d : κ → ℝ)
    (f : X → ι → ℝ) (g : X → κ → ℝ) (hf : ∀ i, Continuous fun x => f x i)
    (hg : ∀ j, Continuous fun x => g x j) :
    Continuous fun x => Q p (∑ i ∈ s, c i • D (f x i)) (∑ j ∈ t, d j • D (g x j)) := by
  simp_rw [Q_sum_left]
  simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul, Q_D_D hp]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (continuous_const.mul
    (((hf i).abs.rpow_const (fun _ => Or.inr hp.le) |>.add
      ((hg j).abs.rpow_const (fun _ => Or.inr hp.le))).sub
      (((hf i).sub (hg j)).abs.rpow_const (fun _ => Or.inr hp.le))))

end Equilateral.Lower
