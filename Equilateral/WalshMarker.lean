import Equilateral.WalshBasic
import Mathlib.Tactic.Ring

/-!
# Orthogonal sums indexed by a binary marker

The bilinear form need not be positive definite. Orthogonality of the input
rows, equality of their diagonal entries, and the Walsh character identity
suffice to compute every mixed pairing.
-/

noncomputable section
open scoped Classical

namespace Equilateral

variable {I C : Type} [Fintype I] [Fintype C] {p T : ℝ}

/-- Expand a pairing in a finite family of pairwise orthogonal rows. -/
theorem orthogonal_sum (v : I → C → Atom)
    (horth : ∀ i j, (∑ c, Q p (v i c) (v j c)) = if i = j then T else 0)
    (a b : I → ℝ) :
    (∑ c, Q p (∑ i, a i • v i c) (∑ j, b j • v j c)) =
      ∑ i, a i * b i * T := by
  have hexp (c : C) :
      Q p (∑ i, a i • v i c) (∑ j, b j • v j c) =
      ∑ i, ∑ j, a i * b j * Q p (v i c) (v j c) := by
    rw [Q_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Q_smul_left, map_smul, smul_eq_mul, mul_assoc]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, horth]
  simp [mul_ite]

variable [AddCommGroup I] [Module (ZMod 2) I]

/-- Two unnormalized Walsh sums have zero pairing for distinct markers. -/
theorem marker_sum (v : I → C → Atom)
    (horth : ∀ i j, (∑ c, Q p (v i c) (v j c)) = if i = j then T else 0)
    (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) (g g' : Label I) :
    (∑ c, Q p (∑ i, (ε i * chi i g) • v i c) (∑ j, (ε j * chi j g') • v j c)) =
      if g = g' then (Fintype.card I : ℝ) * T else 0 := by
  rw [orthogonal_sum v horth]
  have hterm (i : I) : ε i * chi i g * (ε i * chi i g') = chi i g * chi i g' := by
    rw [mul_mul_mul_comm, hε, one_mul]
  simp_rw [hterm]
  rw [← Finset.sum_mul, chi_orthogonal]
  simp [ite_mul]

/-- Multiplying each channel by a common sign in both arguments changes no
pairing. This handles the channel-dependent signs of a Fourier shift. -/
theorem channel_sign (p : ℝ) (v w : C → Atom) (δ : C → ℝ) (hδ : ∀ c, δ c * δ c = 1) :
    (∑ c, Q p (δ c • v c) (δ c • w c)) = ∑ c, Q p (v c) (w c) := by
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Q_smul_left, map_smul, smul_eq_mul, ← mul_assoc, hδ, one_mul]

end Equilateral
