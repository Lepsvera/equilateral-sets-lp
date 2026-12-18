import Equilateral.LowerGauss
import Mathlib.Algebra.CharP.Two

/-!
# Punctured lines in a binary plane

The exceptional frequencies of a chirped line lie on one affine hyperplane.
A frequency hits at most two distinct slopes. This last fact keeps the
coefficients bounded even when a bundle contains many lines.
-/

noncomputable section
open scoped Classical
open Finset

namespace Equilateral.Lower.Plane

variable {F : Type} [Field F] [Algebra Bit F] [Fintype F]

def phase (β t : F × F) : Bit :=
  Algebra.trace Bit F (β.2*t.1 + β.1*t.2 + t.1*t.2)

def weight (β t : F × F) : ℝ := walshSign (phase β t)

def hit (β : F × F) (s : F) : Prop := β.2 + s*β.1 + (binarySquare F).symm s = 0

def coeff (β : F × F) (s : F) : ℝ :=
  (if hit β s then (Fintype.card F : ℝ) else 0) - 1

theorem line_sum (β : F × F) (s : F) :
    (∑ x ∈ univ.erase (0 : F), weight β (x,s*x)) = coeff β s := by
  exact chirped_line β.2 β.1 s

omit [Fintype F] in
@[simp] theorem weight_zero (β : F × F) : weight β 0 = 1 := by
  simp [weight, phase]

omit [Fintype F] in
theorem weight_unit (β t : F × F) : |weight β t| = 1 := by
  unfold weight walshSign
  split <;> simp

def tagEquiv (F : Type) [Field F] [Algebra Bit F] [Fintype F] : (F × F) ≃ₗ[Bit] Tag F :=
  (LinearEquiv.refl Bit F).prodCongr (fieldLabel _ (trace_ne_zero F))

theorem phase_tag (β t : F × F) :
    phase β t = chirp (tagEquiv F t) + polar (tagEquiv F β) (tagEquiv F t) := by
  change _ = Algebra.trace Bit F (t.2*t.1) +
    (Algebra.trace Bit F (β.2*t.1) + Algebra.trace Bit F (t.2*β.1))
  rw [phase, ← map_add, ← map_add]
  congr 1
  ring

theorem orthogonal (β γ : F × F) :
    (∑ t, weight β t * weight γ t) =
       if β = γ then (Fintype.card (F × F) : ℝ) else 0 := by
  have h (t : F × F) : weight β t * weight γ t =
      walshSign (polar (tagEquiv F β) (tagEquiv F t) +
        polar (tagEquiv F γ) (tagEquiv F t)) := by
    rw [weight, weight, phase_tag, phase_tag, ← walshSign_add, add_add_add_comm,
      binary_double, zero_add]
  simp_rw [h]
  refine (Equiv.sum_comp (tagEquiv F).toEquiv
    (fun t ↦ walshSign (polar (tagEquiv F β) t + polar (tagEquiv F γ) t))).trans ?_
  simp only [polar_orthogonal, (tagEquiv F).injective.eq_iff, Fintype.card_congr (tagEquiv F).toEquiv]

variable [CharP F 2]

theorem miss {z s : F} (h : z ≠ s) : ¬ hit ((0,(binarySquare F).symm z)) s := by
  simpa [hit, CharTwo.add_eq_zero, (binarySquare F).symm.injective.eq_iff] using h

private theorem two_hit {β : F × F} {s t : F} (hs : hit β s) (ht : hit β t) (hne : s ≠ t) :
    (s+t) * β.1^2 = 1 := by
  have hsq (s : F) (h : hit β s) : β.2^2 + s^2 * β.1^2 = s := by
    rw [hit, CharTwo.add_eq_zero] at h
    rw [← mul_pow, ← CharTwo.add_sq, h, ← binarySquare_apply,
      LinearEquiv.apply_symm_apply]
  have h : (s+t)^2 * β.1^2 = s+t := by
    rw [CharTwo.add_sq, add_mul]
    calc
      _ = (β.2^2 + s^2 * β.1^2) + (β.2^2 + t^2 * β.1^2) := by
        rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
      _ = s+t := by rw [hsq s hs, hsq t ht]
  apply mul_left_cancel₀ (show s+t ≠ 0 from mt CharTwo.add_eq_zero.mp hne)
  rw [← mul_assoc, ← sq, h, mul_one]

theorem hit_count {N : Type} [Fintype N] (s : N ↪ F) (β : F × F) :
    (univ.filter fun i => hit β (s i)).card ≤ 2 := by
  by_contra! hc
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hc
  simp only [mem_filter, mem_univ, true_and] at ha hb hc
  have h := two_hit ha hb (s.injective.ne hab)
  have h' := two_hit ha hc (s.injective.ne hac)
  have hβ : β.1^2 ≠ 0 := by intro hz; simp [hz] at h
  exact hbc (s.injective (add_left_cancel (mul_right_cancel₀ hβ (h.trans h'.symm))))

theorem bundle_bound {N : Type} [Fintype N] (s : N ↪ F) (β : F × F) :
    |∑ i, coeff β (s i)| ≤ 3 * (Fintype.card F : ℝ) := by
  have h1 : (Fintype.card N : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Fintype.card_le_of_injective s s.injective
  have h2 : ((univ.filter fun i => hit β (s i)).card : ℝ) ≤ 2 := by
    exact_mod_cast hit_count s β
  simp only [coeff, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
    Finset.card_univ, mul_one]
  rw [abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card N),
    Nat.cast_nonneg (α := ℝ) (univ.filter fun i => hit β (s i)).card,
    Nat.cast_nonneg (α := ℝ) (Fintype.card F)]

end Equilateral.Lower.Plane
