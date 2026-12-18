import Equilateral.LowerCount
import Equilateral.LowerChart
import Equilateral.LowerScalar

/-!
# From uniform scalar data to the logarithmic lower bound below two

The marker and tag together use `d` bits. Only `d²` extra bits are charged
for the conditional record. The tag estimate in `ScalarStage` was chosen
so that this cost, too, is linear in the stage count.
-/
noncomputable section
open Fintype
open scoped Classical
namespace Equilateral.Lower
local notation "𝔽" => ZMod 2

private theorem bits_bound {M h w r g e k : ℕ} (hh : 1 ≤ h)
    (hw : w = 2 * (g + (e+e) + k)) (hr : r + (e+e) = 2*w*14)
    (hg : g ≤ h) (hg' : g^2 ≤ 8*h) (he : e^2 ≤ M*h) (hk : k ≤ M*h) :
    2*w + (6*M+14) + ((w+w+(r+g)+(e+e)+(g+(e+e))^2)*2 + (e+e)) ≤
      h * (1000*(M+1)) := by
  have h₁ : e ≤ M*h := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans he
  have h₂ : (g+(e+e))^2 ≤ 2*(8*h) + 8*(M*h) := by
    have h' : (g+(e+e))^2 ≤ 2*g^2 + 8*e^2 := by
      zify
      nlinarith only [sq_nonneg ((g:ℤ) - 2*(e:ℤ))]
    exact h'.trans (by gcongr)
  have h₃ : M ≤ M*h := Nat.le_mul_of_pos_right _ hh
  rw [show h * (1000*(M+1)) = 1000*(M*h)+1000*h by ring]
  omega

variable {W D R G Z : Type} [Field W] [Module 𝔽 W] [Fintype W]
    [Field D] [Module 𝔽 D] [Fintype D] [AddCommGroup R] [Module 𝔽 R] [Fintype R]
    [AddCommGroup G] [Module 𝔽 G] [Fintype G]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z] {p : ℝ} {h M : ℕ}

omit [Fintype W] [Fintype R] [Fintype G] in
private theorem dimension_le (hk : bits D + (6*M+14) + (fieldBits W R G Z*2 + bits Z)
      ≤ h * (1000*(M+1))) :
    dimension M (card D) (2^fieldBits W R G Z) (card Z) ≤ 2^(h * (1000*(M+1))) := by
  unfold dimension
  rw [card_bits D, card_bits Z, ← pow_mul]
  calc
    _ ≤ 2 ^ bits D * (2 ^ (6*M+14) * (2 ^ (fieldBits W R G Z * 2) * 2 ^ bits Z)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))
    _ ≤ _ := by
      simp only [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega

namespace ScalarStage

variable (S : ScalarStage p h M)

include S in
theorem configuration_sequence (hp : 1 ≤ p) (hq : p < 2) (hh : 1 < h) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (h * (1000*(M+1))) ∧
      ∀ j, ∃ m, 4^j * N * h ≤ 8 * (6*M+14) * m ∧ HasConfig p (4^j * N) m := by
  let G := Label S.I
  let Z := Tag S.E
  let w := 2 * (bits G + bits Z + card S.K)
  have hg : card G = h := (card_label S.I).trans S.stages
  have hgp : 0 < bits G := Nat.pos_of_ne_zero (by
    intro he
    rw [card_bits G, he, pow_zero] at hg
    omega)
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨W, D, _, _, _, _, _, _, _, _, hwc, hdc, ⟨B⟩⟩ := Frame.exists_for w hw
  have hw' := bits_from_card hwc
  have hd : bits D = 2*w := bits_from_card (by
    rw [hdc, hwc, mul_comm 2 w, pow_mul 2 w 2])
  have hc : card W = card S.I ^ 2 * card (Tag S.E)^2 * 4^card S.K := by
    have hgi : card S.I = card G := (card_label S.I).symm
    rw [hwc, hgi]
    change 2^w = card G ^ 2 * card Z^2 * 4^card S.K
    rw [card_bits G, card_bits Z]
    unfold w
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
      ← pow_add]
    congr 1
    ring
  obtain ⟨R, _, _, _, hr, T, hT, ⟨A⟩⟩ :=
    profile_chart B S.R hp hq (by norm_num) S.orthogonal hc
  refine ⟨dimension M (card D) (2^fieldBits W R G Z) (card Z),
    by unfold dimension; positivity, dimension_le ?_, ?_⟩
  · have hz : bits Z = bits S.E + bits S.E := by
      unfold Z Tag
      rw [bits_prod, bits_label]
    have hr' : bits R + bits Z = 2*w*14 := by
      change card R * card Z = card D^14 at hr
      rw [card_bits R, card_bits Z, card_bits D, hd, ← pow_add, ← pow_mul] at hr
      exact Nat.pow_right_injective (by decide : 1 < 2) hr
    have h₁ := bits_le_card G
    have h₂ := bits_sq_le G
    rw [hg] at h₁ h₂
    rw [hz] at hr'
    unfold fieldBits Main
    simp only [bits_prod, hd, hw', hz]
    exact bits_bound (k := card S.K) hh.le (by unfold w; rw [hz])
      hr' h₁ h₂ S.tags S.slots
  · intro j
    have hh' : bits (G × Z) ≤ bits W := by
      rw [bits_prod, hw']
      unfold w
      omega
    have hh'' : 0 < bits (G × Z) := by rw [bits_prod]; omega
    have hseq := A.sequence B S.π S.support S.cost (zero_lt_one.trans_le hp) hT hdc hh'' hh' j
    rw [card_label, S.stages] at hseq
    exact hseq

end ScalarStage

theorem ScalarFamily.logLowerBound (hp : 1 ≤ p) (hq : p < 2)
    (H : ScalarFamily p) : LogLowerBound p := by
  obtain ⟨B,M,J₀,hB,_,hS⟩ := H
  have fam : GeometricFamily p B (1000*(M+1)) (8*(6*M+14)) (J₀+1) := by
    intro J hJ
    obtain ⟨S⟩ := hS J (by omega)
    exact S.configuration_sequence hp hq (one_lt_pow₀ hB (by omega))
  exact fam.lowerBound (zero_lt_one.trans_le hp).ne' hB (by positivity) (by positivity)

end Equilateral.Lower
