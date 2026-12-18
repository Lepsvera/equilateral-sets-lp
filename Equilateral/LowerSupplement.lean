import Equilateral.LowerPulse

/-!
# The supplementary rows solve the face inequalities

The sparse rows control changes across failures. A dense row equalizes
the diagonal. Its change at a failure is absorbed by the very same
edge that controls the corresponding equation.
-/
noncomputable section
open scoped Classical
namespace Equilateral.Lower.Plan
open Stage

variable {p : ℝ} {b M J : ℕ} [NeZero J] (P : Plan p b M J) (h : Estimates P.toConstants)
    (A : P.Energy) (mask : Masks P.U P.u P.L)

include h in
theorem lookup_exists : Nonempty (P.Lookup A mask) := by
  refine ⟨⟨P.Channel, P.Output,
    P.profile A mask, fun _ ↦ rfl, P.channelMap, fun x _ ↦ P.profile_support A mask x,
    P.channel_cost, fun x β i k ↦ P.dense A x β i k + P.sparse x β i k,
    fun x _ ↦ P.profile_pair A mask x, fun β i k ↦
      (P.dense_cont A β i k).add (P.sparse_cont β i k),
    fun _ hx ↦ P.dense_diag A hx, ?_, ?_, ?_⟩⟩
  · intro x hx β i k hi
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _)
      (div_pos (P.Hpos i) (P.Hpos k)).le).trans ?_
    rw [add_mul]
    refine (add_le_add (P.dense_small A h hx _ hi) (P.sparse_small h hx β hi)).trans ?_
    linarith [P.εpos]
  · intro x hx β i k v hf
    have hh := P.sparse_step x β i k v
    rw [ite_eq_left hf, sub_eq_zero] at hh
    rw [P.dense_good A hx β i k v hf, hh]
  · intro x hx β i k v hi hv hf s hs he
    let w := P.allowance v * frac b (level i k)^2
    have hw : P.ε * frac b v^6 ≤ w := by
      unfold w allowance
      rw [show (6:ℕ) = 4+2 by decide, pow_add, ← mul_assoc]
      have he' := P.εpos
      have hf' := frac_pos b v
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf'.le (frac_anti b hv) 2)
        (by positivity)
    have hd : |s * (P.dense A x (P.clip (v.val+1) β) i k - P.dense A x (P.clip v.val β) i k)| ≤
        w := by
      rw [abs_mul, hs, one_mul]
      exact P.dense_change A h hx β v hi
    have hb : 2*w ≤ s * (P.sparse x (P.clip (v.val+1) β) i k - P.sparse x (P.clip v.val β) i k) := by
      rw [P.sparse_step, ite_eq_right hf]
      exact P.band_face x β hi hv hs he
    linarith only [hw, (abs_le.mp hd).1, hb]

end Equilateral.Lower.Plan
