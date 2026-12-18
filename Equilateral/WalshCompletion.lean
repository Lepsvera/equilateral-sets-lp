import Equilateral.WalshSpectrum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp

/-!
# Completing a spectral diagonal

At a deficient frequency, a Walsh character attached to the group supplies the
missing mass. Dividing the signs by two makes every raw coordinate difference
zero or a unit, so the same argument works for every positive exponent.
-/

noncomputable section
open scoped Classical

namespace Equilateral

variable {F G A : Type} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F]
    [AddCommGroup A] [Module (ZMod 2) A] [Fintype A] {p w T : ℝ} {n : ℕ}
    {d e : F → ℝ}

private theorem sign_difference (hp : 0 < p) {x y : ℝ}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    |x / 2 - y / 2| ^ p = (1 - x * y) / 2 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num [Real.zero_rpow hp.ne']

omit [Fintype F] [Fintype A] in
private theorem prod_sign (f : F) (u : Label F) (a : A) (z : Label A) :
    chi f u * chi a z = 1 ∨ chi f u * chi a z = -1 := by
  rcases chi_sign f u with h | h <;> rcases chi_sign a z with t | t <;> simp [h, t]

/-- The sign block at a single frequency. -/
def signBlock (p w : ℝ) (m : G ↪ A) (f : F) (a : G × Label F) (z : Label A) : ℝ :=
  (2 * w / Fintype.card A) ^ p⁻¹ * (chi f a.2 * chi (m a.1) z / 2)

omit [Fintype F] in
theorem signBlock_distance (hp : 0 < p) (hw : 0 ≤ w) (m : G ↪ A) (f : F)
    (a b : G) (u v : Label F) :
    powerDist p (signBlock p w m f (a,u)) (signBlock p w m f (b,v)) =
      w * contrast a b u v f := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hpos : 0 ≤ 2 * w / Fintype.card A := by positivity
  have hterm (z : Label A) :
      |chi f u * chi (m a) z / 2 - chi f v * chi (m b) z / 2| ^ p =
      (1 - chi f (u - v) * (chi (m a) z * chi (m b) z)) / 2 := by
    rw [sign_difference hp (prod_sign f u (m a) z) (prod_sign f v (m b) z), chi_sub]
    ring
  unfold signBlock
  rw [powerDist_scale, abs_of_nonneg (Real.rpow_nonneg hpos _), Real.rpow_inv_rpow hpos hp.ne']
  simp only [powerDist, hterm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_label, chi_orthogonal_label,
    m.injective.eq_iff, contrast]
  by_cases h : a = b <;> simp only [h, ite_true, ite_false] <;> field_simp
  ring

theorem signBlock_spectrum (hp : 0 < p) (hw : 0 ≤ w) (m : G ↪ A) (f : F) :
    HasSpectrum p G (Fintype.card A) (fun g => if g = f then w else 0) := by
  have h : Realizes p (fun g => if g = f then w else 0) (signBlock p w m f) := by
    intro a b u v
    rw [signBlock_distance hp hw]
    simp [ite_mul]
  simpa using h.hasSpectrum

/-- Fill a prescribed finite set of deficits in parallel. -/
theorem HasSpectrum.fill_with (hd : HasSpectrum p G n d) (hp : 0 < p) (m : G ↪ A)
    (s : Finset F) (hle : ∀ f, d f ≤ e f) (heq : ∀ f, f ∉ s → d f = e f) :
    HasSpectrum p G (n + s.card * Fintype.card A) e := by
  have hs (f : s) : HasSpectrum p G (Fintype.card A)
      (fun g => if g = f.val then e f.val - d f.val else 0) :=
    signBlock_spectrum hp (sub_nonneg.mpr (hle _)) m f.val
  have h := hd.add (HasSpectrum.sum hs)
  have hde : (fun g => d g + ∑ f : s, if g = f.val then e f.val - d f.val else 0) = e := by
    funext g
    rw [Finset.univ_eq_attach,
      s.sum_attach (fun f => if g = f then e f - d f else 0)]
    by_cases hg : g ∈ s
    · simp [hg]
    · simp [hg, heq g hg]
  rw [hde] at h
  simpa using h

private theorem power_cost (k : ℕ) (hk : 0 < k) :
    2 ^ Nat.clog 2 k ≤ 2 * k := by
  rcases le_or_gt k 1 with h | h
  · rw [Nat.clog_of_right_le_one h, pow_zero]
    omega
  · have hpos := Nat.clog_pos (by decide : 1 < 2) h
    have heq : Nat.clog 2 k = (Nat.clog 2 k).pred + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
    conv_lhs => rw [heq, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 2 h).le

variable [Fintype G] [Nonempty G]

/-- The marker count is the least power of two at least the group count. -/
theorem HasSpectrum.fill (hd : HasSpectrum p G n d) (hp : 0 < p)
    (s : Finset F) (hle : ∀ f, d f ≤ e f) (heq : ∀ f, f ∉ s → d f = e f) :
    ∃ n' ≤ n + 2 * Fintype.card G * s.card, HasSpectrum p G n' e := by
  let B := Fin (Nat.clog 2 (Fintype.card G)) → ZMod 2
  have hb : Fintype.card B = 2 ^ Nat.clog 2 (Fintype.card G) := by
    simp [B, ZMod.card]
  have hleB : Fintype.card G ≤ Fintype.card B := by
    rw [hb]
    exact Nat.le_pow_clog (by decide) _
  obtain ⟨m⟩ := Function.Embedding.nonempty_of_card_le hleB
  refine ⟨_, ?_, hd.fill_with hp m s hle heq⟩
  rw [hb, mul_comm s.card]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (power_cost _ Fintype.card_pos)) _

omit [Fintype G] [Nonempty G] in
private theorem constant_contrast {a b : G} {u v : Label F} (h : (a,u) ≠ (b,v)) (T : ℝ) :
    ∑ f, T * contrast a b u v f = (Fintype.card F : ℝ) * T := by
  by_cases hab : a = b
  · subst b
    have huv : u ≠ v := fun he => h (by rw [he])
    simp [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_chi_of_ne_zero (sub_ne_zero.mpr huv)]
  · simp [contrast_ne hab]

omit [Nonempty G] in
theorem HasSpectrum.flat (hd : HasSpectrum p G n (fun _ : F => T)) (hT : 0 < T) :
    HasConfig p n (Fintype.card G * Fintype.card F) := by
  obtain ⟨X, hX⟩ := hd
  have h : IsPowerEquilateral p ((Fintype.card F : ℝ) * T) X := by
    rintro ⟨a,u⟩ ⟨b,v⟩ hab
    rw [hX, constant_contrast hab]
  have hn : 0 < (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.card_pos (α := F))
  simpa using h.hasConfig (mul_pos hn hT)

/-- Flat completion with the explicit budget of at most two coordinates per
group per deficient frequency. -/
theorem HasSpectrum.complete (hd : HasSpectrum p G n d) (hp : 0 < p) (hT : 0 < T)
    (s : Finset F) (hle : ∀ f, d f ≤ T) (heq : ∀ f, f ∉ s → d f = T) :
    HasConfig p (n + 2 * Fintype.card G * s.card) (Fintype.card G * Fintype.card F) := by
  obtain ⟨n', hn', h'⟩ := hd.fill (e := fun _ => T) hp s hle heq
  exact (h'.flat hT).pad hp.ne' hn'

variable {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]

omit [Nonempty G] in
/-- Omit the image of an injective linear map, retaining one translate for
each restriction to its image. -/
theorem HasSpectrum.omit_subspace (hd : HasSpectrum p G n d) (hT : 0 < T)
    (i : E →ₗ[ZMod 2] F) (hi : Function.Injective i) (hlt : Fintype.card E < Fintype.card F)
    (he : ∀ f, d f = if f ∈ Set.range i then 0 else T) :
    HasConfig p n (Fintype.card G * Fintype.card E) := by
  obtain ⟨X, hX⟩ := hd
  have hs : ∀ u : Label E, ∃ v : Label F, v.comp i = u :=
    LinearMap.dualMap_surjective_of_injective hi
  choose s hs using hs
  have hde (f : F) : d f = T - pushSpectrum i (fun _ => T) f := by
    rw [he]
    by_cases hf : f ∈ Set.range i
    · rw [ite_eq_left hf]
      obtain ⟨g, rfl⟩ := hf
      rw [pushSpectrum_apply _ hi, sub_self]
    · rw [ite_eq_right hf, pushSpectrum_of_notMem _ hf, sub_zero]
  let Y : G × Label E → Fin n → ℝ := fun a => X (a.1, s a.2)
  have hy : IsPowerEquilateral p (((Fintype.card F : ℝ) - Fintype.card E) * T) Y := by
    rintro ⟨a,u⟩ ⟨b,v⟩ hab
    have hab' : (a, s u) ≠ (b, s v) := by
      intro h
      apply hab
      simpa [hs] using congrArg (fun t : G × Label F => (t.1, t.2.comp i)) h
    change powerDist p (X (a,s u)) (X (b,s v)) = _
    rw [hX]
    simp only [hde, sub_mul, Finset.sum_sub_distrib, pushSpectrum_contrast, hs]
    rw [constant_contrast hab', constant_contrast hab]
  have hpos : 0 < (Fintype.card F : ℝ) - Fintype.card E := sub_pos.mpr (by exact_mod_cast hlt)
  simpa using hy.hasConfig (mul_pos hpos hT)

/-- This also allows deficits outside the omitted subspace. -/
theorem HasSpectrum.complete_omitting (hd : HasSpectrum p G n d) (hp : 0 < p) (hT : 0 < T)
    (i : E →ₗ[ZMod 2] F) (hi : Function.Injective i) (hlt : Fintype.card E < Fintype.card F)
    (s : Finset F) (hle : ∀ f, d f ≤ if f ∈ Set.range i then 0 else T)
    (heq : ∀ f, f ∉ s → d f = if f ∈ Set.range i then 0 else T) :
    HasConfig p (n + 2 * Fintype.card G * s.card) (Fintype.card G * Fintype.card E) := by
  obtain ⟨n', hn', h'⟩ := hd.fill (e := fun f => if f ∈ Set.range i then 0 else T) hp s hle heq
  exact (h'.omit_subspace hT i hi hlt (fun _ => rfl)).pad hp.ne' hn'

end Equilateral
