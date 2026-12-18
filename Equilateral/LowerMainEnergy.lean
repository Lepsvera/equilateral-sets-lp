import Equilateral.LowerHealthy
import Equilateral.LowerCore

/-!
# Size and stability of the normalized main channel

The main row starts at its head and each later band changes it by at most
twice the corresponding tolerance. The product character at a prefix only
sees that prefix of the frequency. These two facts yield the small change
at a new test, without any control of individual atom locations as the
frequency varies.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan.Main

open Stage
variable {p : ℝ} {b M J : ℕ} [NeZero J] {P : Plan p b M J} (T : P.Main)

def normalized (x : P.Cube) (β : P.Word) (i : Stage J b) : Atom :=
  (P.H i)⁻¹ • T.row x β i J

def pair (x : P.Cube) (β : P.Word) (i k : Stage J b) :=
  Q p (T.normalized x β i) (T.normalized x β k)

variable (x : P.Cube) (hx : x ∈ P.box) (β : P.Word) (i k : Stage J b)

include hx in
theorem rest_bound :
    Weight p (P.a i) (T.row x β i J - D (P.a i)) (2 * P.ε^2 * P.H i) := by
  rw [← T.row_zero x β i]
  exact P.weighted_telescope (T.row x β i) (Nat.zero_le J) (P.Hpos i) (P.tol_total _)
    fun j => (T.ok i).bound x hx β j j.isLt

include hx in
theorem row_bound :
    Weight p (P.a i) (T.row x β i J) ((11/10) * P.H i) := by
  have h := (T.rest_bound x hx β i).add (Weight.atom_le P.ppos.le (abs_of_pos (P.apos i)).le)
  rw [sub_add_cancel, P.a_half, ← add_one_mul] at h
  refine h.mono (mul_le_mul_of_nonneg_right ?_ (P.Hpos i).le)
  nlinarith [P.εpos, P.εle]

include hx in
theorem row_coarse : Weight p (P.a i) (T.row x β i J) (2 * P.H i) :=
  (T.row_bound x hx β i).mono (mul_le_mul_of_nonneg_right (by norm_num) (P.Hpos i).le)

include hx in
theorem norm_bound : Weight p (P.a i) (T.normalized x β i) (11/10) := by
  have h := (T.row_bound x hx β i).smul (P.H i)⁻¹
  rw [abs_of_pos (inv_pos.mpr (P.Hpos i)), mul_left_comm, inv_mul_cancel₀ (P.Hpos i).ne',
    mul_one] at h
  exact h

include hx in
theorem norm_range : T.pair x β i i ∈ Set.Icc 0 3 := by
  have h := T.norm_bound x hx β i
  have hq := (abs_le.mp (h.Q_le h P.ppos P.hq)).2
  exact ⟨Q_nonneg P.ppos P.hq h.mass_zero, hq.trans (by norm_num)⟩

include hx in
theorem row_later (v : Fin J) :
    Weight p (P.a i) (T.row x β i J - T.row x β i v.val)
      (2 * (P.ε^2 * frac b v ^ 9) * P.H i) :=
  P.weighted_telescope (T.row x β i) v.isLt.le (P.Hpos i) (P.tol_later v)
    fun j => (T.ok i).bound x hx β j j.isLt

include hx in
theorem norm_change (v : Fin J) :
    Weight p (P.a i) (T.normalized x (P.clip (v.val+1) β) i - T.normalized x (P.clip v.val β) i)
      (4 * P.ε^2 * frac b v ^ 9) := by
  have h := (T.row_later x hx (P.clip (v.val+1) β) i v).sub
    (T.row_later x hx (P.clip v.val β) i v)
  rw [T.row_clip x β i (Nat.le_succ _), T.row_clip x β i le_rfl, sub_sub_sub_cancel_right] at h
  unfold normalized
  rw [← smul_sub]
  refine (h.smul _).mono ?_
  have hh := P.Hpos i
  rw [abs_of_pos (inv_pos.mpr hh)]
  exact le_of_eq (by field_simp; ring)

include hx in
theorem pair_change (v : Fin J) :
    |T.pair x (P.clip (v.val+1) β) i k - T.pair x (P.clip v.val β) i k| ≤
      64 * P.ε^2 * frac b v ^ 9 := by
  have h₁ := (T.norm_change x hx β i v).Q_le
    (T.norm_bound x hx (P.clip (v.val+1) β) k) P.ppos P.hq
  have h₂ := (T.norm_bound x hx (P.clip v.val β) i).Q_le
    (T.norm_change x hx β k v) P.ppos P.hq
  rw [map_sub, LinearMap.sub_apply] at h₁
  rw [map_sub] at h₂
  unfold pair
  have hs := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_add_sub_cancel] at hs
  refine hs.trans ?_
  have hξ := frac_pos b v
  nlinarith only [show 0 ≤ P.ε^2 * frac b v ^ 9 by positivity]

theorem pair_good (v : Fin J) (hg : P.fail v β = none) :
    T.pair x (P.clip (v.val+1) β) i k = T.pair x (P.clip v.val β) i k := by
  simp only [pair, normalized, T.row_change_good x β _ v hg]

theorem pair_history (n : ℕ) (hn : n ≤ J) :
    T.pair x (P.clip n β) i k = T.pair x (P.hist n β) i k := by
  simp only [pair, normalized, T.row_history x β _ n hn]

theorem pair_continuous : Continuous fun x => T.pair x β i k := by
  simp only [pair, normalized, map_smul, smul_eq_mul]
  refine continuous_const.mul (continuous_const.mul ?_)
  exact continuous_pairing P.ppos univ univ
    (fun z : P.Pref J => P.W β z.val) (fun z : P.Pref J => P.W β z.val)
    (fun x z => T.f i x z.val) (fun x z => T.f k x z.val)
    (fun z => (T.ok i).continuous _) (fun z => (T.ok k).continuous _)

theorem pair_scale (s : ℝ) :
    s * T.pair x β i k * (P.H i / P.H k) =
      s * Q p (T.row x β i J) (T.row x β k J) / P.H k ^ 2 := by
  have hi := P.Hpos i
  have hk := P.Hpos k
  rw [pair, normalized, normalized, Q_smul_left, map_smul, smul_eq_mul]
  field_simp

def energy : P.Energy where
  val x β i := T.pair x β i i
  continuous β i := T.pair_continuous β i i
  range x hx β i := T.norm_range x hx β i
  good x _ β i v hg := T.pair_good x β i i v hg
  change x hx β i v := T.pair_change x hx β i i v

end Equilateral.Lower.Plan.Main
