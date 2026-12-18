import Equilateral.LowerAdvance
import Equilateral.LowerRadii

/-!
# The moment reset

For each old prefix there are two copies of an ordered pair. One is placed
at that prefix itself. The second is placed where the most recent letter
is erased, with the opposite sign of the healthy transform of the erased
letter. Together they contract the difference from the previous healthy
row. Two consecutive healthy tests thus require no further reset.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan

variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J) (j : Fin J)

def eraseLast (z : P.Pref j.val) : P.Pref j.val :=
  ⟨P.cut (j.val-1) z.val, fun _ hk => P.cut_ge z.val (by omega)⟩

def eraseSign (z : P.Pref j.val) : ℝ :=
  -(∏ k, if k.val < j.val-1 then 1 else (P.S.A k).w (P.S.A k).good (z.val k))

theorem eraseSign_abs (z : P.Pref j.val) : |P.eraseSign j z| = 1 := by
  rw [eraseSign, abs_neg, Finset.abs_prod]
  apply prod_eq_one
  intro k _
  split
  · exact abs_one
  · exact (P.S.A k).w_unit _ _

theorem eraseSign_mul (z : P.Pref j.val) (β : P.Word) :
    P.W β (P.eraseLast j z).val * P.eraseSign j z = -P.W (P.clip (j.val-1) β) z.val := by
  unfold eraseSign W
  rw [mul_neg, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  change (P.S.A k).w (β k) (P.cut (j.val-1) z.val k) * _ = _
  rcases lt_or_ge k.val (j.val-1) with h|h
  · rw [P.cut_lt _ h, P.clip_lt _ h, ite_eq_left h, mul_one]
  · rw [P.cut_ge _ h, P.clip_ge _ h, ite_eq_right h.not_gt, Alphabet.w_zero, one_mul]

/-- A prefix, a choice of original or projected location, and a multiplicity. -/
abbrev ResetIndex := P.Pref j.val × Bool × Bool

def resetLoc (z : P.Pref j.val) (a : Bool) := if a then P.eraseLast j z else z

def resetSign (z : P.Pref j.val) (a : Bool) : ℝ := if a then P.eraseSign j z else 1

theorem resetSign_abs (z : P.Pref j.val) (a : Bool) : |P.resetSign j z a| = 1 := by
  cases a <;> simp [resetSign, eraseSign_abs]

/-- The physical ordered pair. At the zeroth band there is no projection. -/
def resetPair (y : ℝ) (z : P.Pref j.val) (a c : Bool) : ℝ × ℝ :=
  if a = true ∧ j.val = 0 then (0,0)
  else orient (P.resetSign j z a) (P.B.R j * y) (if c then -(P.B.R j * y) else 0)

def resetData (f : P.Word → ℝ) (i : P.ResetIndex j) (t : P.Pref j.val) : ℝ × ℝ :=
  if P.resetLoc j i.1 i.2.1 = t then P.resetPair j (f i.1.val) i.1 i.2.1 i.2.2 else (0,0)

theorem resetData_continuous {X : Type} [TopologicalSpace X] (f : X → P.Word → ℝ)
    (hf : ∀ t, Continuous fun x => f x t) (i : P.ResetIndex j) (t : P.Pref j.val) :
    (Continuous fun x => (P.resetData j (f x) i t).1) ∧
    (Continuous fun x => (P.resetData j (f x) i t).2) := by
  by_cases h : P.resetLoc j i.1 i.2.1 = t
  · simp only [resetData, ite_eq_left h, resetPair]
    by_cases ha : i.2.1 = true ∧ j.val = 0
    · simp only [ite_eq_left ha]
      exact ⟨continuous_const, continuous_const⟩
    · simp only [ite_eq_right ha]
      refine orient_continuous (continuous_const.mul (hf _)) ?_
      by_cases hc : i.2.2 = true
      · simp only [ite_eq_left hc]
        exact (continuous_const.mul (hf _)).neg
      · simp only [ite_eq_right hc]
        exact continuous_const
  · simp only [resetData, ite_eq_right h]
    exact ⟨continuous_const, continuous_const⟩

theorem resetPair_prop {U : ℝ → Prop} (h0 : U 0) (hn : ∀ y, U y → U (-y))
    {y : ℝ} (hy : U (P.B.R j * y)) (z : P.Pref j.val) (a c : Bool) :
    U (P.resetPair j y z a c).1 ∧ U (P.resetPair j y z a c).2 := by
  unfold resetPair
  split
  · exact ⟨h0,h0⟩
  · apply orient_prop hy
    split
    · exact hn _ hy
    · exact h0

theorem resetData_radius [NeZero J] (i : Stage J b) (f : P.Word → ℝ)
    (hf : ∀ z : P.Pref j.val, P.Radius i j.val (f z.val))
    (d : P.ResetIndex j) (t : P.Pref j.val) :
    P.Radius i (j.val+1) (P.resetData j f d t).1 ∧
    P.Radius i (j.val+1) (P.resetData j f d t).2 := by
  have h0 := P.radius_zero i (j.val+1)
  unfold resetData
  split
  · exact P.resetPair_prop j h0 (fun _ => P.radius_neg) (P.radius_reset (hf d.1)) _ _ _
  · exact ⟨h0,h0⟩

def resetRow (e : P.ResetIndex j → Place (P.r j)) (f : P.Word → ℝ) (β : P.Word) :=
  ∑ d, P.contribution j β (e d) (P.resetData j f d)

theorem card_resetIndex : Fintype.card (P.ResetIndex j) ≤ 4 * P.r j := by
  simp only [ResetIndex, Fintype.card_prod, Fintype.card_bool]
  have := P.card_pref_le j
  omega

theorem resetRow_bound (e : P.ResetIndex j → Place (P.r j)) (f : P.Word → ℝ) (β : P.Word)
    (i : Stage J b) (hf : ∀ z : P.Pref j.val, |f z.val| ≤ P.a i) :
    Weight p (P.a i) (P.resetRow j e f β) (P.tol j * P.H i) := by
  have hR := P.B.reset_pos j
  have hr := P.apos i
  have h₁ := P.Hpos i
  have h₂ : P.B.R j * P.a i ≤ P.a i := mul_le_of_le_one_left hr.le (P.B.reset_le _)
  have h : ∀ d : P.ResetIndex j, Weight p (P.a i) (P.contribution j β (e d) (P.resetData j f d))
      (6 * (P.q j : ℝ) * P.r j * (P.B.R j * P.a i) ^ (p/2)) := by
    intro d
    unfold resetData
    rw [P.contribution_single]
    have hpair := P.resetPair_prop j (U := fun y => |y| ≤ P.B.R j * P.a i)
      (by rw [abs_zero]; positivity) (fun _ h => (abs_neg _).trans_le h)
      (y := f d.1.val) (by
        rw [abs_mul, abs_of_pos hR]
        exact mul_le_mul_of_nonneg_left (hf _) hR.le) d.1 d.2.1 d.2.2
    exact (((P.S.A j).coeff_bound (β j) (e d) P.ppos (P.rpos j) hpair.1 hpair.2).sign
      (P.W_abs _ _)).enlarge h₂
  refine (Weight.sum_const (s := univ) (fun d _ => h d)).mono ?_
  rw [card_univ, Real.mul_rpow hR.le hr.le, P.a_half]
  have hc : (Fintype.card (P.ResetIndex j) : ℝ) ≤ 4 * (P.r j : ℝ) := by
    exact_mod_cast P.card_resetIndex j
  calc
    _ ≤ 4 * (P.r j : ℝ) * (6 * (P.q j : ℝ) * P.r j * (P.B.R j^(p/2) * P.H i)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (24 * (P.q j : ℝ) * (P.r j : ℝ)^2 * P.B.R j^(p/2)) * P.H i := by ring
    _ ≤ (128 * (P.q j : ℝ) * (P.r j : ℝ)^2 * P.B.R j^(p/2)) * P.H i := by gcongr; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (P.reset_small j) h₁.le

/-- Reference value with the last old digit replaced by a healthy one. -/
def reference (f : P.Word → ℝ) (β : P.Word) : Atom :=
  if j.val = 0 then 0 else P.raw j.val f (P.clip (j.val-1) β)

def contract := reset (P.B.m j : ℝ) (P.B.R j)

theorem reset_pair_sum (β : P.Word) (hg : P.fail j β = none)
    (e : P.ResetIndex j → Place (P.r j)) (he : ∀ d, (e d).1 = d.2.2)
    (f : P.Word → ℝ) (z : P.Pref j.val) (a : Bool) :
    ∑ c, P.contribution j β (e (z,a,c)) (P.resetData j f (z,a,c)) =
      (if a = true ∧ j.val = 0 then 0 else
        (P.W β (P.resetLoc j z a).val * P.resetSign j z a) • P.contract j (D (f z.val))) := by
  have hh (c : Bool) :
      P.contribution j β (e (z,a,c)) (P.resetData j f (z,a,c)) =
        P.W β (P.resetLoc j z a).val •
          ((if c then (P.B.m j : ℝ) else 1) •
            (D (P.resetPair j (f z.val) z a c).2 - D (P.resetPair j (f z.val) z a c).1)) := by
    unfold resetData
    rw [P.contribution_single, (P.S.A j).coeff_good hg, he]
  simp_rw [hh]
  rw [Fintype.sum_bool]
  by_cases h : a = true ∧ j.val = 0
  · simp [resetPair, h]
  · simp only [resetPair, ite_eq_right h, orient_diff (P.resetSign_abs j z a), contract,
      reset_D, ite_true, Bool.false_eq_true, ite_false, one_smul]
    module

theorem resetRow_good (β : P.Word) (hg : P.fail j β = none)
    (e : P.ResetIndex j → Place (P.r j)) (he : ∀ d, (e d).1 = d.2.2)
    (f : P.Word → ℝ) :
    P.resetRow j e f β = P.contract j (P.raw j.val f β - P.reference j f β) := by
  unfold resetRow ResetIndex
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, P.reset_pair_sum j β hg e he]
  by_cases h : j.val = 0
  · simp [resetLoc, resetSign, h, reference, raw, map_sum]
  · simp only [Fintype.sum_bool, resetLoc, resetSign, h, and_false, ite_false,
      ite_true, Bool.false_eq_true, mul_one, P.eraseSign_mul,
      neg_smul, sum_add_distrib, sum_neg_distrib, reference, raw, map_sub, map_sum, map_smul]
    abel

end Equilateral.Lower.Plan
