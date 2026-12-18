import Equilateral.LowerAdvance
import Equilateral.LowerRadii

/-!
# Contacts with the older heads

Each active older head receives one movable contact for every old
frequency. The sign at a physical prefix is the sign of that frequency
there. Orthogonality selects exactly one contact at a healthy test.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan

open Stage
variable {p : ℝ} {b M J : ℕ} [NeZero J] (P : Plan p b M J)
    (i : Stage J b) (j : Fin J)

/-- Older heads first addressed at this band. -/
def anchors := univ.filter (fun k : Stage J b => P.n k < P.n i ∧ level i k = j)

@[simp] theorem mem_anchors {k : Stage J b} :
    k ∈ P.anchors i j ↔ P.n k < P.n i ∧ level i k = j := by simp [anchors]

theorem card_anchors : (P.anchors i j).card ≤ P.r j := by
  refine (width_bound j i _ ?_).trans (P.B.block j)
  intro k hk
  rw [← (P.mem_anchors _ _ |>.mp hk).2]
  exact same_level i k

abbrev ContactIndex := ↥(P.anchors i j) × P.Pref j.val × Bool

theorem card_contactIndex : Fintype.card (P.ContactIndex i j) ≤ 2 * P.r j ^ 2 := by
  simp only [ContactIndex, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
  calc
    _ ≤ P.r j * (P.r j * 2) := by
      gcongr
      · exact P.card_anchors i j
      · exact P.card_pref_le j
    _ = _ := by ring

theorem index_room : Fintype.card (P.ContactIndex i j) + 4 * P.r j ≤ P.r j ^ 3 := by
  have hr : 8 ≤ P.r j := P.B.room j
  have h₁ := Nat.mul_le_mul_right (P.r j) hr
  have h₂ := Nat.mul_le_mul_right (P.r j ^ 2) hr
  have h₃ := P.card_contactIndex i j
  nlinarith

def contactControl (x : P.Cube) (β : P.Word) (k : Stage J b) :=
  x (i,k,P.hist j.val β,none)

def group (x : P.Cube) (β : P.Word) : Atom :=
  ∑ k ∈ P.anchors i j, P.count j.val • contact P.δ (P.a k) (P.contactControl i j x β k)

theorem group_hist (x : P.Cube) {β γ : P.Word} (h : P.hist j.val β = P.hist j.val γ) :
    P.group i j x β = P.group i j x γ := by
  simp only [group, contactControl, h]

theorem group_neutral (x : P.Cube) (hx : x ∈ P.box) (β : P.Word) :
    Neutral p (P.group i j x β) := by
  exact Neutral.sum fun k _ =>
    (contact_neutral p P.δpos P.δle (P.apos k) (P.mem_box hx _)).smul _

omit [NeZero J] in
def arm (c : Bool) (y : ℝ) : ℝ := if c then y else -y

def contactData (x : P.Cube) (d : P.ContactIndex i j) (z : P.Pref j.val) : ℝ × ℝ :=
  let t := P.contactControl i j x d.2.1.val d.1.val
  orient (P.W d.2.1.val z.val)
    (arm d.2.2 (P.a d.1.val * slide P.δ (-t)))
    (arm d.2.2 (P.a d.1.val * slide P.δ t))

theorem contactData_continuous (d : P.ContactIndex i j) (z : P.Pref j.val) :
    (Continuous fun x => (P.contactData i j x d z).1) ∧
    (Continuous fun x => (P.contactData i j x d z).2) := by
  have h : Continuous fun x => P.contactControl i j x d.2.1.val d.1.val := continuous_apply _
  have h' {g : P.Cube → ℝ} (hg : Continuous g) :
      Continuous fun x => arm d.2.2 (P.a d.1.val * slide P.δ (g x)) := by
    have hl : Continuous fun x => P.a d.1.val * slide P.δ (g x) :=
      continuous_const.mul (continuous_const.add (continuous_const.mul
        ((hg.add continuous_const).div_const _)))
    by_cases hd : d.2.2 = true
    · simp only [arm, ite_eq_left hd]; exact hl
    · simp only [arm, ite_eq_right hd]; exact hl.neg
  exact orient_continuous (h' h.neg) (h' h)

theorem contactData_prop (x : P.Cube) (hx : x ∈ P.box)
    (d : P.ContactIndex i j) (z : P.Pref j.val) {U : ℝ → Prop}
    (hn : ∀ y, U y → U (-y))
    (hc : ∀ t ∈ Set.Icc (-1:ℝ) 1, U (P.a d.1.val * slide P.δ t)) :
    U (P.contactData i j x d z).1 ∧ U (P.contactData i j x d z).2 := by
  have h (y : ℝ) (hy : U y) : U (arm d.2.2 y) := by
    unfold arm
    split
    · exact hy
    · exact hn _ hy
  have ht : P.contactControl i j x d.2.1.val d.1.val ∈ Set.Icc (-1:ℝ) 1 := P.mem_box hx _
  exact orient_prop (h _ (hc _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)) (h _ (hc _ ht))

theorem contactData_radius (x : P.Cube) (hx : x ∈ P.box)
    (d : P.ContactIndex i j) (z : P.Pref j.val) :
    P.Radius i (j.val+1) (P.contactData i j x d z).1 ∧
    P.Radius i (j.val+1) (P.contactData i j x d z).2 := by
  obtain ⟨h,hh⟩ := (P.mem_anchors i j).mp d.1.property
  exact P.contactData_prop i j x hx d z (fun _ => P.radius_neg)
    (fun _ => P.radius_contact h hh)

def contactRow (e : P.ContactIndex i j → Place (P.r j)) (x : P.Cube) (β : P.Word) :=
  ∑ d, P.contribution j β (e d) (P.contactData i j x d)

theorem contact_bound (e : P.ContactIndex i j → Place (P.r j))
    (x : P.Cube) (hx : x ∈ P.box) (β : P.Word) (d : P.ContactIndex i j) :
    Weight p (P.a i) (P.contribution j β (e d) (P.contactData i j x d))
      ((P.r j : ℝ) * (6 * (P.q j : ℝ) * P.r j * (P.H i / P.sep j))) := by
  have h : P.n d.1.val < P.n i := ((P.mem_anchors _ _).mp d.1.property).1
  have hl : level i d.1.val = j := ((P.mem_anchors _ _).mp d.1.property).2
  have hb : ∀ z, |(P.contactData i j x d z).1| ≤ P.a d.1.val ∧
      |(P.contactData i j x d z).2| ≤ P.a d.1.val := by
    intro z
    refine P.contactData_prop i j x hx d z (U := fun y => |y| ≤ P.a d.1.val)
      (fun _ hy => (abs_neg _).trans_le hy) ?_
    intro t ht
    have ht' := slide_mem P.δle ht
    rw [abs_of_pos (mul_pos (P.apos _) (P.δpos.trans_le ht'.1))]
    exact mul_le_of_le_one_right (P.apos _).le ht'.2
  have hm : P.H d.1.val ≤ P.H i / P.sep j := by
    rw [le_div_iff₀ (P.sep_pos j), mul_comm]
    have hscale := P.H_scale (P.gap h)
    rw [hl] at hscale
    exact hscale
  refine ((P.contribution_bound j β (e d) _ hb).enlarge (P.a_mono h)).mono ?_
  rw [P.a_half]
  have hp := P.Hpos d.1.val
  have hq := P.count_pos j.val
  gcongr
  exact P.count_le j

theorem contactRow_bound (e : P.ContactIndex i j → Place (P.r j))
    (x : P.Cube) (hx : x ∈ P.box) (β : P.Word) :
    Weight p (P.a i) (P.contactRow i j e x β) (P.tol j * P.H i) := by
  refine (Weight.sum_const (s := univ) (fun d _ => P.contact_bound i j e x hx β d)).mono ?_
  rw [card_univ]
  have hc : (Fintype.card (P.ContactIndex i j) : ℝ) ≤ 2 * (P.r j : ℝ)^2 := by
    exact_mod_cast P.card_contactIndex i j
  have hi := P.Hpos i
  have hs := P.sep_pos j
  calc
    _ ≤ 2 * (P.r j : ℝ)^2 * ((P.r j : ℝ) * (6 * (P.q j : ℝ) * P.r j * (P.H i / P.sep j))) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (12 * (P.q j : ℝ) * (P.r j : ℝ)^4 / P.sep j) * P.H i := by ring
    _ ≤ (128 * P.C * (P.q j : ℝ) * (P.r j : ℝ)^4 / P.sep j) * P.H i := by
      have h : (12:ℝ) ≤ 128 * P.C := by linarith [P.hC]
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (P.gap_small j) hi.le

theorem contact_pair_sum (β : P.Word) (hg : P.fail j β = none)
    (e : P.ContactIndex i j → Place (P.r j)) (he : ∀ d, (e d).1 = false) (x : P.Cube)
    (k : ↥(P.anchors i j)) (t : P.Pref j.val) :
    ∑ c, P.contribution j β (e (k,t,c)) (P.contactData i j x (k,t,c)) =
      (if P.sub j.val β = t then P.count j.val else 0) •
        contact P.δ (P.a k.val) (P.contactControl i j x t.val k.val) := by
  have heq : P.sub j.val β = t ↔ P.cut j.val β = P.cut j.val t.val := by
    rw [P.cut_pref]
    exact Subtype.ext_iff
  simp only [heq, ← P.W_orthogonal β t.val j.val j.isLt.le, Finset.sum_smul]
  unfold contribution
  rw [Finset.sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_bool, mul_smul]
  simp only [Alphabet.coeff_good (A := P.S.A j) (β := β j) hg, he, Bool.false_eq_true,
    ite_false, one_smul, contactData, orient_diff (P.W_abs _ _), arm, ite_true,
    contact, smul_add]

theorem contactRow_good (β : P.Word) (hg : P.fail j β = none)
    (e : P.ContactIndex i j → Place (P.r j)) (he : ∀ d, (e d).1 = false) (x : P.Cube) :
    P.contactRow i j e x β = P.group i j x β := by
  unfold contactRow ContactIndex group
  rw [Fintype.sum_prod_type, sum_subtype (p := fun k => k ∈ P.anchors i j)
    (P.anchors i j) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [P.contact_pair_sum i j β hg e he x]
  rw [sum_eq_single (P.sub j.val β)]
  · simp [contactControl, sub, hist_cut]
  · intro t _ h
    simp [h.symm]
  · simp

end Equilateral.Lower.Plan
