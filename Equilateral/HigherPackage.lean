import Equilateral.HigherChannels

/-!
# Separating stage residues by channel copies

An entry belongs to one residue and one channel. Inactive copies receive
the zero table. The indexing equivalence allows the final charts to use
ordinary finite ordinals without changing any sum.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector

variable {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
  {s u : ℕ} {p R : ℝ} {j : ChartIdx s} {D : Core p Y} {W : Charge D}

abbrev Program (j : ChartIdx s) := Fin (modulus j) × Channel j
def width (j : ChartIdx s) := Fintype.card (Program j)
def decode (j : ChartIdx s) : Fin (width j) ≃ Program j := (Fintype.equivFin (Program j)).symm

def residue (j : ChartIdx s) (i : Stage s) : Fin (modulus j) :=
  ⟨i.val % modulus j,Nat.mod_lt _ (modulus_pos j)⟩

def origin (t : Channel j) : Option (Slot s) :=
  match t with
  | .inl _ => none
  | .inr k => some k.val

def slot (j : ChartIdx s) (t : Fin (width j)) := origin (decode j t).2

lemma chart_cost (u : ℕ) (j : ChartIdx s) :
    (∑ t : Fin (width j),
      if slot j t = none then Fintype.card ((schedule u s).support j) else 1) =
      modulus j * (2 * Fintype.card ((schedule u s).support j) + Fintype.card (Upper j)) := by
  unfold slot
  rw [(decode j).sum_comp (fun t ↦ if origin t.2 = none then
    Fintype.card ((schedule u s).support j) else 1),Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,Fintype.card_bool,origin,ite_true,Option.some_ne_none,
    ite_false,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,two_mul]

def table (W : Charge D) (u : ℕ) (R : ℝ) (j : ChartIdx s) (x : Tuning s) (i : Stage s)
    (t : Fin (width j)) : Label (Y × Words u s) → ℝ :=
  if (decode j t).1 = residue j i then channels W u R j x i (decode j t).2 else fun _ ↦ 0

lemma row_table (W : Charge D) (R : ℝ) (j : ChartIdx s) (x : Tuning s)
    (i : Stage s) (t : Fin (width j)) (f : Y × Words u s) :
    row (table W u R j x i t) f = if (decode j t).1 = residue j i then
      row (channels W u R j x i (decode j t).2) f else 0 := by
  unfold table; split <;> simp [row_nil]

lemma table_support (W : Charge D) (R : ℝ) (j : ChartIdx s) (x : Tuning s)
    (i : Stage s) (t : Fin (width j)) (γ : Y) (ζ : Words u s)
    (h : row (table W u R j x i t) (γ,ζ) ≠ 0) : ζ ∈ (schedule u s).support j := by
  by_contra hz
  apply h
  simp [row_table,channel_unsupported W R x i γ hz]

lemma table_auxiliary (W : Charge D) (u : ℕ) (R : ℝ) (j : ChartIdx s) (x : Tuning s)
    (t : Fin (width j)) (k : Slot s) (h : slot j t = some k) :
    upper j k ∧ ∀ i γ ζ, γ ∈ D.good → row (table W u R j x i t) (γ,ζ) ≠ 0 →
      (schedule u s).test k ζ = 0 := by
  unfold slot at h
  cases ht : (decode j t).2 with
  | inl b => simp [ht,origin] at h
  | inr l =>
    have hk : l.val = k := by simpa [ht,origin] using h
    subst k
    refine ⟨l.property,fun i γ ζ hγ hr ↦ ?_⟩
    rw [test_zero]
    by_contra hz
    apply hr
    simp [row_table,ht,channels,aux_regular_off D _ _ hγ hz]

lemma table_mixed (W : Charge D) (R : ℝ) (j : ChartIdx s) (x : Tuning s)
    (i l : Stage s) (f : Y × Words u s) (a b : ℝ) :
    mixed p (fun t ↦ row (table W u R j x i t) f)
      (fun t ↦ row (table W u R j x l t) f) a b =
      if residue j i = residue j l then
        mixed p (fun t ↦ row (channels W u R j x i t) f)
          (fun t ↦ row (channels W u R j x l t) f) a b else 0 := by
  let g (r : Stage s) (t : Program j) :=
    if t.1 = residue j r then row (channels W u R j x r t.2) f else 0
  simp only [mixed,row_table]
  rw [(decode j).sum_comp (fun t ↦ Q p (dilate a (g i t)) (dilate b (g l t))),
    Fintype.sum_prod_type,sum_eq_single_of_mem (residue j i) (mem_univ _)]
  · by_cases h : residue j i = residue j l <;> simp [g,h]
  · intro r _ hr; simp [g,hr]

lemma table_energy (W : Charge D) (R : ℝ) (j : ChartIdx s) (x : Tuning s)
    (i : Stage s) (γ : Y) (ζ : Words u s) :
    energy p (table W u R j x i) γ ζ = energy p (channels W u R j x i) γ ζ := by
  simpa only [mixed,energy,dilate_one,ite_true] using table_mixed W R j x i i (γ,ζ) 1 1

end Equilateral.Higher.Selector

end

/-!
## Packaging the selector construction

The energy checks hold in every active copy. The solved equations apply
to pairs within a residue class, while different classes have disjoint
channels. Their union obeys the same histogram estimate.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector

open StageRows

variable {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
  {s u : ℕ} {p R L : ℝ} {j : ChartIdx s} {D : Core p Y} {W : Charge D}

def budget (u : ℕ) := max (2*(u+1)) 6

lemma budget_pos (u : ℕ) : 0 < budget u := lt_of_lt_of_le (by decide : 0 < 6) (le_max_right _ _)

namespace Controls

variable (H : Controls D W u L R)
include H

lemma table_orthogonal (x : Tuning s)
    (ho : ∀ i l : Stage s, l.val % modulus j = i.val % modulus j →
      Q p (assembled D.τ R (modulus j) x i) (assembled D.τ R (modulus j) x l) =
        target p R D.τ i l)
    {γ : Y} {ζ : Words u s} (hγ : γ ∈ D.good) (hz : (schedule u s).ordinary j ζ)
    (i l : Stage s) :
    mixed p (fun t ↦ row (table W u R j x i t) (γ,ζ))
      (fun t ↦ row (table W u R j x l t) (γ,ζ)) (R^i.val) (R^l.val) =
      if i = l then (R^p)^i.val * value D else 0 := by
  rw [table_mixed]
  by_cases he : residue j i = residue j l
  · have hr : l.val % modulus j = i.val % modulus j := congrArg Fin.val he.symm
    rw [ite_eq_left he,channel_ortho W H.p_pos H.R_pos x hγ hz,ho i l hr,target]
    split
    · subst l; rfl
    · rfl
  · have hne : i ≠ l := fun h ↦ he (congrArg (residue j) h)
    simp [he,hne]

lemma table_histogram (x : Tuning s) (hx : ∀ w, Small p (x w)) (j : ChartIdx s)
    (w : Stage s → ℝ) (hw : ∀ i, w i = 0 ∨ |w i| = ((R^p)^i.val)⁻¹) :
    (∑ t, let m := ∑ i, w i • dilate (R ^ i.val) (row (table W u R j x i t) 0)
          Q p m m) ≤ 0 := by
  have hstage := stageConstant_pos H.p_pos H.radius
  have haux := W.constant_pos H.p_pos
  refine histogram_nonpos H.scale ?_ (H.histogram_margin (Fintype.card (Upper j)))
    (fun i t ↦ row (table W u R j x i t) 0) ?_ ?_ w hw
  · positivity
  · intro i
    change energy p (table W u R j x i) 0 0 ≤ _
    rw [table_energy]
    exact H.channel_zero hx j i
  · intro i l a b ha hab
    rw [table_mixed]
    split
    · exact H.channel_mixed hx j i l ha hab
    · rw [abs_zero]
      have hb := ha.trans_le hab
      positivity

/-- Construct scalar charts from the prescribed tuning in each modulus. -/
def charts (J : Controls D W u L R) (x : ChartIdx s → Tuning s)
    (hx : ∀ j w, Small p (x j w))
    (ho : ∀ j (i l : Stage s), l.val % modulus j = i.val % modulus j →
      Q p (assembled D.τ R (modulus j) (x j) i) (assembled D.τ R (modulus j) (x j) l) =
        target p R D.τ i l) :
    Charts p (value D) R (budget u) s D.good (Words u s) where
  toSchedule := schedule u s
  width := Selector.width
  aux := slot
  table j := table W u R j (x j)
  size := (size_words u s).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _)))
  cost := by
    simp only [chart_cost]
    exact (total_cost u s).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  uniqueChart := ordinary_unique
  supported j := table_support W R j (x j)
  auxiliary j := table_auxiliary W u R j (x j)
  orthogonal j _ _ := J.table_orthogonal (x j) (ho j)
  irregular_nonpos j i ζ hz := by
    simp only [table_energy]
    exact J.channel_irregular (hx j) hz i
  failed_nonpos j i ζ hz hf := by
    simp only [table_energy]
    exact J.channel_failed (hx j) hz hf i
  core_zero j i ζ hz := by
    rw [table_energy]
    exact J.channel_mean (hx j) hz i
  histogram j := J.table_histogram (x j) (hx j) j

end Controls
end Equilateral.Higher.Selector
