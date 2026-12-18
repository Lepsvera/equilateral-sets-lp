import Equilateral.HigherScales

/-!
# The system of stage equations

Fix a residue modulus `c`. Each row contains a principal packet and one
zero-at-origin contact for every earlier stage in its residue class.
All equations are imposed together. The diagonal variables move only the
principal packets.
-/

noncomputable section
open Finset
namespace Equilateral.Higher.StageRows

variable {p R C a d : ℝ} {τ : Atom} {n c : ℕ}

abbrev Params (n : ℕ) := Fin n × Fin n → ℝ

def prior (c : ℕ) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j ↦ j < i ∧ j.val % c = i.val % c

@[simp] lemma mem_prior {i j : Fin n} : j ∈ prior c i ↔ j < i ∧ j.val % c = i.val % c := by
  simp [prior]

def part (τ : Atom) (R : ℝ) (c : ℕ) (i j : Fin n) (x : ℝ) : Atom :=
  if j = i then atScale τ R j.val x
  else if j ∈ prior c i then atScale τ R j.val x - atScale τ R j.val 0
  else 0

def assembled (τ : Atom) (R : ℝ) (c : ℕ) (x : Params n) (i : Fin n) : Atom :=
  ∑ j, part τ R c i j (x (i,j))

lemma assembled_eq (τ : Atom) (R : ℝ) (c : ℕ) (x : Params n) (i : Fin n) :
    assembled τ R c x i = atScale τ R i.val (x (i,i)) +
      ∑ j ∈ prior c i, (atScale τ R j.val (x (i,j)) - atScale τ R j.val 0) := by
  rw [assembled, ← add_sum_erase _ _ (mem_univ i)]
  have h : prior c i = (univ.erase i).filter (fun j ↦ j ∈ prior c i) := by
    ext j
    simp only [mem_prior, mem_filter, mem_erase, mem_univ, and_true]
    exact ⟨fun h ↦ ⟨h.1.ne,h⟩, fun h ↦ h.2⟩
  congr 1
  · simp [part]
  · conv_rhs => rw [h,sum_filter]
    exact sum_congr rfl fun j hj ↦ by rw [part,ite_eq_right (mem_erase.mp hj).1]

@[simp] lemma part_self (τ : Atom) (R : ℝ) (c : ℕ) (i : Fin n) (x : ℝ) :
    part τ R c i i x = atScale τ R i.val x := by simp [part]

lemma part_later {i j : Fin n} (h : i < j) (t : ℝ) :
    part τ R c i j t = 0 := by simp [part,h.ne',h.not_gt]

private lemma part_bound (F : Atom →ₗ[ℝ] ℝ) (i j : Fin n) (c : ℕ) {x A : ℝ}
    (h : |F (atScale τ R j.val x)| ≤ A) (h₀ : |F (atScale τ R j.val 0)| ≤ A) :
    |F (part τ R c i j x)| ≤ 2 * A := by
  have hA := (abs_nonneg _).trans h
  unfold part
  split_ifs
  · linarith
  · rw [map_sub]
    exact (abs_sub _ _).trans ((add_le_add h h₀).trans_eq (two_mul _).symm)
  · rw [map_zero,abs_zero]; linarith

/-- This constant is independent of all stage indices and the stage count. -/
def errorConstant (p C : ℝ) := 4 * (2 * C * 4 ^ (⌊p⌋₊+1))

lemma errorConstant_pos (p : ℝ) (hC : 0 < C) : 0 < errorConstant p C := by
  unfold errorConstant; positivity

lemma part_pair (hp : 1 ≤ p) (hC : 0 < C)
    (h : ∀ t : ℝ, 0 < t → t ≤ 4 → |profile p τ t| ≤ C * t ^ (⌊p⌋₊+1))
    (hR : 1 ≤ R) {x y : ℝ} (hx : Small p x) (hy : Small p y) (i j k l : Fin n) (c : ℕ) :
    |Q p (part τ R c i j x) (part τ R c k l y)| ≤
    errorConstant p C * (R^p)^k.val * ratio p R ^ Nat.dist j.val l.val *
      ratio p R ^ Nat.dist l.val k.val := by
  have hR' : 0 < R := by linarith
  have hρ := ratio_pos p hR'
  have hA := errorConstant_pos p hC
  rcases le_or_gt l k with hl|hl
  case inr =>
    rw [part_later hl,map_zero,abs_zero]
    positivity
  let A := (2 * C * 4 ^ (⌊p⌋₊+1)) * (R^p)^l.val * ratio p R ^ Nat.dist j.val l.val
  have hs {t : ℝ} (ht : Small p t) :
      |Q p (part τ R c i j x) (atScale τ R l.val t)| ≤ 2 * A :=
    part_bound ((Q p).flip (atScale τ R l.val t)) i j c
      (scales_pair hp hC h hR hx ht _ _) (scales_pair hp hC h hR (Small.zero _) ht _ _)
  have hu := part_bound (Q p (part τ R c i j x)) k l c (hs hy) (hs (Small.zero p))
  refine hu.trans ?_
  have h₁ := earlier_weight hp hR hl
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ errorConstant p C * ratio p R ^ Nat.dist j.val l.val by positivity)
  unfold A
  unfold errorConstant at *
  linarith

lemma remainder (hp : 1 ≤ p) (hC : 0 < C)
    (h : ∀ t : ℝ, 0 < t → t ≤ 4 → |profile p τ t| ≤ C * t ^ (⌊p⌋₊+1))
    (hR : 1 ≤ R) (hz : ratio p R ≤ 1/2)
    (x : Params n) (hx : ∀ w, Small p (x w)) (i k : Fin n) (c : ℕ) :
    |Q p (assembled τ R c x i) (assembled τ R c x k) -
       Q p (part τ R c i k (x (i,k))) (part τ R c k k (x (k,k)))| ≤
      16 * (errorConstant p C * (R^p)^k.val) * ratio p R := by
  have hA := errorConstant_pos p hC
  have hpR : 0 < R^p := Real.rpow_pos_of_pos (by linarith) _
  rw [assembled,assembled,Q_sum_left]
  simp only [map_sum]
  exact double_remainder k (ratio_pos p (by linarith)).le hz (by positivity)
    (fun j l ↦ Q p (part τ R c i j (x (i,j))) (part τ R c k l (x (k,l))))
    (fun j l ↦ part_pair hp hC h hR (hx _) (hx _) i j k l c)

def target (p R : ℝ) (τ : Atom) (i k : Fin n) : ℝ :=
  if i = k then (R^p)^k.val * Q p τ τ else 0

lemma principal (hR : 0 < R) (p : ℝ) (τ : Atom) (x : Params n) (i k : Fin n) (c : ℕ)
    (hle : k ≤ i) (hc : k.val % c = i.val % c) (hpos : 0 < 1 + x (k,k)) :
    Q p (part τ R c i k (x (i,k))) (part τ R c k k (x (k,k))) - target p R τ i k =
      (R^p)^k.val * (if i = k then selfChange p τ (x (i,k))
         else contact p τ (x (i,k)) (x (k,k))) := by
  rcases hle.eq_or_lt with rfl|hki
  · simp only [part_self,atScale,target,ite_true,selfChange]
    rw [Q_dilate_pos p (mul_pos (pow_pos hR _) hpos),Real.mul_rpow (by positivity)
      hpos.le,pow_rpow hR]
    ring
  · have hm : k ∈ prior c i := mem_prior.mpr ⟨hki,hc⟩
    rw [part,ite_eq_right hki.ne,ite_eq_left hm,part_self,target,ite_eq_right hki.ne',
      sub_zero,ite_eq_right hki.ne',contact, ← pow_rpow hR, ← Q_dilate_pos p (pow_pos hR _),
      map_sub (dilate (R^k.val)),dilate_dilate,dilate_dilate,atScale_zero]
    rfl

/-- The kernel is continuous under arbitrary real dilations, even when two
positions coincide. -/
lemma continuous_q {X : Type} [TopologicalSpace X] (hp : 0 < p) (μ ν : Atom)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ Q p (dilate (f x) μ) (dilate (g x) ν)) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp; exact continuous_const
  | add μ μ' h h' =>
    simp only [map_add,LinearMap.add_apply]
    exact h.add h'
  | single u a =>
    induction ν using Finsupp.induction_linear with
    | zero => simp; exact continuous_const
    | add ν ν' h h' =>
      simp only [map_add]
      exact h.add h'
    | single v b =>
      simp only [dilate,Finsupp.linearCombination_single,map_smul,smul_eq_mul,
        LinearMap.smul_apply,Q_dirac_dirac]
      fun_prop (disch := exact Or.inr hp.le)

lemma continuous_part (hp : 0 < p) (R : ℝ) (τ : Atom) (i j k l : Fin n) (c : ℕ) :
    Continuous (fun x : Params n ↦
      Q p (part τ R c i j (x (i,j))) (part τ R c k l (x (k,l)))) := by
  unfold part atScale
  split_ifs <;> (try simp only [map_sub,LinearMap.sub_apply,map_zero,LinearMap.zero_apply]) <;>
    repeat' first | exact continuous_const
                  | exact continuous_q hp τ τ (by fun_prop) (by fun_prop)
                  | apply Continuous.sub

lemma continuous_assembled (hp : 0 < p) (R : ℝ) (τ : Atom) (i k : Fin n) (c : ℕ) :
    Continuous (fun x : Params n ↦
      Q p (assembled τ R c x i) (assembled τ R c x k)) := by
  simp only [assembled,map_sum,LinearMap.sum_apply]
  exact continuous_finsetSum _ (fun j _ ↦ continuous_finsetSum _ (fun l _ ↦
    continuous_part hp R τ i l k j c))

end Equilateral.Higher.StageRows
