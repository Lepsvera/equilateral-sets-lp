import Equilateral.HigherMerge
import Equilateral.HigherLine
import Equilateral.HigherCoreData
import Equilateral.HigherDipole

/-!
# An auxiliary channel for a failed selector test

The two-character table has even rows at zero and the regular word A+B,
and odd rows at A and B. A sign depending on the free physical word
preserves the former rows and spreads the latter over the entire axis.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector

variable {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
  {s u : ℕ} {p : ℝ} {j : ChartIdx s}

omit [Module (ZMod 2) Y] [Fintype Y] in
def evenPart (A B : Y) (a : ℝ) (γ : Y) : Atom :=
  (if γ = 0 then evenAtom a else 0) + (if γ = A+B then evenAtom a else 0)

omit [Module (ZMod 2) Y] [Fintype Y] in
def oddPart (A B : Y) (a : ℝ) (γ : Y) : Atom :=
  (if γ = A then oddAtom a else 0) + (if γ = B then oddAtom a else 0)

omit [Module (ZMod 2) Y] [Fintype Y] in
lemma even_change (A B : Y) (a : ℝ) (γ : Y) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    dilate (a * δ) (evenPart A B 1 γ) = evenPart A B a γ := by
  have he : dilate (a * δ) (evenAtom 1) = evenAtom a := by
    rcases hδ with rfl|rfl <;> simp [evenAtom,add_comm]
  unfold evenPart
  split_ifs <;> simp [he]

omit [Module (ZMod 2) Y] [Fintype Y] [AddCommGroup Y] in
lemma odd_change (A B : Y) (a : ℝ) (γ : Y) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    dilate (a * δ) (oddPart A B 1 γ) = δ • oddPart A B a γ := by
  have he : dilate (a * δ) (oddAtom 1) = δ • oddAtom a := by
    rcases hδ with rfl|rfl <;> simp [oddAtom,neg_smul]
    module
  unfold oddPart
  split_ifs <;> simp [he,smul_add]

lemma row_split (A B : Y) (a : ℝ) (γ : Y) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    row (fun v ↦ (a*δ) * ((chi A v + chi B v)/2)) γ =
      (2:ℝ)⁻¹ • (evenPart A B a γ + δ • oddPart A B a γ) := by
  have ht : row (fun v ↦ (chi A v + chi B v)/2) γ =
      (2:ℝ)⁻¹ • (evenPart A B 1 γ + oddPart A B 1 γ) := by
    rw [row_two_character]
    simp [evenPart,oddPart,smul_add,smul_ite]
  rw [row_scaled,ht,map_smul,map_add,even_change A B a γ hδ,odd_change A B a γ hδ]

def lineTable (p : ℝ) (A B : Y) (a : ℝ) (k : Upper j) (z : Keys u s)
    (v : Label Y) : ℝ :=
  if onLine k z then
    ((2 / q u k.val)^2)^p⁻¹ * ((a*bend (z k.val)) * ((chi A v + chi B v)/2))
  else 0

def auxTable (u : ℕ) (p : ℝ) (A B : Y) (a : ℝ) (k : Upper j) :
    Label (Y × Words u s) → ℝ :=
  encode p j (lineTable p A B a k)

def response (k : Upper j) (ζ : Words u s) (E O : Atom) : Atom :=
  (if ζ k.val = 0 then E else 0) + (wave u k.val ζ / q u k.val) • O

lemma row_line (p : ℝ) (A B : Y) (a : ℝ) (k : Upper j) (z : Keys u s) (γ : Y) :
    row (lineTable p A B a k z) γ =
      dilate (((2 / q u k.val)^2)^p⁻¹)
        ((2:ℝ)⁻¹ • ((if onLine k z then (1:ℝ) else 0) • evenPart A B a γ +
          (if onLine k z then bend (z k.val) else 0) • oddPart A B a γ)) := by
  unfold lineTable
  by_cases hz : onLine k z
  · simp only [ite_eq_left hz,one_smul]
    rw [row_scaled,row_split A B a γ (bend_sign (z k.val))]
  · simp [hz,row_nil]

private lemma response_sum (k : Upper j) (ζ : Words u s) (E O : Atom) :
    (∑ z, chi ζ (piLabel (Axis u) z) •
      ((if onLine k z then (1:ℝ) else 0) • E +
       (if onLine k z then bend (z k.val) else 0) • O)) =
      (denominator u j * q u k.val) •
        (if ζ ∈ (schedule u s).support j then response k ζ E O else 0) := by
  simp only [smul_add,smul_smul,sum_add_distrib,← sum_smul,wave_even,wave_odd]
  by_cases hz : ζ ∈ (schedule u s).support j
  · rw [ite_eq_left hz,ite_eq_left hz,ite_eq_left hz,response,smul_add,smul_smul]
    have hq := q_pos u k.val
    rw [show denominator u j * q u k.val * (wave u k.val ζ / q u k.val) =
        denominator u j * wave u k.val ζ by field_simp]
    split <;> simp
  · simp [hz]

lemma row_aux (p : ℝ) (A B : Y) (a : ℝ) (k : Upper j) (γ : Y) (ζ : Words u s) :
    row (auxTable u p A B a k) (γ,ζ) =
      adjust p (chartSize u j) (adjust p (2 / q u k.val)
        (if ζ ∈ (schedule u s).support j then
          response k ζ (evenPart A B a γ) (oddPart A B a γ) else 0)) := by
  unfold auxTable
  apply row_encode
  simp only [row_line,← map_smul,← map_sum]
  simp_rw [smul_comm (chi ζ _) ((2:ℝ)⁻¹)]
  rw [← smul_sum,response_sum,adjust,LinearMap.smul_apply,
    smul_smul,map_smul,map_smul,smul_smul,inv_div]
  congr 1
  ring

end Equilateral.Higher.Selector

end

/-!
## Diagonal and mixed estimates on an auxiliary channel

We normalize the even dipole to cancel the whole regular budget when
its selector test fails. The two odd dipoles cost an inverse word size
on every selector.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector

variable {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
  {s u : ℕ} {p : ℝ} {j : ChartIdx s} (D : Core p Y)

def payment (D : Core p Y) := 2 * (D.good.card : ℝ) * Q p D.τ D.τ

lemma payment_pos : 0 < payment D := by
  have hn : 0 < (D.good.card : ℝ) := by exact_mod_cast card_pos.mpr D.toSeed.good_nonempty
  exact mul_pos (by positivity) D.toSeed.energy_pos

structure Charge (D : Core p Y) where
  a : ℝ
  pos : 0 < a
  even : Q p (evenAtom a) (evenAtom a) = - payment D
  odd : Q p (oddAtom a) (oddAtom a) ≤ 2 * payment D

lemma exists_charge (hp : 4 < p) : Nonempty (Charge D) := by
  have hp' : 0 < p := by linarith
  have ht := payment_pos D
  have hpow : (16:ℝ) ≤ 2 ^ p := by
    calc
      _ = (2:ℝ) ^ (4:ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.le
  have hc : 0 < (2:ℝ) ^ p / 2 - 2 := by linarith
  let a := (payment D / (2 ^ p / 2 - 2)) ^ p⁻¹
  have ha : 0 < a := by unfold a; positivity
  have he : (2 ^ p / 2 - 2) * |a| ^ p = payment D := by
    rw [abs_of_pos ha]
    unfold a
    rw [Real.rpow_inv_rpow (by positivity) hp'.ne',mul_div_cancel₀ _ hc.ne']
  refine ⟨⟨a,ha,?_,?_⟩⟩
  · rw [Q_evenAtom hp']; linarith
  · rw [Q_oddAtom hp',← he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma core_distinct : D.A ≠ D.B := by
  intro h
  apply D.toSeed.AB_ne
  rw [h]
  calc
    _ = ((1:ZMod 2)+1) • D.B := by rw [add_smul,one_smul]
    _ = 0 := by rw [show (1:ZMod 2) + 1 = 0 by decide,zero_smul]

lemma even_regular {γ : Y} (hγ : γ ∈ D.good) (a : ℝ) :
    evenPart D.A D.B a γ = if γ = D.A+D.B then evenAtom a else 0 := by
  have h : γ ≠ 0 := fun he ↦ D.zero_not_mem (he ▸ hγ)
  simp [evenPart,h]

lemma odd_regular {γ : Y} (hγ : γ ∈ D.good) (a : ℝ) : oddPart D.A D.B a γ = 0 := by
  have ha : γ ≠ D.A := fun he ↦ (mem_irregular.mp D.irrA).2 (he ▸ hγ)
  have hb : γ ≠ D.B := fun he ↦ (mem_irregular.mp D.irrB).2 (he ▸ hγ)
  simp [oddPart,ha,hb]

lemma aux_unsupported (a : ℝ) (k : Upper j) (γ : Y) {ζ : Words u s}
    (hz : ζ ∉ (schedule u s).support j) :
    row (auxTable u p D.A D.B a k) (γ,ζ) = 0 := by simp [row_aux,hz]

lemma aux_regular_off (a : ℝ) (k : Upper j) {γ : Y} (hγ : γ ∈ D.good)
    {ζ : Words u s} (hk : ζ k.val ≠ 0) :
    row (auxTable u p D.A D.B a k) (γ,ζ) = 0 := by
  simp [row_aux,response,odd_regular D hγ,hk]

lemma aux_energy (hp : 0 < p) (a : ℝ) (k : Upper j) (γ : Y) {ζ : Words u s}
    (hz : ζ ∈ (schedule u s).support j) :
    gram p (auxTable u p D.A D.B a k) (γ,ζ) (γ,ζ) =
      let m := response k ζ (evenPart D.A D.B a γ) (oddPart D.A D.B a γ)
      Q p m m := by
  have hq := q_pos u k.val
  rw [gram,row_aux,ite_eq_left hz,adjust_Q hp (chartSize_pos u j),
      adjust_Q hp (by positivity)]

variable (W : Charge D)

lemma aux_regular_sum (hp : 0 < p) (k : Upper j) {ζ : Words u s}
    (hz : ζ ∈ (schedule u s).support j) :
    (∑ γ ∈ D.good, gram p (auxTable u p D.A D.B W.a k) (γ,ζ) (γ,ζ)) =
      if ζ k.val = 0 then -payment D else 0 := by
  rw [sum_eq_single_of_mem _ D.regAB]
  · rw [aux_energy D hp _ _ _ hz]
    simp only [response,even_regular D D.regAB,odd_regular D D.regAB,ite_true,
      smul_zero,add_zero]
    split <;> simp [W.even]
  · intro γ hγ hne
    rw [aux_energy D hp _ _ _ hz]
    simp [response,even_regular D hγ,odd_regular D hγ,hne]

lemma aux_irregular_sum (hp : 0 < p) (k : Upper j) {ζ : Words u s}
    (hz : ζ ∈ (schedule u s).support j) :
    (∑ γ ∈ irregular D.good, gram p (auxTable u p D.A D.B W.a k) (γ,ζ) (γ,ζ)) ≤
      (4 * payment D) * (q u k.val)⁻¹ := by
  let c := wave u k.val ζ / q u k.val
  let T := Q p (oddAtom W.a) (oddAtom W.a)
  have hq := q_pos u k.val
  have hc : c*c = (q u k.val)⁻¹ := by
    unfold c
    rw [← sq,div_pow,wave_sq]; field_simp
  have he (γ : Y) (hγ : γ ∈ irregular D.good) :
      gram p (auxTable u p D.A D.B W.a k) (γ,ζ) (γ,ζ) =
        (if γ = D.A then (q u k.val)⁻¹ * T else 0) +
        (if γ = D.B then (q u k.val)⁻¹ * T else 0) := by
    have hγ' := mem_irregular.mp hγ
    have hn : γ ≠ D.A+D.B := fun he ↦ hγ'.2 (he.symm ▸ D.regAB)
    rw [aux_energy D hp _ _ _ hz]
    have hv : Q p (c • oddAtom W.a) (c • oddAtom W.a) = (q u k.val)⁻¹ * T := by
      rw [Q_smul_left,map_smul,smul_eq_mul,← mul_assoc,hc]
    simp only [response,evenPart,hγ'.1,hn,ite_false,add_zero,ite_self,zero_add]
    by_cases hA : γ = D.A
    · have hB : γ ≠ D.B := fun h ↦ core_distinct D (hA.symm.trans h)
      simpa only [oddPart,hA,core_distinct D,ite_true,ite_false,add_zero] using hv
    · by_cases hB : γ = D.B
      · simpa only [oddPart,hB,(core_distinct D).symm,ite_true,ite_false,zero_add] using hv
      · simp [oddPart,hA,hB]
  rw [sum_congr rfl he,sum_add_distrib]
  simp only [sum_ite_eq',D.irrA,D.irrB,ite_true]
  have hu : T ≤ 2 * payment D := W.odd
  linarith [mul_le_mul_of_nonneg_left hu (inv_pos.mpr hq).le]

lemma aux_histogram (k : Upper j) (ζ : Words u s) :
    row (auxTable u p D.A D.B W.a k) (0,ζ) =
      adjust p (chartSize u j) (adjust p (2 / q u k.val)
        (if ζ ∈ (schedule u s).support j then
          if ζ k.val = 0 then evenAtom W.a else 0 else 0)) := by
  simp [row_aux,response,evenPart,oddPart,D.toSeed.AB_ne.symm,D.toSeed.A_ne.symm,
    D.toSeed.B_ne.symm]

lemma aux_mean (hp : 0 < p) (k : Upper j) {ζ : Words u s}
    (hz : ζ ∈ (schedule u s).support j) :
    gram p (auxTable u p D.A D.B W.a k) (0,ζ) (0,ζ) =
      if ζ k.val = 0 then -payment D else 0 := by
  have hq := q_pos u k.val
  rw [gram,aux_histogram D W,ite_eq_left hz,adjust_Q hp (chartSize_pos u j),
      adjust_Q hp (by positivity)]
  split <;> simp [W.even]

def Charge.constant {D : Core p Y} (W : Charge D) := dipoleConstant p W.a * W.a * W.a

lemma aux_mixed (hp : 2 ≤ p) (k : Upper j) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (u : ℕ) :
    |Q p (dilate a (row (auxTable u p D.A D.B W.a k) 0))
      (dilate b (row (auxTable u p D.A D.B W.a k) 0))| ≤ W.constant * a * b^(p-1) := by
  have hp' : 0 < p := by linarith
  have hq := q_pos u k.val
  have h : Major W.a W.a (evenAtom W.a) := by
    have he : |W.a| = W.a := abs_of_pos W.pos
    refine (((Major.single he.le).add (Major.single (show |-W.a| ≤ W.a by
      rw [abs_neg,he]))).smul (2:ℝ)⁻¹).mono ?_
    rw [abs_neg,he,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    linarith
  change |Q p (dilate a (row _ (0,0))) (dilate b (row _ (0,0)))| ≤ _
  rw [aux_histogram D W]
  simp only [Submodule.zero_mem,Pi.zero_apply,ite_true,adjust_dilate]
  rw [adjust_Q hp' (chartSize_pos u j),adjust_Q hp' (by positivity)]
  exact h.mixed hp W.pos W.pos.le h ha hab

end Equilateral.Higher.Selector
