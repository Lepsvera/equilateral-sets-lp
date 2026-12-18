import Equilateral.LowerFast

/-!
# A pair of sparse channels on an ordered pair of residues

One copy has positive signs at both ends. The other has opposite signs.
Varying the two radii at the upper end in opposite directions gives a
signed mixed pairing. Equal endpoints are harmless zero-weight channels.
-/
noncomputable section
open scoped Classical
open Finset
open Set (Icc)
namespace Equilateral.Lower.Plan
open Stage

variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

def allowance (v : Fin J) : ℝ := P.ε * frac b v ^ 4

theorem allowance_pos (v : Fin J) : 0 < P.allowance v :=
  mul_pos P.εpos (pow_pos (frac_pos b v) _)

theorem allowance_le (v : Fin J) : P.allowance v ≤ P.ε * frac b v :=
  mul_le_mul_of_nonneg_left (pow_le_of_le_one (frac_pos b v).le (frac_le b v) (by decide)) P.εpos.le

theorem sum_allowance : ∑ v, P.allowance v ≤ P.ε := by
  refine (sum_le_sum (fun v _ ↦ P.allowance_le v)).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right P.εpos.le (sum_frac P.B.hb)

variable {v : Fin J} {i k : Stage J b}

def edgeLabel (r s : Res b v) (o : Bool) : Label (Stage J b) :=
  if o then 0 else if h : r ≠ s then (separate_sign h).choose else 0

@[simp] theorem edgeLabel_true (r s : Res b v) : edgeLabel r s true = 0 := rfl

theorem edgeLabel_false (h : res v i ≠ res v k) :
    chi i (edgeLabel (res v i) (res v k) false) *
      chi k (edgeLabel (res v i) (res v k) false) = -1 := by
  simp only [edgeLabel, Bool.false_eq_true, ite_false, dite_eq_left h]
  exact (separate_sign h).choose_spec i k rfl rfl

/-- A contact variable is activated only at the larger of its two stages. -/
def control (x : P.Cube) (β : P.Word) (v : Fin J) (i k : Stage J b) : ℝ :=
  if P.n k < P.n i then x (i,k,P.clip (v.val+1) β,some v) else 0

theorem control_mem {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (v : Fin J) (i k : Stage J b) :
    P.control x β v i k ∈ Icc (-1 : ℝ) 1 := by
  unfold control
  split
  · exact P.mem_box hx _
  · exact ⟨by norm_num,by norm_num⟩

def edgeRadius (x : P.Cube) (β : P.Word) (v : Fin J) (r s : Res b v) (o : Bool)
    (i : Stage J b) : ℝ :=
  if res v i = r then
    let a := P.control x β v i (setRes v i s)
    2 + if o then a else -a
  else if res v i = s then 2 else 0

theorem edgeRadius_mem {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (v : Fin J)
    (r s : Res b v) (o : Bool) (i : Stage J b) :
    P.edgeRadius x β v r s o i = 0 ∨ P.edgeRadius x β v r s o i ∈ Icc (1 : ℝ) 4 := by
  unfold edgeRadius
  split
  · right
    obtain ⟨h₁,h₂⟩ := P.control_mem hx β v i (setRes v i s)
    cases o <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith
  · split
    · exact .inr ⟨by norm_num, by norm_num⟩
    · exact .inl rfl

theorem edgeRadius_cont (β : P.Word) (v : Fin J) (r s : Res b v) (o : Bool)
    (i : Stage J b) : Continuous (fun x ↦ P.edgeRadius x β v r s o i) := by
  unfold edgeRadius control
  split <;> split <;> first | fun_prop | split <;> fun_prop

theorem edgeRadius_clip (x : P.Cube) (β : P.Word) (v : Fin J) (r s : Res b v)
    (o : Bool) (i : Stage J b) {n : ℕ} (hn : v.val < n) :
    P.edgeRadius x (P.clip n β) v r s o i = P.edgeRadius x β v r s o i := by
  simp only [edgeRadius, control, P.clip_clip β hn]

variable [NeZero J]

def edgeWeight (v : Fin J) (r s : Res b v) : ℝ :=
  P.allowance v * (if r = s then 0 else frac b (pairLevel v r s)^2)

@[simp] theorem edgeWeight_self (v : Fin J) (r : Res b v) : P.edgeWeight v r r = 0 := by
  simp [edgeWeight]

theorem edgeWeight_comm (v : Fin J) (r s : Res b v) : P.edgeWeight v r s = P.edgeWeight v s r := by
  unfold edgeWeight
  rw [pairLevel_comm v r s]
  simp only [eq_comm (a := r)]

theorem edgeWeight_nonneg (v : Fin J) (r s : Res b v) : 0 ≤ P.edgeWeight v r s := by
  unfold edgeWeight
  apply mul_nonneg (P.allowance_pos _).le
  split <;> positivity

theorem edgeWeight_le (v : Fin J) (r s : Res b v) : P.edgeWeight v r s ≤ P.allowance v := by
  unfold edgeWeight
  apply mul_le_of_le_one_right (P.allowance_pos _).le
  split
  · exact zero_le_one
  · exact pow_le_one₀ (frac_pos _ _).le (frac_le _ _)

theorem sum_edgeWeight (v : Fin J) (r : Res b v) :
    ∑ s, P.edgeWeight v r s ≤ P.allowance v := by
  simp only [edgeWeight, ← mul_sum]
  exact mul_le_of_le_one_right (P.allowance_pos _).le (sum_pairLevel_le P.B.hb _ _)

/-- One of the two signed pairings on an ordered edge. -/
def edge (x : P.Cube) (β : P.Word) (v : Fin J) (r s : Res b v) (o : Bool)
    (i k : Stage J b) : ℝ :=
  P.edgeWeight v r s * (chi i (edgeLabel r s o) * chi k (edgeLabel r s o)) *
    fast p (P.Hhigh i v^P.L / P.Hhigh k v^P.L)
      (P.edgeRadius x β v r s o k) (P.edgeRadius x β v r s o i)

def band (x : P.Cube) (β : P.Word) (v : Fin J) (i k : Stage J b) : ℝ :=
  ∑ r : Res b v, ∑ s : Res b v, ∑ o : Bool, P.edge x β v r s o i k

theorem band_cont (β : P.Word) (v : Fin J) (i k : Stage J b) :
    Continuous (fun x ↦ P.band x β v i k) := by
  apply continuous_finsetSum
  intro r _
  apply continuous_finsetSum
  intro s _
  apply continuous_finsetSum
  intro o _
  exact continuous_const.mul (continuous_fast P.ppos _ (P.edgeRadius_cont _ _ _ _ _ _)
    (P.edgeRadius_cont _ _ _ _ _ _))

theorem band_clip (x : P.Cube) (β : P.Word) (v : Fin J) (i k : Stage J b)
    {n : ℕ} (hn : v.val < n) :
    P.band x (P.clip n β) v i k = P.band x β v i k := by
  simp only [band, edge, P.edgeRadius_clip x β _ _ _ _ _ hn]

end Equilateral.Lower.Plan
