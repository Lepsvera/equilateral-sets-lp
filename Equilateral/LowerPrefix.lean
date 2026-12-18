import Equilateral.LowerWord

/-!
# The product transform on a prefix

Adjoining a band factors every sign into its old prefix sign and a single
letter sign. This proves orthogonality for every prefix, including the empty
one, without requiring a choice of coordinates on the tag fields.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan

variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

/-- Zero-padded physical prefixes of length `n`. -/
abbrev Pref (n : ℕ) := {t : P.Word // ∀ j : Fin J, n ≤ j.val → t j = 0}

def sub (n : ℕ) (t : P.Word) : P.Pref n :=
  ⟨P.cut n t, fun _ hj => P.cut_ge t hj⟩

theorem cut_pref {n : ℕ} (z : P.Pref n) : P.cut n z.val = z.val := by
  funext j
  rcases lt_or_ge j.val n with hj|hj
  · exact P.cut_lt _ hj
  · rw [P.cut_ge _ hj, z.property j hj]

@[simp] theorem sub_pref {n : ℕ} (z : P.Pref n) : P.sub n z.val = z :=
  Subtype.ext (P.cut_pref z)

theorem pref_zero (z : P.Pref 0) : z.val = 0 := (P.cut_pref z).symm.trans (P.cut_zero _)

abbrev emptyPref : Unique (P.Pref 0) :=
  ⟨⟨P.sub 0 0⟩, fun z => Subtype.ext ((P.pref_zero z).trans (P.pref_zero _).symm)⟩

def fullPref : P.Pref J ≃ P.Word :=
  ⟨Subtype.val, P.sub J, P.sub_pref, P.cut_top⟩

theorem upd_lt (j : Fin J) (z : P.Pref j.val) (y : (P.S.A j).S) :
    P.cut j.val (Function.update z.val j y) = z.val := by
  conv_rhs => rw [← P.cut_pref z]
  apply P.cut_eq_iff.mpr
  intro k hk
  rw [Function.update_of_ne (ne_of_lt (show k < j from hk))]

def extend (j : Fin J) (z : P.Pref j.val) (y : (P.S.A j).S) : P.Pref (j.val+1) :=
  ⟨Function.update z.val j y, fun k hk => by
    rw [Function.update_of_ne (ne_of_gt (show j < k from hk))]
    exact z.property k (by omega)⟩

@[simp] theorem extend_apply (j : Fin J) (z : P.Pref j.val) (y : (P.S.A j).S) :
    (P.extend j z y).val j = y := Function.update_self j _ _

theorem extend_ne (j : Fin J) (z : P.Pref j.val) (y : (P.S.A j).S)
    {k : Fin J} (hk : k ≠ j) : (P.extend j z y).val k = z.val k :=
  Function.update_of_ne hk _ _

@[simp] theorem sub_extend (j : Fin J) (z : P.Pref j.val) (y : (P.S.A j).S) :
    P.sub j.val (P.extend j z y).val = z :=
  Subtype.ext (P.upd_lt j z y)

theorem extend_zero (j : Fin J) (z : P.Pref j.val) :
    (P.extend j z 0).val = z.val := by
  funext k
  rcases eq_or_ne k j with rfl | hk
  · exact (P.extend_apply _ _ _).trans (z.property _ le_rfl).symm
  · exact P.extend_ne _ _ _ hk

/-- The obvious bijection separating off the newest letter. -/
def splitPref (j : Fin J) : P.Pref j.val × (P.S.A j).S ≃ P.Pref (j.val+1) where
  toFun z := P.extend j z.1 z.2
  invFun z := (P.sub j.val z.val, z.val j)
  left_inv z := by simp
  right_inv z := by
    apply Subtype.ext
    funext k
    rcases lt_trichotomy k j with hk|rfl|hk
    · rw [P.extend_ne _ _ _ hk.ne]
      exact P.cut_lt _ hk
    · exact P.extend_apply _ _ _
    · rw [P.extend_ne _ _ _ hk.ne']
      exact (P.cut_ge _ hk.le).trans (z.property _ hk).symm

def W (β z : P.Word) := ∏ k, (P.S.A k).w (β k) (z k)

@[simp] theorem W_zero (β : P.Word) : P.W β 0 = 1 := by
  simp [W, Alphabet.w_zero]

@[simp] theorem W_abs (β z : P.Word) : |P.W β z| = 1 := by
  rw [W, Finset.abs_prod]
  simp [Alphabet.w_unit]

theorem W_extend (β : P.Word) (j : Fin J) (z : P.Pref j.val) (y : (P.S.A j).S) :
    P.W β (P.extend j z y).val = P.W β z.val * (P.S.A j).w (β j) y := by
  unfold W
  rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _
    (fun k => (P.S.A k).w (β k) (z.val k)) (mem_univ j), z.property j le_rfl,
    (P.S.A j).w_zero, mul_one, P.extend_apply]
  congr 1
  exact prod_congr rfl fun k hk => by rw [P.extend_ne _ _ _ (mem_erase.mp hk).1]

theorem W_pref {n : ℕ} {β γ : P.Word} (h : P.cut n β = P.cut n γ) (z : P.Pref n) :
    P.W β z.val = P.W γ z.val := by
  refine prod_congr rfl fun j _ => ?_
  rcases lt_or_ge j.val n with hj|hj
  · rw [P.cut_eq_iff.mp h j hj]
  · rw [z.property j hj, (P.S.A j).w_zero, (P.S.A j).w_zero]

def count (n : ℕ) : ℝ := Fintype.card (P.Pref n)

theorem count_ge (n : ℕ) : 1 ≤ P.count n := by
  let : Nonempty (P.Pref n) := ⟨P.sub n 0⟩
  unfold count
  exact_mod_cast Fintype.card_pos (α := P.Pref n)

theorem count_pos (n : ℕ) : 0 < P.count n := zero_lt_one.trans_le (P.count_ge n)

theorem card_pref (n : ℕ) (hn : n ≤ J) :
    Fintype.card (P.Pref n) =
    ∏ j ∈ univ.filter (fun j : Fin J => j.val < n), (P.q j * P.r j)^2 := by
  induction n with
  | zero =>
    let := P.emptyPref
    simp
  | succ n ih =>
    let j : Fin J := ⟨n,by omega⟩
    have he : univ.filter (fun k : Fin J => k.val < n+1) =
        insert j (univ.filter (fun k : Fin J => k.val < n)) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      change k.val < n+1 ↔ k.val = n ∨ k.val < n
      omega
    rw [← Fintype.card_congr (P.splitPref j), Fintype.card_prod, he,
      prod_insert (by simp [j]), mul_comm, (P.S.A j).size]
    exact congrArg (_ * ·) (ih (by omega))

theorem card_pref_le (j : Fin J) : Fintype.card (P.Pref j.val) ≤ P.r j := by
  rw [P.card_pref j.val j.isLt.le]
  exact P.B.previous j

theorem count_le (j : Fin J) : P.count j.val ≤ (P.r j : ℝ) := by
  unfold count
  exact_mod_cast P.card_pref_le j

theorem cut_succ_eq (β γ : P.Word) (j : Fin J) :
    P.cut (j.val+1) β = P.cut (j.val+1) γ ↔ P.cut j.val β = P.cut j.val γ ∧ β j = γ j := by
  rw [P.cut_eq_iff, P.cut_eq_iff]
  refine ⟨fun h => ⟨fun k hk => h k (by omega), h j (by omega)⟩, ?_⟩
  rintro ⟨h, hj⟩ k hk
  rcases lt_or_eq_of_le (show k ≤ j from Nat.le_of_lt_succ hk) with h'|rfl
  · exact h k h'
  · exact hj

theorem W_orthogonal (β γ : P.Word) (n : ℕ) (hn : n ≤ J) :
    ∑ z : P.Pref n, P.W β z.val * P.W γ z.val =
    if P.cut n β = P.cut n γ then P.count n else 0 := by
  induction n with
  | zero =>
    let := P.emptyPref
    simp [P.pref_zero, count]
  | succ n ih =>
    let j : Fin J := ⟨n,by omega⟩
    change (∑ z : P.Pref (j.val+1), _) = _
    rw [← (P.splitPref j).sum_comp, Fintype.sum_prod_type]
    have hprod : ∀ z : P.Pref j.val, ∀ y : (P.S.A j).S,
        P.W β (P.splitPref j (z,y)).val * P.W γ (P.splitPref j (z,y)).val =
          (P.W β z.val * P.W γ z.val) * ((P.S.A j).w (β j) y * (P.S.A j).w (γ j) y) := by
      intro z y
      change P.W β (P.extend j z y).val * P.W γ (P.extend j z y).val = _
      rw [P.W_extend, P.W_extend]
      ring
    simp_rw [hprod, ← Finset.mul_sum, (P.S.A j).orthogonal, ← Finset.sum_mul]
    have hcard : P.count (j.val+1) = P.count j.val * (Fintype.card (P.S.A j).S : ℝ) := by
      rw [count, ← Fintype.card_congr (P.splitPref j), Fintype.card_prod, Nat.cast_mul, count]
    have hn' := ih (by omega)
    change ∑ z : P.Pref j.val, P.W β z.val * P.W γ z.val =
      if P.cut j.val β = P.cut j.val γ then P.count j.val else 0 at hn'
    rw [hn', hcard]
    change _ = if P.cut (j.val+1) β = P.cut (j.val+1) γ then
      P.count j.val * (Fintype.card (P.S.A j).S : ℝ) else 0
    by_cases h₁ : P.cut j.val β = P.cut j.val γ <;> by_cases h₂ : β j = γ j <;>
      simp [P.cut_succ_eq, h₁, h₂]

end Equilateral.Lower.Plan
