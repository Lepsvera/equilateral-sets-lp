import Equilateral.HigherTests

/-!
# Physical stage table and its Walsh expansion

Reindex all physical labels by a marker, a digit grid, a test grid
and a micro label. The first three determine a translation of the last.
The translation is a linear functional on the native micro word. The
chosen field products contribute precisely the two independent finite
sums calculated for the digits and the tests.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Higher.Isolation
local notation "𝔽" => ZMod 2

abbrev Macro (s n : ℕ) (Y L : Type) := MarkerFreq s × Digits s n Y × Tests s Y L
abbrev Data (s n : ℕ) (Y L : Type) := Stage s × Digits s n Y × Tests s Y L

variable {s n : ℕ} {Y Z B L : Type} [Field Y] [Algebra 𝔽 Y] [AddCommGroup Z] [Module 𝔽 Z]
  [Field B] [Algebra 𝔽 B] [Field L] [Algebra 𝔽 L]
  [Fintype Y] [Fintype L]

def localEquiv (c : Yˣ) : (Y × Z) ≃ₗ[𝔽] (Y × Z) where
  toFun := localWord c
  invFun := localWord c⁻¹
  left_inv μ := by simp [localWord]
  right_inv μ := by simp [localWord]
  map_add' μ ν := by simp [localWord, mul_add]
  map_smul' a μ := by simp [localWord]

def baseLabel (s n : ℕ) (Y L : Type) [Field Y] [Algebra 𝔽 Y] [Fintype Y]
    [Field L] [Algebra 𝔽 L] [Fintype L] :
    Data s n Y L ≃ Label (Macro s n Y L) :=
  let m := (stage s).trans (Module.evalEquiv 𝔽 (Marker s)).toEquiv
  let e := ((gridLabel (Digit s n) Y).prodCongr (gridLabel (Test s Y) L)).trans
    (prodLabel _ _)
  (m.prodCongr e.toEquiv).trans (prodLabel _ _).toEquiv

theorem base_chi (x : Macro s n Y L) (i : Stage s) (d : Digits s n Y) (t : Tests s Y L) :
    chi x (baseLabel s n Y L (i,d,t)) =
      chi (stage s i) x.1 *
        (chi x.2.1 (gridLabel _ _ d) * chi x.2.2 (gridLabel _ _ t)) := by
  change walshSign (x.1 (stage s i) +
    (gridLabel _ _ d x.2.1 + gridLabel _ _ t x.2.2)) = _
  rw [walshSign_add, walshSign_add]
  rfl

namespace Room

variable (A : Room s Y Z B L) (D : Schedule s Z) (good : Finset Y)
  (j : ChartIdx s) (c : Yˣ)

omit [Fintype L] in
theorem phase_add (z : Data s n Y L) (μ ν : Y × Z) :
    digitPhase (μ+ν).1 z.2.1 + A.testPhase D good j c (μ+ν) z.1 z.2.2 =
    (digitPhase μ.1 z.2.1 + A.testPhase D good j c μ z.1 z.2.2) +
    (digitPhase ν.1 z.2.1 + A.testPhase D good j c ν z.1 z.2.2) := by
  rw [add_add_add_comm (digitPhase μ.1 _)]
  congr 1
  · simp only [digitPhase, Prod.fst_add, add_mul, tr_add, sum_add_distrib]
  · rw [testPhase, testPhase, testPhase, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [θ_add, ins_add, key_add, ← tr_add]
    congr 1
    ring

def shift (z : Data s n Y L) : Label (Y × Z) where
  toFun μ := digitPhase μ.1 z.2.1 + A.testPhase D good j c μ z.1 z.2.2
  map_add' := A.phase_add D good j c z
  map_smul' a μ := by
    have h : ∀ x : 𝔽, x = 0 ∨ x = 1 := by decide
    rcases h a with rfl | rfl
    · simp [testPhase, digitPhase, tr]
    · simp

def microLabel (z : Data s n Y L) : Label (Y × Z) ≃ Label (Y × Z) :=
  (localEquiv c).dualMap.toEquiv.trans (Equiv.addRight (A.shift D good j c z))

omit [Fintype L] in
theorem micro_chi (z : Data s n Y L) (μ : Y × Z) (u : Label (Y × Z)) :
    chi μ (A.microLabel D good j c z u) =
      chi (localWord c μ) u *
        (walshSign (digitPhase μ.1 z.2.1) * walshSign (A.testPhase D good j c μ z.1 z.2.2)) := by
  rw [← walshSign_add]
  exact chi_add μ ((localEquiv c).dualMap u) (A.shift D good j c z)

def labels (n : ℕ) : (Data s n Y L × Label (Y × Z)) ≃ Label (Macro s n Y L × (Y × Z)) where
  toFun z := prodLabel _ _ (baseLabel s n Y L z.1, A.microLabel D good j c z.1 z.2)
  invFun w :=
    let v := (prodLabel (Macro s n Y L) (Y × Z)).symm w
    let z := (baseLabel s n Y L).symm v.1
    (z, (A.microLabel D good j c z).symm v.2)
  left_inv z := by simp
  right_inv w := by simp

def scalar (R : ℝ) (P : Stage s → Label (Y × Z) → ℝ)
    (z : Data s n Y L × Label (Y × Z)) : ℝ :=
  if active z.1.1 z.1.2.1 then R ^ z.1.1.val * P z.1.1 z.2 else 0

def table (n : ℕ) (R : ℝ) (P : Stage s → Label (Y × Z) → ℝ)
    (u : Label (Macro s n Y L × (Y × Z))) : ℝ :=
  scalar R P ((A.labels D good j c n).symm u)

def weight (x : Macro s n Y L) (μ : Y × Z) (i : Stage s) : ℝ :=
  (Fintype.card (Macro s n Y L) : ℝ)⁻¹ *
    (chi (stage s i) x.1 * (digits μ.1 x.2.1 i * A.tests D good j c x.2.2 μ i))

private theorem factor (x : Macro s n Y L) (μ : Y × Z) (z : Data s n Y L)
    (u : Label (Y × Z)) (R : ℝ) (P : Stage s → Label (Y × Z) → ℝ) :
    chi (x,μ) (A.labels D good j c n (z,u)) • Equilateral.D (scalar R P (z,u)) =
    (chi (stage s z.1) x.1 *
     ((if active z.1 z.2.1 then chi x.2.1 (gridLabel _ _ z.2.1) *
        walshSign (digitPhase μ.1 z.2.1) else 0) *
        (chi x.2.2 (gridLabel _ _ z.2.2) *
          walshSign (A.testPhase D good j c μ z.1 z.2.2)))) •
       (chi (localWord c μ) u • Equilateral.D (R ^ z.1.val * P z.1 u)) := by
  change chi (x, μ) (prodLabel _ _
    (baseLabel s n Y L z, A.microLabel D good j c z u)) • _ = _
  rw [chi_prodLabel, A.micro_chi]
  rcases z with ⟨i,d,t⟩
  by_cases ha : active i d
  · simp only [base_chi, scalar, ite_eq_left ha, smul_smul]
    congr 1
    ring
  · simp [ha, scalar]

private theorem factor_sum {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    (a : ℝ) (f : U → ℝ) (g : V → ℝ) (t : W → Atom) :
    (∑ u, ∑ v, ∑ w, (a * (f u * g v)) • t w) =
      (a * ((∑ u, f u) * (∑ v, g v))) • ∑ w, t w := by
  rw [sum_mul, mul_sum, sum_smul]
  simp only [mul_sum, sum_smul, smul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_comm

variable [Fintype Z]

theorem expand (R : ℝ) (P : Stage s → Label (Y × Z) → ℝ) (x : Macro s n Y L) (μ : Y × Z) :
    row (A.table D good j c n R P) (x, μ) =
      ∑ i, A.weight D good j c x μ i • dilate (R ^ i.val) (row (P i) (localWord c μ)) := by
  rw [row, ← Equiv.sum_comp (A.labels D good j c n)
    (fun u => chi (x,μ) u • Equilateral.D (A.table D good j c n R P u))]
  simp only [table, Equiv.symm_apply_apply, Fintype.sum_prod_type,
    A.factor D good j c x μ]
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [factor_sum, digits_sum, tests_sum, weight, row, map_smul, map_sum]
  simp only [map_smul, dilate_D, smul_smul]
  congr 1
  ring

end Room
end Equilateral.Higher.Isolation
