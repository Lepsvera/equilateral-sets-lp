import Equilateral.WalshBasic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp

/-!
# Binary field characters and the two elementary Fourier sums

A nonzero linear form suffices for the identification with the dual. We use
the trace where invariance under squaring is needed.
-/

noncomputable section

open scoped Classical

namespace Equilateral

local notation "𝔽" => ZMod 2

/-- Coordinates of a label on a product. -/
def prodLabel (F G : Type) [AddCommGroup F] [Module 𝔽 F] [AddCommGroup G] [Module 𝔽 G] :
    (Label F × Label G) ≃ₗ[𝔽] Label (F × G) :=
  Module.dualProdDualEquivDual 𝔽 F G

@[simp]
theorem prodLabel_apply {F G : Type} [AddCommGroup F] [Module 𝔽 F]
    [AddCommGroup G] [Module 𝔽 G] (x : Label F × Label G) (y : F × G) :
    prodLabel F G x y = x.1 y.1 + x.2 y.2 := rfl

theorem chi_prodLabel {F G : Type} [AddCommGroup F] [Module 𝔽 F]
    [AddCommGroup G] [Module 𝔽 G] (y : F × G) (x : Label F × Label G) :
    chi y (prodLabel F G x) = chi y.1 x.1 * chi y.2 x.2 := by
  simp [chi, walshSign_add]

/-- Coordinates of a label on a finite direct product. -/
def piLabel {ι : Type} [Fintype ι] (F : ι → Type) [∀ i, AddCommGroup (F i)]
    [∀ i, Module 𝔽 (F i)] : (∀ i, Label (F i)) ≃ₗ[𝔽] Label (∀ i, F i) :=
  LinearMap.lsum 𝔽 F 𝔽

@[simp]
theorem piLabel_apply {ι : Type} [Fintype ι] {F : ι → Type} [∀ i, AddCommGroup (F i)]
    [∀ i, Module 𝔽 (F i)] (x : ∀ i, Label (F i)) (y : ∀ i, F i) :
    piLabel F x y = ∑ i, x i (y i) := by
  simp [piLabel, LinearMap.sum_apply]

theorem walshSign_sum {ι : Type} (s : Finset ι) (f : ι → 𝔽) :
    walshSign (∑ i ∈ s, f i) = ∏ i ∈ s, walshSign (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, walshSign_add, ih]

theorem chi_piLabel {ι : Type} [Fintype ι] {F : ι → Type} [∀ i, AddCommGroup (F i)]
    [∀ i, Module 𝔽 (F i)] (y : ∀ i, F i) (x : ∀ i, Label (F i)) :
    chi y (piLabel F x) = ∏ i, chi (y i) (x i) := by
  simp [chi, walshSign_sum]

section LinearSum

variable {X Y : Type} [AddCommGroup X] [Module 𝔽 X] [Fintype X]
  [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y]

/-- Summation in the multiplier enforces the linear equation. -/
theorem linear_sum (M : Y →ₗ[𝔽] X) (a : X) (b : Label Y) :
    (∑ α : Label X, ∑ y : Y, chi (M y + a) α * chi y b) =
      (Fintype.card X : ℝ) * ∑ y : Y, if M y = a then chi y b else 0 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  simp only [chi_add_left, ← Finset.sum_mul, chi_orthogonal_label]
  split <;> simp

theorem linear_sum_equiv (M : Y ≃ₗ[𝔽] X) (a : X) (b : Label Y) :
    (∑ α : Label X, ∑ y : Y, chi (M y + a) α * chi y b) =
      (Fintype.card X : ℝ) * chi (M.symm a) b := by
  have heq (y : Y) : M y = a ↔ y = M.symm a := by
    rw [← M.injective.eq_iff (a := y) (b := M.symm a), M.apply_symm_apply]
  simpa only [LinearEquiv.coe_toLinearMap, heq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using linear_sum M.toLinearMap a b

end LinearSum

section Field

variable {L : Type} [Field L] [Algebra 𝔽 L]

/-- Parametrize linear forms by multiplication followed by `ℓ`. -/
def fieldForm (ℓ : Label L) : L →ₗ[𝔽] Label L where
  toFun x := ℓ.comp (LinearMap.mul 𝔽 L x)
  map_add' x y := by ext a; simp
  map_smul' c x := by ext a; simp

@[simp]
theorem fieldForm_apply (ℓ : Label L) (x a : L) : fieldForm ℓ x a = ℓ (x * a) := rfl

theorem fieldForm_injective (ℓ : Label L) (hℓ : ℓ ≠ 0) : Function.Injective (fieldForm ℓ) := by
  intro x y h
  by_contra hne
  apply hℓ
  ext u
  let a := u / (x - y)
  have h' : ℓ (x * a) = ℓ (y * a) := DFunLike.congr_fun h a
  have hu : u = x * a - y * a := by
    rw [← sub_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
  calc
    ℓ u = ℓ (x * a - y * a) := congrArg ℓ hu
    _ = 0 := by rw [map_sub, h', sub_self]
    _ = (0 : Label L) u := rfl

variable [Fintype L]

/-- Any nontrivial binary character identifies a finite field with its dual. -/
def fieldLabel (ℓ : Label L) (hℓ : ℓ ≠ 0) : L ≃ₗ[𝔽] Label L :=
  LinearEquiv.ofBijective (fieldForm ℓ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fieldForm_injective ℓ hℓ, (card_label L).symm⟩)

@[simp]
theorem fieldLabel_apply (ℓ : Label L) (hℓ : ℓ ≠ 0) (x a : L) :
    fieldLabel ℓ hℓ x a = ℓ (x * a) := rfl

theorem trace_ne_zero (L : Type) [Field L] [Fintype L] [Algebra 𝔽 L] :
    Algebra.trace 𝔽 L ≠ 0 := by
  intro h
  apply one_ne_zero (α := L)
  apply (traceForm_nondegenerate 𝔽 L).1 1
  intro b
  rw [Algebra.traceForm_apply, h, LinearMap.zero_apply]

/-- The squaring automorphism, viewed as a binary linear equivalence. -/
def binarySquare (L : Type) [Field L] [Fintype L] [Algebra 𝔽 L] : L ≃ₗ[𝔽] L :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 L).toLinearEquiv

@[simp] theorem binarySquare_apply (x : L) : binarySquare L x = x ^ 2 := by
  change x ^ Fintype.card 𝔽 = _
  rw [ZMod.card]

theorem trace_sq (x : L) : Algebra.trace 𝔽 L (x ^ 2) = Algebra.trace 𝔽 L x := by
  rw [← binarySquare_apply]
  exact Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 L) x

/-- The Fourier sum of a nontrivial field character on an entire line. -/
theorem field_char_sum (ℓ : Label L) (hℓ : ℓ ≠ 0) (c : L) :
    (∑ t : L, walshSign (ℓ (c * t))) = if c = 0 then (Fintype.card L : ℝ) else 0 := by
  by_cases hc : c = 0
  · simp [hc]
  rw [ite_eq_right hc]
  exact sum_chi_of_ne_zero ((map_ne_zero_iff (fieldLabel ℓ hℓ)
    (fieldLabel ℓ hℓ).injective).mpr hc)

theorem field_char_punctured (ℓ : Label L) (hℓ : ℓ ≠ 0) (c : L) :
    (∑ t ∈ Finset.univ.erase (0 : L), walshSign (ℓ (c * t))) =
      (if c = 0 then (Fintype.card L : ℝ) else 0) - 1 := by
  rw [← field_char_sum ℓ hℓ c,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : L))]
  simp

/-- The punctured line with slope `s` and the quadratic phase `xy`. -/
theorem chirped_line (A B s : L) :
    (∑ t ∈ Finset.univ.erase (0 : L),
      walshSign (Algebra.trace 𝔽 L (A*t + B*(s*t) + t*(s*t)))) =
    (if A + s * B + (binarySquare L).symm s = 0 then (Fintype.card L : ℝ) else 0) - 1 := by
  rw [← field_char_punctured _ (trace_ne_zero L)]
  refine Finset.sum_congr rfl (fun t _ ↦ ?_)
  congr 1
  have h : ((binarySquare L).symm s) ^ 2 = s := by
    rw [← binarySquare_apply, LinearEquiv.apply_symm_apply]
  have ht : t * (s * t) = ((binarySquare L).symm s * t) ^ 2 := by
    rw [mul_pow, h]; ring
  rw [ht, map_add, trace_sq, ← map_add]
  congr 1
  ring

end Field

end Equilateral
