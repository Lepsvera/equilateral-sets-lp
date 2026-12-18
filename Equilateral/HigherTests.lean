import Equilateral.HigherDigits
import Equilateral.HigherTestSpace

/-!
# The product of all test factors

A failed component determines the two raw field frequencies. The set
of such components is shared by all multipliers in one class. At a
passing component changing the second frequency changes the product of
two coefficients by a factor independent of the stage.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Higher.Isolation
local notation "𝔽" => ZMod 2

abbrev Tests (s : ℕ) (Y L : Type) := Grid (Test s Y) L

namespace Room

variable {s : ℕ} {Y Z B L : Type} [Field Y] [Algebra 𝔽 Y] [AddCommGroup Z] [Module 𝔽 Z]
  [Field B] [Algebra 𝔽 B] [Field L] [Algebra 𝔽 L]
  [Fintype Y] (A : Room s Y Z B L) (D : Schedule s Z) (good : Finset Y)
  (j : ChartIdx s) (c : Yˣ)

def θ (μ : Y × Z) (k : Test s Y) : L := A.ins (testWord D good j c μ k)

theorem θ_add (μ ν : Y × Z) (k : Test s Y) :
    A.θ D good j c (μ+ν) k = A.θ D good j c μ k + A.θ D good j c ν k := by
  rw [θ, testWord_add, ins_add]; rfl

theorem θ_zero_iff (μ : Y × Z) (k : Test s Y) :
    A.θ D good j c μ k = 0 ↔ testWord D good j c μ k = 0 :=
  A.ins_eq_zero _

@[simp] theorem θ_zero (k : Test s Y) : A.θ D good j c 0 k = 0 := by
  have h := A.θ_add D good j c 0 0 k
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def testPhase (μ : Y × Z) (i : Stage s) (u : Tests s Y L) : 𝔽 :=
  ∑ k, tr (A.θ D good j c μ k * ((u k).1 * (u k).2) +
    A.ins μ * (u k).1 + A.key i μ * (u k).2)

variable [Fintype L]

def tests (x : Tests s Y L) (μ : Y × Z) (i : Stage s) : ℝ :=
  ∏ k, gate (A.θ D good j c μ k) ((x k).1 + A.ins μ) ((x k).2 + A.key i μ)

theorem tests_sum (x : Tests s Y L) (μ : Y × Z) (i : Stage s) :
    ∑ u, chi x (gridLabel (Test s Y) L u) * walshSign (A.testPhase D good j c μ i u) =
      A.tests D good j c x μ i := by
  let f (k : Test s Y) (v : L × L) :=
    tw (A.θ D good j c μ k * (v.1*v.2) + ((x k).1 + A.ins μ)*v.1 +
      ((x k).2 + A.key i μ)*v.2)
  have h (u : Tests s Y L) : chi x (gridLabel (Test s Y) L u) *
      walshSign (A.testPhase D good j c μ i u) = ∏ k, f k (u k) := by
    rw [grid_chi, testPhase, walshSign_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    unfold f tw
    rw [← walshSign_add, ← tr_add]
    congr 2
    ring
  simp_rw [h]
  rw [← Fintype.prod_sum f]
  exact prod_congr rfl fun k _ ↦ gate_sum ..

theorem tests_zero (x : Tests s Y L) (i : Stage s) :
    A.tests D good j c x 0 i = A.tests D good j c x 0 0 := by
  simp [tests]

theorem recover {μ : Y × Z} {x : Tests s Y L} {i : Stage s} {k : Test s Y}
    (hf : testWord D good j c μ k = 0) (h : A.tests D good j c x μ i ≠ 0) :
    (x k).1 = A.ins μ ∧ (x k).2 = A.key i μ := by
  let : CharP L 2 := charP_of_injective_algebraMap' 𝔽 2
  have hz := (prod_ne_zero_iff.mp h) k (mem_univ _)
  rw [(A.θ_zero_iff D good j c μ k).mpr hf] at hz
  simpa only [CharTwo.add_eq_zero] using gate_fail hz

theorem tests_sq_congr {c' : Yˣ} {μ : Y × Z} (x : Tests s Y L) (i : Stage s)
    (h : (localWord c μ).1 ∈ good ↔ (localWord c' μ).1 ∈ good) :
    A.tests D good j c x μ i ^ 2 = A.tests D good j c' x μ i ^ 2 := by
  rw [tests, tests, ← prod_pow, ← prod_pow]
  refine prod_congr rfl fun k _ ↦ gate_sq_congr ?_ _ _
  rw [θ_zero_iff, θ_zero_iff, testWord_zero_iff D good j h]
  exact (testWord_zero_iff D good j Iff.rfl k).symm

def testNorm (s : ℕ) (Y L : Type) [Fintype Y] [Fintype L] : ℝ :=
  ((Fintype.card L : ℝ)^2) ^ Fintype.card (Test s Y)

theorem tests_regular_sq {μ : Y × Z} (x : Tests s Y L) (i : Stage s) (hg : 0 ∉ good)
    (h : (localWord c μ).1 ∈ good) (ho : D.ordinary j μ.2) :
    A.tests D good j c x μ i ^ 2 = testNorm s Y L := by
  rw [tests, ← prod_pow]
  have hp (k : Test s Y) : A.θ D good j c μ k ≠ 0 :=
    mt (A.θ_zero_iff D good j c μ k).mp (passing D good j hg h ho k)
  simp_rw [gate_pass (hp _)]
  rw [prod_const, Finset.card_univ]
  rfl

theorem tests_regular_pair {μ : Y × Z} {x x' : Tests s Y L} (i l : Stage s)
    (hg : 0 ∉ good) (h : (localWord c μ).1 ∈ good) (ho : D.ordinary j μ.2)
    (hx : ∀ k, (x k).1 = (x' k).1) :
    A.tests D good j c x μ i * A.tests D good j c x' μ i =
      A.tests D good j c x μ l * A.tests D good j c x' μ l := by
  let : CharP L 2 := charP_of_injective_algebraMap' 𝔽 2
  unfold tests
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  have hp : A.θ D good j c μ k ≠ 0 :=
    mt (A.θ_zero_iff D good j c μ k).mp (passing D good j hg h ho k)
  have he (u : Stage s) :
      (x k).2 + A.key u μ + ((x' k).2 + A.key u μ) = (x k).2 + (x' k).2 := by
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  rw [hx, gate_product hp, gate_product hp, he, he]

end Room
end Equilateral.Higher.Isolation
