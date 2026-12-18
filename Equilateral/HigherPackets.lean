import Equilateral.HigherTaylor
import Equilateral.Dilation

/-!
# Atomic packets and cancellation of the polynomial part

We keep a presentation by a finite index set, allowing repeated positions.  This
makes estimates uniform in the product construction and avoids any decision
procedure for equality of the positions.
-/

noncomputable section
open Finset Set
open scoped Classical
namespace Equilateral.Higher

/-- A signed packet at positive positions. -/
structure Packet (ι : Type) where
  w : ι → ℝ
  x : ι → ℝ
  pos : ∀ i, 0 < x i

namespace Packet
variable {ι : Type} [Fintype ι] (P : Packet ι)

/-- Forget the presentation and combine atoms at equal positions. -/
def atoms : Atom := ∑ i, P.w i • dirac (P.x i)

/-- Real moments are well defined at all orders since every position is positive. -/
def moment (s : ℝ) : ℝ := ∑ i, P.w i * P.x i ^ s

@[simp] lemma moment_zero : P.moment 0 = ∑ i, P.w i := by simp [moment]

/-- Total absolute moment of order `p/2`, before merging any positions. -/
def halfWeight (p : ℝ) : ℝ := ∑ i, |P.w i| * P.x i ^ (p/2)

/-- It suffices for either exponent in every monomial to be a vanishing moment. -/
def Cancels (p : ℝ) (m : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ m → P.moment j = 0 ∨ P.moment (p - j) = 0

lemma Cancels.mono {P : Packet ι} {p : ℝ} {m n : ℕ} (h : P.Cancels p m) (hn : n ≤ m) :
    P.Cancels p n := fun j hj ↦ h j (hj.trans hn)

lemma atoms_eq_D (h : P.moment 0 = 0) : P.atoms = ∑ i, P.w i • D (P.x i) := by
  rw [moment_zero] at h
  simp [D, smul_sub, sum_sub_distrib, ← sum_smul, h, atoms]

@[simp] lemma dilate_atoms (a : ℝ) :
    dilate a P.atoms = ∑ i, P.w i • dirac (a * P.x i) := by
  simp [atoms, map_sum]

lemma pair_formula (p a b : ℝ) :
    Q p (dilate a P.atoms) (dilate b P.atoms) =
      ∑ i, ∑ j, P.w i * P.w j * (-|a * P.x i - b * P.x j| ^ p) := by
  rw [P.dilate_atoms, P.dilate_atoms, Q_sum_left]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Q_smul_left, map_sum, Finset.mul_sum]
  simp only [map_smul, smul_eq_mul, Q_dirac_dirac, mul_assoc]

private lemma cancel_factor {p : ℝ} {m : ℕ} (h : P.Cancels p m) (k : ℕ) (hk : k ≤ m) :
    (∑ i, P.w i * P.x i ^ (p - k)) * (∑ j, P.w j * P.x j ^ k) = 0 := by
  have hm : P.moment (p - k) * P.moment k = 0 := by
    rcases h k hk with hh|hh <;> rw [hh] <;> simp
  simpa [moment] using hm

lemma cancel_trunc {p : ℝ} {m : ℕ} (h : P.Cancels p m) (s u : ℝ) :
    ∑ i, ∑ j, P.w i * P.w j * (P.x i ^ s * trunc (p-s) m (P.x i) (u * P.x j)) = 0 := by
  simp only [trunc, Finset.mul_sum]
  simp_rw [show ∀ i j k, P.w i * P.w j * (P.x i ^ s * (coeff (p-s) k * P.x i ^ (p - s - k) *
      (u * P.x j) ^ k)) = (coeff (p-s) k * u ^ k) * ((P.w i * P.x i ^ (p - k)) *
      (P.w j * P.x j ^ k)) from fun i j k ↦ by
        rw [mul_pow, show P.x i ^ (p - k) = P.x i ^ s * P.x i ^ (p - s - k) by
          rw [← Real.rpow_add (P.pos i)]; ring_nf]
        ring]
  rw [show (∑ i, ∑ j, ∑ k ∈ range (m+1), (coeff (p-s) k * u ^ k) *
      ((P.w i * P.x i ^ (p - k)) * (P.w j * P.x j ^ k))) =
      ∑ k ∈ range (m+1), (coeff (p-s) k * u ^ k) * ((∑ i, P.w i * P.x i ^ (p - k)) *
      (∑ j, P.w j * P.x j ^ k)) by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [sum_comm (s := range (m+1))]
    refine sum_congr rfl fun _ _ ↦ sum_comm]
  exact sum_eq_zero (fun k hk ↦ by rw [P.cancel_factor h k
    (Nat.le_of_lt_succ (mem_range.mp hk)), mul_zero])

lemma Q_eq_K {p : ℝ} {r : ℕ} (h : P.Cancels p r) :
    Q p P.atoms P.atoms = ∑ i, ∑ j, P.w i * P.w j * K p r (P.x i) (P.x j) := by
  have hz := P.cancel_trunc h 0 1
  simp only [Real.rpow_zero, one_mul, sub_zero] at hz
  have hz' : ∑ i, ∑ j, P.w i * P.w j * trunc p r (P.x j) (P.x i) = 0 := by
    rw [sum_comm]
    refine Eq.trans ?_ hz
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [mul_comm (P.w j) (P.w i)]
  have hh := P.pair_formula p 1 1
  simp only [dilate_one, one_mul, mul_neg, sum_neg_distrib] at hh
  simp only [K, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, hz, hz', hh, add_zero,
    zero_sub]

/-- Isolate the one atom of mass one at position one. -/
lemma energy_error {p C : ℝ} {r : ℕ} (h : P.Cancels p r)
    (hk : ∀ x y : ℝ, 0 < x → 0 < y → |K p r x y| ≤ C * x ^ (p/2) * y ^ (p/2))
    (o : ι) (hw : P.w o = 1) (hx : P.x o = 1) :
    |Q p P.atoms P.atoms - K p r 1 1| ≤ C * (P.halfWeight p ^ 2 - 1) := by
  let a (i : ι) := |P.w i| * P.x i ^ (p/2)
  let e (i : ι) : ℝ := if i = o then 1 else 0
  have he : ∑ i, e i = 1 := by simp [e]
  have hs (i j : ι) :
      |P.w i * P.w j * K p r (P.x i) (P.x j) - e i * e j * K p r 1 1| ≤
      C * (a i * a j - e i * e j) := by
    by_cases hij : i = o ∧ j = o
    · obtain ⟨rfl, rfl⟩ := hij
      simp [a, e, hw, hx]
    have heij : e i * e j = 0 := by
      by_cases hi : i = o
      · have hj : j ≠ o := fun h ↦ hij ⟨hi,h⟩
        simp [e, hj, hi]
      · simp [e, hi]
    rw [heij, zero_mul, sub_zero, sub_zero, abs_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hk _ _ (P.pos i) (P.pos j)) (by positivity)).trans_eq ?_
    unfold a
    ring
  have h1 : ∑ i, ∑ j, e i * e j * K p r 1 1 = K p r 1 1 := by
    simp [e]
  have h2 : ∑ i, ∑ j, C * (a i * a j - e i * e j) = C * (P.halfWeight p ^ 2 - 1) := by
    simp only [← mul_sum, sum_sub_distrib, ← sum_mul, he, one_mul, sq, halfWeight, a]
  rw [P.Q_eq_K h]
  calc
    _ = |∑ i, ∑ j, (P.w i * P.w j * K p r (P.x i) (P.x j) - e i * e j * K p r 1 1)| := by
      simp only [sum_sub_distrib, h1]
    _ ≤ ∑ i, ∑ j, C * (a i * a j - e i * e j) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ hs i j))
    _ = _ := h2

end Packet
end Equilateral.Higher
