import Equilateral.HigherDecay
import Equilateral.HigherProduct
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Exact separation at the odd exponents in Section 11

For an integer exponent the binomial series terminates. Once one packet lies
entirely to the left of the other, every term of the pairing contains a
vanishing moment. Thus a single ratio works for arbitrarily many dilates.
-/

noncomputable section
open Finset Filter
open scoped Classical
namespace Equilateral.Higher

namespace Packet
variable {ι : Type} [Fintype ι] (P : Packet ι) {m : ℕ}

/-- At a separated scale the interaction is exactly zero. -/
theorem profile_zero_integer (h : P.Cancels m m) {t : ℝ}
    (hsep : ∀ i j, t * P.x j ≤ P.x i) : profile m P.atoms t = 0 := by
  have habs (i j : ι) : |P.x i - t * P.x j| = P.x i - t * P.x j :=
    abs_of_nonneg (sub_nonneg.mpr (hsep i j))
  let term (i j : ι) (k : ℕ) :=
    P.w i * P.w j * ((-1:ℝ) ^ (k + m) * P.x i ^ k *
      (t * P.x j) ^ (m-k) * m.choose k)
  have expand : profile m P.atoms t =
      -(∑ k ∈ range (m+1), ∑ i, ∑ j, term i j k) := by
    simp only [P.profile_apply, habs, Real.rpow_natCast, sub_pow, mul_neg,
      sum_neg_distrib, Finset.mul_sum]
    simp_rw [sum_comm (s := (univ : Finset ι)) (t := range (m+1))]
    rfl
  rw [expand, neg_eq_zero]
  refine sum_eq_zero fun k hk ↦ ?_
  have hkm := Nat.le_of_lt_succ (mem_range.mp hk)
  have hc : P.moment k * P.moment ((m : ℝ) - k) = 0 := by
    rcases h k hkm with hz | hz <;> simp only [hz, zero_mul, mul_zero]
  calc
    ∑ i, ∑ j, term i j k =
        ((-1:ℝ) ^ (k+m) * t ^ (m-k) * m.choose k) *
          (P.moment k * P.moment ((m:ℝ) - k)) := by
      rw [← Nat.cast_sub hkm]
      simp only [moment, Real.rpow_natCast]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      unfold term
      rw [mul_pow t]
      ring
    _ = 0 := by rw [hc, mul_zero]

/-- Once a single ratio separates the two supports, all distinct powers
of that ratio give orthogonal rows. The scalar accounts for normalization. -/
theorem dilates_of_separation (h : P.Cancels m m) {R : ℝ} (hR₁ : 1 ≤ R)
    (hsep : ∀ u v, P.x v ≤ R * P.x u) (a : ℝ) : Pairwise fun i j : ℕ ↦
      Q m (dilate (R^i) (a • P.atoms)) (dilate (R^j) (a • P.atoms)) = 0 := by
  have hR₀ := zero_lt_one.trans_le hR₁
  have ordered (i j : ℕ) (hij : i < j) :
      Q m (dilate (R^i) P.atoms) (dilate (R^j) P.atoms) = 0 := by
    rw [profile_ratio _ _ _ (pow_pos hR₀ j)]
    suffices hs : ∀ u v, R^i / R^j * P.x v ≤ P.x u by
      rw [P.profile_zero_integer h hs, mul_zero]
    intro u v
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hR₀ j)]
    calc
      R^i * P.x v ≤ R^i * (R * P.x u) := mul_le_mul_of_nonneg_left (hsep u v) (pow_pos hR₀ i).le
      _ = P.x u * R^(i+1) := by rw [pow_succ]; ring
      _ ≤ P.x u * R^j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₁ hij) (P.pos u).le
  intro i j hij
  rw [(dilate (R^i)).map_smul, (dilate (R^j)).map_smul, Q_smul_left, map_smul, smul_eq_mul]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [ordered i j hlt, mul_zero, mul_zero]
  · rw [Q_comm, ordered j i hgt, mul_zero, mul_zero]

/-- The separation threshold is independent of the number of stages. -/
theorem integer_dilates [Nonempty ι] (h : P.Cancels m m) :
    ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ a : ℝ, Pairwise fun i j : ℕ ↦
      Q m (dilate (R^i) (a • P.atoms)) (dilate (R^j) (a • P.atoms)) = 0 := by
  let f (z : ι × ι) := P.x z.2 / P.x z.1
  obtain ⟨z, _, hz⟩ := exists_max_image univ f univ_nonempty
  refine ⟨max 2 (f z), lt_max_of_lt_left (by norm_num), fun R hR ↦ ?_⟩
  have hR₁ : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 2) (le_trans (le_max_left _ _) hR)
  refine P.dilates_of_separation h hR₁ fun u v ↦ ?_
  exact (div_le_iff₀ (P.pos u)).mp
    ((hz (u,v) (mem_univ _)).trans ((le_max_right _ _).trans hR))

end Packet

/-- At every exponent 4k+1 above four, the construction gives a positive-energy
row whose pure dilates are pairwise orthogonal for every sufficiently large ratio. -/
theorem odd_dilates {k : ℕ} (hk : 1 ≤ k) :
    let p : ℝ := 4 * (k:ℝ) + 1
    ∃ τ : Atom, 6 < Q p τ τ ∧ ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Pairwise fun i j : ℕ ↦ Q p (dilate (R^i) τ) (dilate (R^j) τ) = 0 := by
  let m := 4*k+1
  have heq : 4 * (k:ℝ) + 1 = (m:ℝ) := by simp [m]
  dsimp only
  rw [heq]
  have hr : 2 ≤ 2*k := by omega
  have hp : 2 * ((2*k : ℕ) : ℝ) < (m:ℝ) := by rw [← heq]; push_cast; linarith
  have hq : (m:ℝ) < 2 * ((2*k : ℕ) : ℝ) + 2 := by rw [← heq]; push_cast; linarith
  have he : Even (2*k) := ⟨k, two_mul k⟩
  obtain ⟨J,hJ,hest⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (product_estimates hr he hp hq le_rfl (by unfold m; omega) 1)).exists
  let P := productPacket (fun u : orders m m ↦ u.val) hJ
  have hc : P.Cancels m m :=
    product_cancels (by exact_mod_cast (show 2 ≤ m by unfold m; omega))
      (by unfold m; omega) le_rfl hJ
  obtain ⟨R₀,hR,h⟩ := P.integer_dilates hc
  refine ⟨P.atoms, (hest hJ).1, R₀, hR, fun R hR' ↦ ?_⟩
  simpa only [one_smul] using h R hR' 1

/-- The four-site example in Section 11.1 is the third finite difference. -/
def fourSites : Packet (Fin 4) where
  w := ![1, -3, 3, -1]
  x := ![1, 2, 3, 4]
  pos := by intro i; fin_cases i <;> norm_num

/-- The row has energy 132, and even the boundary ratio 4 gives exact orthogonality. -/
theorem four_site_example :
    Q 5 fourSites.atoms fourSites.atoms = 132 ∧
    (∀ t : ℝ, 0 < t → t ≤ 1/4 → profile 5 fourSites.atoms t = 0) ∧
    ∀ R : ℝ, 4 ≤ R → Pairwise fun i j : ℕ ↦
      Q 5 (dilate (R^i) fourSites.atoms) (dilate (R^j) fourSites.atoms) = 0 := by
  have hlow (j : ℕ) (hj : j ≤ 2) : fourSites.moment j = 0 := by
    interval_cases j <;> norm_num [Packet.moment, fourSites, Fin.sum_univ_succ]
  have hc : fourSites.Cancels ((5:ℕ):ℝ) 5 := by
    intro j hj
    rcases le_or_gt j 2 with hj' | hj'
    · exact Or.inl (hlow j hj')
    · right
      rw [← Nat.cast_sub hj]
      exact hlow _ (by omega)
  have bounds (i : Fin 4) : 1 ≤ fourSites.x i ∧ fourSites.x i ≤ 4 := by
    fin_cases i <;> norm_num [fourSites]
  refine ⟨?_, ?_, ?_⟩
  · rw [← profile_one, fourSites.profile_apply]
    norm_num [fourSites, Fin.sum_univ_succ]
  · intro t ht ht'
    have hs (i j : Fin 4) : t * fourSites.x j ≤ fourSites.x i := by
      have hu := mul_le_mul_of_nonneg_left (bounds j).2 ht.le
      linarith [(bounds i).1]
    simpa using fourSites.profile_zero_integer hc hs
  · intro R hR
    have hs (i j : Fin 4) : fourSites.x j ≤ R * fourSites.x i := by
      have hu := mul_le_mul_of_nonneg_left (bounds i).1 (by linarith : 0 ≤ R)
      linarith [(bounds j).2]
    simpa using fourSites.dilates_of_separation hc (by linarith : 1 ≤ R) hs 1

end Equilateral.Higher
