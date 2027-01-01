import Mathlib

namespace FiniteGroupBirthday.Latin
open Finset
open scoped BigOperators

/-- Smoothing controls a reservoir-dependent starting point by the sum
of the fixed-state errors. This is a deterministic finite-average bound. -/
theorem subset_average_error {S : Type*} [Fintype S] [DecidableEq S]
    (A : Finset S) (hA : A.Nonempty) (f : S → ℝ) (c : ℝ) :
    |(∑ s ∈ A, f s) / (A.card : ℝ) - c| ≤
      (∑ s : S, |f s - c|) / (A.card : ℝ) := by
  have hpos : 0 < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  have heq : (∑ s ∈ A, f s) / (A.card : ℝ) - c =
      (∑ s ∈ A, (f s - c)) / (A.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hpos] <;> ring
  rw [heq, abs_div, abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ hpos.le
  calc
    _ ≤ ∑ s ∈ A, |f s-c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : S, |f s-c| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (by intros; exact abs_nonneg _)

theorem prod_range_mem_Icc (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (r : ℕ) :
    0 ≤ ∏ i ∈ range r, f i ∧ (∏ i ∈ range r, f i) ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun i _ => (hf i).1)
  · calc
      _ ≤ ∏ _i ∈ range r, (1:ℝ) :=
        Finset.prod_le_prod (fun i _ => (hf i).1) (fun i _ => (hf i).2)
      _ = 1 := by simp

/-- Product comparison for probabilities, without independence hypotheses.
The independence required to apply this to bridge events is proved separately. -/
theorem product_lipschitz (f g : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (r : ℕ) :
    |(∏ i ∈ range r, f i) - (∏ i ∈ range r, g i)| ≤
      ∑ i ∈ range r, |f i-g i| := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    let P := ∏ i ∈ range r, f i
    let Q := ∏ i ∈ range r, g i
    have hQ := prod_range_mem_Icc g hg r
    change 0 ≤ Q ∧ Q ≤ 1 at hQ
    change |P*f r - Q*g r| ≤ (∑ i ∈ range r, |f i-g i|) + |f r-g r|
    have heq : P*f r - Q*g r = (P-Q)*f r + Q*(f r-g r) := by ring
    rw [heq]
    calc
      _ ≤ |(P-Q)*f r| + |Q*(f r-g r)| := abs_add_le _ _
      _ ≤ |P-Q| + |f r-g r| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hf r).1, abs_of_nonneg hQ.1]
        apply add_le_add
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf r).2 (abs_nonneg (P-Q))
        · simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ.2 (abs_nonneg (f r-g r))
      _ ≤ _ := add_le_add ih (le_refl _)

#print axioms subset_average_error
#print axioms product_lipschitz
end FiniteGroupBirthday.Latin
