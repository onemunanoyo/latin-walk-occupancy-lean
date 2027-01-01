import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators

open Filter Topology Finset
noncomputable section
/-! Reused finite Bonferroni kernel from the owner's Lev formalization,
commit 95be8b3c9e0657bae997425ff62f5b99b035de10, Limit.lean. -/
namespace LevLimit

/-- Pascal cancellation, valid at every truncation order. -/
theorem pascal (m K : ℕ) :
    ∑ k ∈ range (K+1), (-1 : ℝ)^k * ((m+1).choose k : ℝ) =
      (-1 : ℝ)^K * (m.choose K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

theorem remainder (m K : ℕ) :
    |(∑ k ∈ range (K+1), (-1 : ℝ)^k * (m.choose k : ℝ)) -
      (if m = 0 then 1 else 0 : ℝ)| ≤ (m.choose (K+1) : ℝ) := by
  cases m with
  | zero =>
    have h : ∀ j : ℕ, (∑ k ∈ range (j+1), (-1 : ℝ)^k * (Nat.choose 0 k : ℝ)) = 1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [sum_range_succ, ih]; simp
    simp [h]
  | succ m =>
    rw [pascal, if_neg (Nat.succ_ne_zero m), sub_zero, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, Nat.choose_succ_succ, Nat.cast_add,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- A finite nonnegative measure; no normalization needed. -/
def moment {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (W : Ω → ℕ) (k : ℕ) :=
  ∑ x, w x * ((W x).choose k : ℝ)

def absence {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (W : Ω → ℕ) :=
  ∑ x, w x * (if W x = 0 then 1 else 0 : ℝ)

theorem integrated {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (W : Ω → ℕ)
    (hw : ∀ x, 0 ≤ w x) (K : ℕ) :
    |(∑ k ∈ range (K+1), (-1 : ℝ)^k * moment w W k) - absence w W| ≤
      moment w W (K+1) := by
  unfold moment absence
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  simp only [mul_left_comm ((-1 : ℝ)^_) (w x), ← Finset.mul_sum, ← mul_sub,
    abs_mul, abs_of_nonneg (hw x)]
  exact mul_le_mul_of_nonneg_left (remainder (W x) K) (hw x)


#print axioms pascal
#print axioms remainder
#print axioms integrated
end LevLimit
