import Mathlib

open scoped BigOperators

namespace FiniteGroupBirthday

/-- Algebraic bound for the conditional repeat hazard. -/
theorem hazard_bound (n t d o : ℝ) (hn : 0 < n) (ht : t < n)
    (hd : 0 ≤ d) (ho : 0 ≤ o) :
    |(t - d - o) / (n - t) - t / n| ≤ (t * t / n + d + o) / (n - t) := by
  have hden : 0 < n - t := sub_pos.mpr ht
  have heq : (t - d - o) / (n - t) - t / n =
      (t * t / n - d - o) / (n - t) := by
    field_simp [ne_of_gt hn, ne_of_gt hden] <;> ring
  rw [heq, abs_div, abs_of_pos hden]
  apply div_le_div_of_nonneg_right _ hden.le
  have hs : 0 ≤ t * t / n := div_nonneg (mul_self_nonneg t) hn.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The difference between two Bernoulli expectations of a bounded function. -/
theorem bernoulli_step (p q f₀ f₁ : ℝ)
    (h₀ : 0 ≤ f₀ ∧ f₀ ≤ 1) (h₁ : 0 ≤ f₁ ∧ f₁ ≤ 1) :
    |((1 - p) * f₀ + p * f₁) - ((1 - q) * f₀ + q * f₁)| ≤ |p - q| := by
  have heq : ((1 - p) * f₀ + p * f₁) - ((1 - q) * f₀ + q * f₁) =
      (p - q) * (f₁ - f₀) := by ring
  rw [heq, abs_mul]
  have hb : |f₁ - f₀| ≤ 1 := abs_le.mpr ⟨by linarith [h₀.2, h₁.1],
    by linarith [h₁.2, h₀.1]⟩
  calc
    |p - q| * |f₁ - f₀| ≤ |p - q| * 1 :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = |p - q| := mul_one _

/-- Finite weighted event-probability comparison for one hybrid step.
The inputs are actual conditional coin probabilities and event values. -/
theorem weighted_step {Ω : Type*} [Fintype Ω]
    (w p q f₀ f₁ : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (h₀ : ∀ x, 0 ≤ f₀ x ∧ f₀ x ≤ 1)
    (h₁ : ∀ x, 0 ≤ f₁ x ∧ f₁ x ≤ 1) :
    |∑ x, w x * (((1 - p x) * f₀ x + p x * f₁ x) -
                      ((1 - q x) * f₀ x + q x * f₁ x))| ≤
      ∑ x, w x * |p x - q x| := by
  let z : Ω → ℝ := fun x => w x *
    (((1 - p x) * f₀ x + p x * f₁ x) - ((1 - q x) * f₀ x + q x * f₁ x))
  let b : Ω → ℝ := fun x => w x * |p x - q x|
  change |∑ x, z x| ≤ ∑ x, b x
  have hpoint : ∀ x, |z x| ≤ b x := by
    intro x
    dsimp [z, b]
    rw [abs_mul, abs_of_nonneg (hw x)]
    exact mul_le_mul_of_nonneg_left (bernoulli_step _ _ _ _ (h₀ x) (h₁ x)) (hw x)
  apply abs_le.mpr
  constructor
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun x _ => (neg_le_neg (hpoint x)).trans (neg_abs_le _)
  · exact Finset.sum_le_sum fun x _ => (le_abs_self _).trans (hpoint x)

/-- Telescope the event probabilities across successive hybrid experiments. -/
theorem hybrid_telescope (a e : ℕ → ℝ) (hstep : ∀ i, |a (i+1) - a i| ≤ e i)
    (m : ℕ) : |a m - a 0| ≤ ∑ i ∈ Finset.range m, e i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc
      |a (m + 1) - a 0| = |(a (m + 1) - a m) + (a m - a 0)| := by
        congr 1 <;> ring
      _ ≤ |a (m+1) - a m| + |a m - a 0| := abs_add_le _ _
      _ ≤ e m + ∑ i ∈ Finset.range m, e i := add_le_add (hstep m) ih
      _ = _ := add_comm _ _

#print axioms hazard_bound
#print axioms bernoulli_step
#print axioms weighted_step
#print axioms hybrid_telescope
end FiniteGroupBirthday
