import Mathlib

namespace FiniteGroupBirthday.Latin
open Finset
open scoped BigOperators

noncomputable def inclRatio (m n k : ℕ) : ℝ :=
  ∏ j ∈ range k, ((m : ℝ) - j)/((n : ℝ) - j)

theorem ratio_remove (m n a : ℝ) (ha : 0 ≤ a) (hmn : m ≤ n)
    (hn : 0 < n) (han : a < n) : (m-a)/(n-a) ≤ m/n := by
  apply (div_le_div_iff₀ (sub_pos.mpr han) hn).2
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hmn)]

theorem incl_disjoint (m n a b : ℕ) (hmn : m ≤ n) (hk : a+b ≤ m) :
    inclRatio m n (a+b) ≤ inclRatio m n a * inclRatio m n b := by
  unfold inclRatio
  rw [Finset.prod_range_add]
  apply mul_le_mul_of_nonneg_left
  · apply Finset.prod_le_prod
    · intro j hj
      have hj' : j < b := Finset.mem_range.mp hj
      have h1 : ((a+j : ℕ) : ℝ) ≤ m := by exact_mod_cast (show a+j ≤ m by omega)
      have h2 : ((a+j : ℕ) : ℝ) ≤ n := by exact_mod_cast (show a+j ≤ n by omega)
      exact div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    · intro j hj
      have hj' : j < b := Finset.mem_range.mp hj
      have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have h2 : (j : ℝ) < n := by exact_mod_cast (show j < n by omega)
      have h3 : ((a+j : ℕ) : ℝ) < n := by exact_mod_cast (show a+j < n by omega)
      push_cast at h3 ⊢
      have h4 := ratio_remove ((m : ℝ)-j) ((n : ℝ)-j) (a : ℝ)
        (by positivity) (sub_le_sub_right h1 _) (sub_pos.mpr h2) (by linarith)
      convert h4 using 1 <;> ring
  · apply Finset.prod_nonneg
    intro j hj
    have hj' : j < a := Finset.mem_range.mp hj
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show j ≤ m by omega)))
      (sub_nonneg.mpr (by exact_mod_cast (show j ≤ n by omega)))

theorem choose_ratio (m n k : ℕ) (hmn : m ≤ n) (hk : k ≤ m) :
    ((n-k).choose (m-k) : ℝ)/(n.choose m : ℝ) = (m.choose k : ℝ)/(n.choose k : ℝ) := by
  have hnm : (n.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmn).ne'
  have hnk : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hk.trans hmn)).ne'
  apply (div_eq_div_iff hnm hnk).2
  exact_mod_cast (show ((n-k).choose (m-k)) * n.choose k = m.choose k * n.choose m by
    simpa [mul_comm] using (Nat.choose_mul (n := n) (k := m) (s := k) hk).symm)

theorem inclRatio_choose (m n k : ℕ) (hmn : m ≤ n) (hk : k ≤ m) :
    inclRatio m n k = (m.choose k : ℝ)/(n.choose k : ℝ) := by
  have hconv (s : ℕ) (hs : k ≤ s) :
      (∏ j ∈ range k, ((s : ℝ)-j)) = (s.descFactorial k : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Nat.cast_sub ((Nat.le_of_lt (Finset.mem_range.mp hj)).trans hs)]
  unfold inclRatio
  rw [Finset.prod_div_distrib, hconv m hk, hconv n (hk.trans hmn),
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  have hnk : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hk.trans hmn)).ne'
  field_simp

variable {Ω J : Type*} [Fintype Ω] [Fintype J]

theorem sum_pair_mul (a b : J → ℝ) :
    (∑ i : J, ∑ j : J, a i*b j) = (∑ i : J, a i)*(∑ j : J, b j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

theorem sum_pair_moment (f : J → Ω → ℝ) :
    (∑ i : J, ∑ j : J, ∑ ω : Ω, f i ω*f j ω) =
    ∑ ω : Ω, (∑ i : J, f i ω)^2 := by
  calc
    _ = ∑ i : J, ∑ ω : Ω, ∑ j : J, f i ω*f j ω := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ ω : Ω, ∑ i : J, ∑ j : J, f i ω*f j ω := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [sum_pair_mul, pow_two]

theorem cov_count (cov : J → J → ℝ) (overlap : J → J → Prop) [DecidableRel overlap]
    (D : ℕ) (hne : ∀ i j, ¬ overlap i j → cov i j ≤ 0)
    (hcap : ∀ i j, cov i j ≤ 1)
    (hdeg : ∀ i, ((univ : Finset J).filter (overlap i)).card ≤ D) :
    (∑ i : J, ∑ j : J, cov i j) ≤ (Fintype.card J : ℝ)*D := by
  calc
    _ ≤ ∑ i : J, ∑ j : J, (if overlap i j then 1 else 0 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : overlap i j
      · simpa [h] using hcap i j
      · simpa [h] using hne i j h
    _ ≤ ∑ _i : J, (D : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_boole]
      exact_mod_cast hdeg i
    _ = _ := by simp [nsmul_eq_mul]

noncomputable def covRaw (f : J → Ω → ℝ) (i j : J) : ℝ :=
  (Fintype.card Ω : ℝ)*(∑ ω, f i ω*f j ω) - (∑ ω, f i ω)*(∑ ω, f j ω)

theorem sum_covRaw (f : J → Ω → ℝ) :
    (∑ i : J, ∑ j : J, covRaw f i j) =
    (Fintype.card Ω : ℝ)*(∑ ω : Ω, (∑ i : J, f i ω)^2) -
      (∑ ω : Ω, ∑ i : J, f i ω)^2 := by
  unfold covRaw
  simp only [Finset.sum_sub_distrib]
  have h1 : (∑ i : J, ∑ j : J, (Fintype.card Ω : ℝ)*(∑ ω : Ω, f i ω*f j ω)) =
      (Fintype.card Ω : ℝ)*(∑ i : J, ∑ j : J, ∑ ω : Ω, f i ω*f j ω) := by
    simp only [Finset.mul_sum]
  have hs : (∑ i : J, ∑ ω : Ω, f i ω) = (∑ ω : Ω, ∑ i : J, f i ω) := by
    rw [Finset.sum_comm]
  rw [h1, sum_pair_moment, sum_pair_mul, hs, pow_two]

noncomputable def covNormalized (f : J → Ω → ℝ) (i j : J) : ℝ :=
  covRaw f i j / (Fintype.card Ω : ℝ)^2

theorem sum_covNormalized [Nonempty Ω] (f : J → Ω → ℝ) :
    (∑ i : J, ∑ j : J, covNormalized f i j) =
      (∑ ω : Ω, (∑ i : J, f i ω)^2) / (Fintype.card Ω : ℝ) -
      ((∑ ω : Ω, ∑ i : J, f i ω) / (Fintype.card Ω : ℝ))^2 := by
  unfold covNormalized
  simp_rw [← Finset.sum_div]
  rw [sum_covRaw]
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  field_simp [h] <;> ring

#print axioms sum_covRaw
#print axioms sum_covNormalized
#print axioms ratio_remove
#print axioms incl_disjoint
#print axioms choose_ratio
#print axioms inclRatio_choose
#print axioms sum_pair_moment
#print axioms cov_count

end FiniteGroupBirthday.Latin
