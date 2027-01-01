import FiniteGroupBirthday.Latin.Statement
import FiniteGroupBirthday.Latin.Histogram
import Mathlib.Probability.Distributions.Poisson

namespace FiniteGroupBirthday.Latin
open Set
variable {n : ℕ}

theorem poissonMass_hasSum (a : ℝ) (ha : 0 ≤ a) : HasSum (poissonMass a) 1 := by
  simpa [poissonMass, ProbabilityTheory.poissonPMFReal] using
    (ProbabilityTheory.poissonPMFRealSum (⟨a,ha⟩ : NNReal))

theorem poissonMass_nonneg (a : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    0 ≤ poissonMass a j := by unfold poissonMass; positivity

theorem poissonMass_mul_succ (a : ℝ) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * poissonMass a (j+1) = a * poissonMass a j := by
  unfold poissonMass
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((j+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp [h1,h2] <;> ring

theorem poissonMass_mean_hasSum (a : ℝ) (ha : 0 ≤ a) :
    HasSum (fun j : ℕ => (j : ℝ) * poissonMass a j) a := by
  have hs : HasSum (fun j : ℕ => ((j+1 : ℕ) : ℝ) * poissonMass a (j+1)) a := by
    simp_rw [poissonMass_mul_succ]
    simpa only [mul_one] using (poissonMass_hasSum a ha).mul_left a
  have hh := HasSum.zero_add (f := fun j : ℕ => (j : ℝ) * poissonMass a j) hs
  simpa using hh

theorem poissonMass_tail (a : ℝ) (ha : 0 ≤ a) (J : ℕ) :
    ((J : ℝ)+1) * (∑' j, ({k : ℕ | J < k} : Set ℕ).indicator (poissonMass a) j) ≤ a := by
  classical
  let B : Set ℕ := {k | J < k}
  change ((J : ℝ)+1) * (∑' j, B.indicator (poissonMass a) j) ≤ a
  have hsum := ((poissonMass_hasSum a ha).summable.indicator B).hasSum.mul_left ((J : ℝ)+1)
  apply hasSum_le _ hsum (poissonMass_mean_hasSum a ha)
  intro j
  by_cases hj : J < j
  · have hcast : (J : ℝ)+1 ≤ (j : ℝ) := by
      exact_mod_cast (show J+1 ≤ j by omega)
    simpa [B, Set.indicator, hj] using
      mul_le_mul_of_nonneg_right hcast (poissonMass_nonneg a ha j)
  · simp [B, Set.indicator, hj, mul_nonneg (Nat.cast_nonneg j) (poissonMass_nonneg a ha j)]

noncomputable def poissonEvent (a : ℝ) (B : Set ℕ) : ℝ :=
  ∑' j, B.indicator (poissonMass a) j

theorem poissonEvent_bounds (a : ℝ) (ha : 0 ≤ a) (B : Set ℕ) :
    0 ≤ poissonEvent a B ∧ poissonEvent a B ≤ 1 := by
  classical
  unfold poissonEvent
  constructor
  · apply tsum_nonneg
    intro j
    by_cases hj : j ∈ B <;> simp [Set.indicator, hj, poissonMass_nonneg a ha j]
  · have hs := poissonMass_hasSum a ha
    rw [← hs.tsum_eq]
    apply (hs.summable.indicator B).tsum_le_tsum _ hs.summable
    intro j
    by_cases hj : j ∈ B <;> simp [Set.indicator, hj, poissonMass_nonneg a ha j]

theorem poissonEvent_compl (a : ℝ) (ha : 0 ≤ a) (B : Set ℕ) :
    poissonEvent a Bᶜ = 1 - poissonEvent a B := by
  classical
  have hs := poissonMass_hasSum a ha
  have h : Bᶜ.indicator (poissonMass a) =
      fun j => poissonMass a j - B.indicator (poissonMass a) j := by
    funext j
    by_cases hj : j ∈ B <;> simp [Set.indicator,hj]
  unfold poissonEvent
  rw [h, hs.summable.tsum_sub (hs.summable.indicator B), hs.tsum_eq]

theorem poissonMass_scaled_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) :
    Real.exp (a-b) * poissonMass a j ≤ poissonMass b j := by
  unfold poissonMass
  calc
    _ = Real.exp ((a-b) + (-a)) * a^j / (j.factorial : ℝ) := by
      rw [Real.exp_add]
      ring
    _ = Real.exp (-b) * a^j / (j.factorial : ℝ) := by
      rw [show (a-b) + (-a) = -b by ring]
    _ ≤ _ := by
      have hp : a^j ≤ b^j := pow_le_pow_left₀ ha hab j
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)) (by positivity)

theorem poissonEvent_scaled_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (B : Set ℕ) :
    Real.exp (a-b) * poissonEvent a B ≤ poissonEvent b B := by
  classical
  have hA := (poissonMass_hasSum a ha).summable.indicator B
  have hB := (poissonMass_hasSum b (ha.trans hab)).summable.indicator B
  unfold poissonEvent
  apply hasSum_le _ (hA.hasSum.mul_left _) hB.hasSum
  intro j
  by_cases hj : j ∈ B
  · simpa [Set.indicator, hj] using poissonMass_scaled_le a b ha hab j
  · simp [Set.indicator,hj]

theorem poissonEvent_abs_sub_le_ordered (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (B : Set ℕ) :
    |poissonEvent a B - poissonEvent b B| ≤ b-a := by
  have h1 := poissonEvent_scaled_le a b ha hab B
  have h2 := poissonEvent_scaled_le a b ha hab Bᶜ
  rw [poissonEvent_compl a ha, poissonEvent_compl b (ha.trans hab)] at h2
  have hE := poissonEvent_bounds a ha B
  have hC : Real.exp (a-b) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (sub_nonpos.mpr hab)
  have hD : 1 - Real.exp (a-b) ≤ b-a := by linarith [Real.add_one_le_exp (a-b)]
  have hx := mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hE.2)
  have hy := mul_nonneg (sub_nonneg.mpr hC) hE.1
  rw [abs_le]
  constructor <;> nlinarith

theorem poissonEvent_abs_sub_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (B : Set ℕ) :
    |poissonEvent a B - poissonEvent b B| ≤ |a-b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    simpa only [neg_sub] using poissonEvent_abs_sub_le_ordered a b ha hab B
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_sub_comm]
    exact poissonEvent_abs_sub_le_ordered b a hb hba B

#print axioms poissonMass_hasSum
#print axioms poissonMass_mean_hasSum
#print axioms poissonMass_tail
#print axioms poissonEvent_abs_sub_le
end FiniteGroupBirthday.Latin
