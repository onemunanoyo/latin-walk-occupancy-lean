import FiniteGroupBirthday.Latin.ExactPMF
import FiniteGroupBirthday.Latin.Statement

/-! If the mixed binomial moments of two variables on changing finite
sample spaces converge to the product Poisson binomial moments, each
joint atom converges to the product Poisson mass. This is a reduction:
it does NOT assert the joint-hit estimates or the input moment limits
for any particular walk. -/

open Filter Topology Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.MomentLimit
noncomputable section

def powerWeight (a : ℝ) (r : ℕ) : ℝ := a^r / (r.factorial : ℝ)

private theorem factChoose (j q : ℕ) :
    ((j+q).choose j : ℝ) * (q.factorial : ℝ) * (j.factorial : ℝ) =
      ((j+q).factorial : ℝ) := by
  have h : (j+q).choose j * q.factorial * j.factorial = (j+q).factorial := by
    simpa only [Nat.add_comm q j] using Nat.add_choose_mul_factorial_mul_factorial q j
  exact_mod_cast h

theorem shift_weight (a : ℝ) (j q : ℕ) :
    ((j+q).choose j : ℝ) * powerWeight a (j+q) =
      powerWeight a j * powerWeight a q := by
  unfold powerWeight
  rw [pow_add, ← mul_div_assoc, div_mul_div_comm]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  rw [← factChoose j q]
  ring

/-- Convolution of the UNNORMALIZED Poisson weights; no division by a
mean is used, so the zero-mean endpoint is valid too. -/
theorem convolution (a b : ℝ) (r : ℕ) :
    (∑ u ∈ antidiagonal r, powerWeight a u.1 * powerWeight b u.2) =
      powerWeight (a+b) r := by
  unfold powerWeight
  rw [(Commute.all a b).add_pow' r, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  rintro ⟨s,t⟩ hu
  have hst : s+t=r := Finset.mem_antidiagonal.mp hu
  subst r
  simp only [nsmul_eq_mul, div_mul_div_comm]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  rw [← factChoose s t]
  ring

/-- The limit of the shifted, total-order Bonferroni coefficient. -/
theorem coeff_value (a b : ℝ) (j k r : ℕ) :
    (∑ u ∈ antidiagonal r,
      ((j+u.1).choose j : ℝ) * ((k+u.2).choose k : ℝ) *
      (powerWeight a (j+u.1) * powerWeight b (k+u.2))) =
    (powerWeight a j * powerWeight b k) * powerWeight (a+b) r := by
  calc
    _ = ∑ u ∈ antidiagonal r, (powerWeight a j * powerWeight b k) *
        (powerWeight a u.1 * powerWeight b u.2) := by
      apply Finset.sum_congr rfl
      intro u _
      calc
        _ = (((j+u.1).choose j : ℝ) * powerWeight a (j+u.1)) *
            (((k+u.2).choose k : ℝ) * powerWeight b (k+u.2)) := by ring
        _ = _ := by rw [shift_weight, shift_weight]; ring
    _ = _ := by rw [← Finset.mul_sum, convolution]

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

theorem coeff_limit
    (w : (i : ι) → Ω i → ℝ) (X Y : (i : ι) → Ω i → ℕ)
    (a b : ℝ)
    (h : ∀ s t : ℕ, Tendsto (fun i => Exact.mixed (w i) (X i) (Y i) s t)
      l (𝓝 (powerWeight a s * powerWeight b t))) (j k r : ℕ) :
    Tendsto (fun i => Exact.coeff (w i) (X i) (Y i) j k r) l
      (𝓝 ((powerWeight a j * powerWeight b k) * powerWeight (a+b) r)) := by
  simp only [Exact.coeff_expand]
  rw [← coeff_value]
  apply tendsto_finset_sum
  intro u _
  exact (h (j+u.1) (k+u.2)).const_mul
    (((j+u.1).choose j : ℝ) * ((k+u.2).choose k : ℝ))

/-- Joint Poisson point masses, with all requirements on the input
finite laws visible in the type. The uniform-walk application still
has to prove the input mixed moments using its actual hit events. -/
theorem exactPMF_limit_of_mixed
    (w : (i : ι) → Ω i → ℝ) (X Y : (i : ι) → Ω i → ℕ)
    (hw : ∀ i x, 0 ≤ w i x) (a b : ℝ)
    (h : ∀ s t : ℕ, Tendsto (fun i => Exact.mixed (w i) (X i) (Y i) s t)
      l (𝓝 (powerWeight a s * powerWeight b t))) (j k : ℕ) :
    Tendsto (fun i => Exact.exactPMF (w i) (X i) (Y i) j k) l
      (𝓝 (poissonMass a j * poissonMass b k)) := by
  have hz : -(a+b) = -a + -b := by ring
  have he : (powerWeight a j * powerWeight b k) * Real.exp (-(a+b)) =
      poissonMass a j * poissonMass b k := by
    rw [hz, Real.exp_add]
    unfold powerWeight poissonMass
    ring
  rw [← he]
  apply Exact.weighted_exp_limit
      (fun i r => Exact.coeff (w i) (X i) (Y i) j k r)
      (fun i => Exact.exactPMF (w i) (X i) (Y i) j k)
      (powerWeight a j * powerWeight b k) (a+b)
  · intro r
    exact coeff_limit w X Y a b h j k r
  · intro K i
    exact Exact.exactPMF_remainder (w i) (X i) (Y i) (hw i) j k K

#print axioms shift_weight
#print axioms convolution
#print axioms coeff_limit
#print axioms exactPMF_limit_of_mixed
end
end FiniteGroupBirthday.Latin.MomentLimit
