import FiniteGroupBirthday.Latin.Stronger.ExtremeLowerSecondMoment

/-!
# A finite maximum-load lower-tail estimate for arbitrary schedules

There are no probabilistic input assumptions. For a given sample size n
the caller can choose any order k for which the two explicit size checks
hold. The remaining limiting step is scalar asymptotic analysis.
-/

open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.ExtremeLower
open Empirical SeparatedTimes
noncomputable section

/-- The numerator of the absolute mixed-moment error of positive order R. -/
def momentNumerator (n R : ℕ) : ℝ :=
  gapError n (R-1) +
    (((3*R+4*R^2:ℕ):ℝ)*((2:ℝ)^R+1)+(R:ℝ)^2)/n

def halfWeight (k : ℕ) : ℝ := MomentLimit.powerWeight (1/2) k
def oneError (n k : ℕ) : ℝ := momentNumerator n k / (k.factorial:ℝ)
def pairError (n k : ℕ) : ℝ :=
  momentNumerator n (k+k) / ((k.factorial:ℝ)*(k.factorial:ℝ))

private theorem mixed_by_order {I : Type*} [Fintype I] {n R : ℕ}
    (hR : 0<R) (hn : sizeCutoff (R-1) < n)
    (L : Schedule n) (v : I ↪ Fin n) (a : I → ℕ) (ha : (∑ i, a i) = R) :
    |avg (fun π => ∏ i, ((visitCount L π (n/2) (v i)).choose (a i):ℝ)) -
      ∏ i, halfWeight (a i)| ≤ momentNumerator n R / (∏ i, ((a i).factorial:ℝ)) := by
  classical
  have hslot : R-1+1 = R := by omega
  have hcard : Fintype.card (Fin (R-1+1)) = Fintype.card (Slots a) := by
    simp [Fintype.card_sigma, hslot, ha]
  let num : Fin (R-1+1) ≃ Slots a := Fintype.equivOfCardEq hcard
  simpa only [avg, momentNumerator, halfWeight, hslot] using mixed_error_half hn L v a num

theorem one_error {n k : ℕ} (hk : 0<k) (hn : sizeCutoff (k-1)<n)
    (L : Schedule n) (s : Fin n) :
    |avg (fun π => witnesses L (n/2) k π s) - halfWeight k| ≤ oneError n k := by
  classical
  let v : Unit ↪ Fin n := ⟨fun _ => s, fun _ _ _ => Subsingleton.elim _ _⟩
  have h := mixed_by_order hk hn L v (fun _ => k) (by simp)
  simpa [v, witnesses, oneError] using h

theorem pair_error {n k : ℕ} (hk : 0<k) (hn : sizeCutoff (k+k-1)<n)
    (L : Schedule n) {s t : Fin n} (hst : s ≠ t) :
    |avg (fun π => witnesses L (n/2) k π s * witnesses L (n/2) k π t) -
       (halfWeight k)^2| ≤ pairError n k := by
  classical
  let v : Fin 2 ↪ Fin n := ⟨![s,t], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have h := mixed_by_order (by omega : 0<k+k) hn L v (fun _ => k)
    (by simp [two_mul])
  simpa [v, witnesses, pairError, Fin.prod_univ_two, pow_two] using h

/-- Probability that every site's half-time load is strictly less than k.
It upper-bounds the same failure event at full time, since loads only grow. -/
def lowerFailure (n k : ℕ) (L : Schedule n) : ℝ :=
  avg (fun π : Equiv.Perm (Fin n) =>
    if ∀ s, visitCount L π (n/2) s < k then (1:ℝ) else 0)

/-- All parameters are explicit, including the order-dependent cutoff.
The one-site and distinct-site comparisons are proved for the actual
permutation model, rather than assumed. -/
theorem finite_lower_bound {n k : ℕ} (hk : 0<k)
    (hn1 : sizeCutoff (k-1)<n) (hn2 : sizeCutoff (k+k-1)<n) (L : Schedule n) :
    lowerFailure n k L * (halfWeight k)^2 ≤
      (16:ℝ)^k*(halfWeight k + oneError n k +
                  (halfWeight (k+k) + oneError n (k+k)))/n +
      pairError n k + 2*halfWeight k*oneError n k := by
  have hn : 0<n := (Nat.zero_le _).trans_lt hn1
  have hp : 0 ≤ halfWeight k := by
    unfold halfWeight MomentLimit.powerWeight; positivity
  have hb : 0 ≤ pairError n k := by
    unfold pairError momentNumerator gapError gapConstant; positivity
  apply no_witness_of_moments L hn (n/2) k (halfWeight k) (oneError n k)
    (pairError n k) _ hp hb
  · intro s
    linarith [(abs_le.mp (one_error hk hn1 L s)).1]
  · intro s t hst
    linarith [(abs_le.mp (pair_error hk hn2 L hst)).2]
  · intro s
    apply (diagonal_le L (n/2) k s).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (by linarith [(abs_le.mp (one_error hk hn1 L s)).2])
      (by linarith [(abs_le.mp (one_error (by omega : 0<k+k) hn2 L s)).2])

#print axioms finite_lower_bound
end
end FiniteGroupBirthday.Latin.Stronger.ExtremeLower
