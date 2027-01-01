import FiniteGroupBirthday.Latin.Stronger.ExtremeLowerFinite

/-! The full-time event and the elementary scalar envelope of its source moments. -/
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.ExtremeLower
open Empirical
noncomputable section

/-- Simplify the explicit constants to a bound usable at growing order:
the implicit constant is absolute, not a function of R. -/
theorem momentNumerator_le {n R : ℕ} (hn : 0<n) (hR : 0<R) :
    momentNumerator n R ≤ 335 * (R:ℝ)^2 * (2:ℝ)^R / Real.sqrt n := by
  cases R with
  | zero => omega
  | succ r =>
    let T : ℝ := (r:ℝ)+1
    let A : ℝ := (2:ℝ)^(r+1)
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have hpos : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hs1 : (1:ℝ)≤Real.sqrt (n:ℝ) := by simpa using Real.sqrt_le_sqrt hn1
    have hs : Real.sqrt (n:ℝ) ≤ n := by
      nlinarith [Real.sq_sqrt (by positivity : 0≤(n:ℝ)),
        mul_nonneg hpos.le (sub_nonneg.mpr hs1)]
    have hT : 1 ≤ T := by dsimp [T]; linarith [Nat.cast_nonneg (α:=ℝ) r]
    have hA : 1 ≤ A := by
      change 1 ≤ (2:ℝ)^(r+1)
      exact one_le_pow₀ (by norm_num)
    have hTnon : 0 ≤ T := by linarith
    have hAnon : 0 ≤ A := by linarith
    have hT2 : T ≤ T^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ T) (sub_nonneg.mpr hT)]
    have hTA : T*A ≤ T^2*A := mul_le_mul_of_nonneg_right hT2 (by linarith)
    have hA2 : T^2 ≤ T^2*A := by
      simpa using (mul_le_mul_of_nonneg_left hA (sq_nonneg T))
    have hg : 2*gapConstant r ≤ 320*T^2*A := calc
      _ = 2*(96*T*A+32*T^2*A+32*T^2) := by
        dsimp [gapConstant,T,A]
        push_cast
        simp only [pow_succ]
        ring
      _ ≤ _ := by linarith
    have hshort : (3*T+4*T^2)*(A+1)+T^2 ≤ 15*T^2*A := by
      have h := mul_le_mul (by linarith : 3*T+4*T^2 ≤ 7*T^2)
        (by linarith : A+1≤2*A) (by linarith) (by positivity)
      nlinarith only [h,hA2]
    have hshort' : (3*T+4*T^2)*(A+1)+T^2 ≥ 0 := by positivity
    have hsN : ((3*T+4*T^2)*(A+1)+T^2)/(n:ℝ) ≤ 15*T^2*A / Real.sqrt n :=
      (div_le_div_of_nonneg_left hshort' hpos hs).trans
        (div_le_div_of_nonneg_right hshort hpos.le)
    calc
      momentNumerator n (r+1) =
          2*gapConstant r / Real.sqrt n + ((3*T+4*T^2)*(A+1)+T^2)/(n:ℝ) := by
            simp [momentNumerator, gapError, T, A, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      _ ≤ 320*T^2*A/Real.sqrt n + 15*T^2*A/Real.sqrt n :=
        add_le_add (div_le_div_of_nonneg_right hg hpos.le) hsN
      _ = _ := by dsimp [T,A]; push_cast; ring

/-- No independence claim is used to pass from floor(n/2) to n: on
each individual permutation every site's load is nondecreasing. -/
theorem fullFailure_le_half {n k : ℕ} (L : Schedule n) :
    avg (fun π : Equiv.Perm (Fin n) =>
      if ∀ s, visitCount L π n s < k then (1:ℝ) else 0) ≤ lowerFailure n k L := by
  classical
  apply avg_mono
  intro π
  have hm (s : Fin n) : visitCount L π (n/2) s ≤ visitCount L π n s := by
    unfold visitCount
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,hf⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.div_le_self n 2)), hf⟩
  by_cases h : ∀ s, visitCount L π n s < k
  · have hhalf : ∀ s, visitCount L π (n/2) s < k := fun s => (hm s).trans_lt (h s)
    simp [h,hhalf]
  · simp only [h, if_false]; split_ifs <;> norm_num

/-- An entirely scalar sufficient bound for the actual full-time
lower failure probability, finite n and variable k. -/
theorem fullFailure_le {n k : ℕ} (hk : 0<k) (hn1 : sizeCutoff (k-1)<n)
    (hn2 : sizeCutoff (k+k-1)<n) (L : Schedule n) :
    avg (fun π : Equiv.Perm (Fin n) =>
      if ∀ s, visitCount L π n s < k then (1:ℝ) else 0) ≤
      ((16:ℝ)^k*(halfWeight k + oneError n k +
                  (halfWeight (k+k) + oneError n (k+k)))/n +
       pairError n k + 2*halfWeight k*oneError n k) / (halfWeight k)^2 := by
  apply (fullFailure_le_half L).trans
  apply (le_div_iff₀ (show 0 < (halfWeight k)^2 by
    unfold halfWeight MomentLimit.powerWeight; positivity)).2
  exact finite_lower_bound hk hn1 hn2 L

#print axioms momentNumerator_le
#print axioms fullFailure_le
end
end FiniteGroupBirthday.Latin.Stronger.ExtremeLower
