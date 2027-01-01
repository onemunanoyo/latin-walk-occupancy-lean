import FiniteGroupBirthday.Latin.Stronger.ExtremeLowerFull

/-!
# Two scalar error terms, neither involving a factorial

At k just below log n / log log n the first term is the scarce-witness
term. The second is the long-gap approximation error. All numerical
constants are independent of the schedule and order.
-/

namespace FiniteGroupBirthday.Latin.Stronger.ExtremeLower
open Empirical
noncomputable section

def relError (n r : ℕ) : ℝ := (2:ℝ)^r * momentNumerator n r
def envelope (n r : ℕ) : ℝ := 335*(r:ℝ)^2*(4:ℝ)^r/Real.sqrt n

private theorem oneError_eq (n k : ℕ) :
    oneError n k = halfWeight k * relError n k := by
  unfold oneError halfWeight MomentLimit.powerWeight relError
  rw [div_pow, one_pow]
  have hfac : (k.factorial:ℝ) ≠ 0 := by positivity
  have hpow : (2:ℝ)^k ≠ 0 := by positivity
  field_simp [hfac,hpow] <;> ring

private theorem pairError_eq (n k : ℕ) :
    pairError n k = (halfWeight k)^2 * relError n (k+k) := by
  unfold pairError halfWeight MomentLimit.powerWeight relError
  simp only [div_pow, one_pow, pow_add]
  have hfac : (k.factorial:ℝ) ≠ 0 := by positivity
  have hpow : (2:ℝ)^k ≠ 0 := by positivity
  field_simp [hfac,hpow] <;> ring

private theorem relError_le {n r : ℕ} (hn : 0<n) (hr : 0<r) :
    relError n r ≤ envelope n r := by
  calc
    _ ≤ (2:ℝ)^r * (335*(r:ℝ)^2*(2:ℝ)^r / Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (momentNumerator_le hn hr) (by positivity)
    _ = _ := by
      unfold envelope
      rw [show (4:ℝ)^r = 2^r*2^r by rw [← mul_pow]; norm_num]
      ring

private theorem halfWeight_double_le (k : ℕ) : halfWeight (k+k) ≤ halfWeight k := by
  unfold halfWeight MomentLimit.powerWeight
  have hp : (1/2:ℝ)^(k+k) ≤ (1/2:ℝ)^k := by
    rw [pow_add]
    simpa using (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num) : (1/2:ℝ)^k ≤ 1)
      (by positivity : 0≤(1/2:ℝ)^k))
  have hf : (k.factorial:ℝ) ≤ ((k+k).factorial:ℝ) := by
    exact_mod_cast (Nat.factorial_le (show k≤k+k by omega))
  exact (div_le_div_of_nonneg_right hp (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hf)

private theorem scarceBound {n : ℕ} (hn : 0<n) (k : ℕ) :
    (16:ℝ)^k / ((n:ℝ)*halfWeight k) ≤ (32*(k:ℝ))^k/n := by
  unfold halfWeight MomentLimit.powerWeight
  rw [div_pow,one_pow]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfac : (k.factorial:ℝ) ≠ 0 := by positivity
  have hpow : (2:ℝ)^k ≠ 0 := by positivity
  calc
    _ = (32:ℝ)^k*(k.factorial:ℝ)/n := by
      rw [show (32:ℝ)^k = 16^k*2^k by rw [←mul_pow]; norm_num]
      field_simp [hn',hfac,hpow] <;> ring
    _ ≤ (32:ℝ)^k*(k:ℝ)^k/n := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.factorial_le_pow k)) (by positivity))
      (by positivity)
    _ = _ := by rw [mul_pow]

/-- Explicit, schedule-free lower-tail estimate. Requires only numerical
conditions on n,k; in particular k is not fixed before n varies. -/
theorem fullFailure_two_terms {n k : ℕ} (hk : 0<k)
    (hn1 : sizeCutoff (k-1)<n) (hn2 : sizeCutoff (k+k-1)<n)
    (hsmall : envelope n (k+k) ≤ 1) (L : Schedule n) :
    avg (fun π : Equiv.Perm (Fin n) =>
      if ∀ s, visitCount L π n s < k then (1:ℝ) else 0) ≤
      4*(32*(k:ℝ))^k/n + 3*envelope n (k+k) := by
  have hn : 0<n := (Nat.zero_le _).trans_lt hn1
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  let p := halfWeight k
  let E := envelope n (k+k)
  have hp : 0<p := by dsimp [p,halfWeight,MomentLimit.powerWeight]; positivity
  have hp2 : 0 < halfWeight (k+k) := by unfold halfWeight MomentLimit.powerWeight; positivity
  have hmono : envelope n k ≤ E := by
    dsimp [E,envelope]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast (show k≤k+k by omega)) 2)
      (by norm_num))
      (pow_le_pow_right₀ (by norm_num) (show k≤k+k by omega)) (by positivity) (by positivity)
  have he1 : relError n k ≤ E := (relError_le hn hk).trans hmono
  have he2 : relError n (k+k) ≤ E := relError_le hn (by omega)
  have ha : oneError n k ≤ p*E := by
    rw [oneError_eq]; exact mul_le_mul_of_nonneg_left he1 hp.le
  have ha1 : oneError n k ≤ p := by
    exact ha.trans (by simpa using (mul_le_mul_of_nonneg_left hsmall hp.le))
  have ha2 : oneError n (k+k) ≤ halfWeight (k+k) := by
    rw [oneError_eq]
    simpa using (mul_le_mul_of_nonneg_left (he2.trans hsmall) hp2.le)
  have hb : pairError n k ≤ p^2*E := by
    rw [pairError_eq]; exact mul_le_mul_of_nonneg_left he2 (sq_nonneg p)
  have hsum : halfWeight k + oneError n k + (halfWeight (k+k) + oneError n (k+k)) ≤ 4*p := by
    change p + oneError n k + (halfWeight (k+k) + oneError n (k+k)) ≤ 4*p
    linarith [halfWeight_double_le k,show halfWeight k=p from rfl]
  apply (fullFailure_le hk hn1 hn2 L).trans
  apply (div_le_iff₀ (sq_pos_of_pos hp)).2
  calc
    _ ≤ (16:ℝ)^k*(4*p)/n + p^2*E + (2*p)*(p*E) :=
      add_le_add (add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (by positivity)) hnR.le) hb)
        (mul_le_mul_of_nonneg_left ha (by positivity))
    _ = (4*((16:ℝ)^k/((n:ℝ)*p)) + 3*E)*p^2 := by
      field_simp [hnR.ne',hp.ne'] <;> ring
    _ ≤ (4*((32*(k:ℝ))^k/n) + 3*E)*p^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg p)
      exact add_le_add (mul_le_mul_of_nonneg_left (scarceBound hn k)
        (by norm_num : (0:ℝ) ≤ 4)) (le_refl (3*E))
    _ = _ := by ring

#print axioms fullFailure_two_terms
end
end FiniteGroupBirthday.Latin.Stronger.ExtremeLower
