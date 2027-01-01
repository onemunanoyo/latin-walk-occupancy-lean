import FiniteGroupBirthday.Latin.Stronger.ExtremeUpperHazard

/-! # An explicit numerical envelope for the maximal load

These are finite inequalities. No asymptotic approximation or independence of
time steps appears: the generating function bound comes from prefix swaps.
-/

namespace FiniteGroupBirthday.Latin.ExtremeUpper
open ConditionalReservoir
open scoped BigOperators

variable {n : ℕ}

noncomputable def harmonicTail (n m : ℕ) : ℝ :=
  ∑ t ∈ Finset.range m, 1/((n-t : ℕ):ℝ)

theorem genBound_le_exp (n m : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    genBound n m q ≤ Real.exp ((q-1)*harmonicTail n m) := by
  induction m with
  | zero => simp [genBound,harmonicTail]
  | succ m ih =>
    have hz : 0 ≤ 1 + (q-1)/((n-m : ℕ):ℝ) :=
      add_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity))
    have hfactor : 1 + (q-1)/((n-m : ℕ):ℝ) ≤
        Real.exp ((q-1)/((n-m : ℕ):ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp ((q-1)/((n-m : ℕ):ℝ))
    calc
      genBound n (m+1) q = genBound n m q * (1 + (q-1)/((n-m : ℕ):ℝ)) := by
        simp only [genBound, Finset.prod_range_succ]
      _ ≤ Real.exp ((q-1)*harmonicTail n m) * Real.exp ((q-1)/((n-m : ℕ):ℝ)) :=
        mul_le_mul ih hfactor hz (Real.exp_pos _).le
      _ = Real.exp ((q-1)*harmonicTail n (m+1)) := by
        rw [← Real.exp_add]
        apply congrArg Real.exp
        simp only [harmonicTail, Finset.sum_range_succ]
        ring

/-- The crude uniform bound is useful specifically on the very short
    reversed prefix; denominators there stay close to n. -/
theorem harmonicTail_linear (n m : ℕ) (hm : m < n) :
    harmonicTail n m ≤ (m:ℝ)/((n-m : ℕ):ℝ) := by
  have hd : 0 < ((n-m : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  calc
    _ ≤ ∑ _t ∈ Finset.range m, 1/((n-m : ℕ):ℝ) := by
      unfold harmonicTail
      apply Finset.sum_le_sum
      intro t ht
      have htm := Finset.mem_range.mp ht
      apply one_div_le_one_div_of_le hd
      exact_mod_cast (show n-m ≤ n-t by omega)
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

/-- For the bulk, retain the varying denominator. Integrating the harmonic
    sum costs only log(n/r), not n/r. -/
theorem harmonicTail_log (n m : ℕ) (hm : m < n) :
    harmonicTail n m ≤ Real.log n - Real.log ((n-m : ℕ):ℝ) := by
  induction m with
  | zero => simp [harmonicTail]
  | succ m ih =>
    have hmn : m < n := by omega
    let d : ℝ := ((n-m : ℕ):ℝ)
    let e : ℝ := ((n-(m+1) : ℕ):ℝ)
    have hd : 0 < d := by
      change 0 < ((n-m : ℕ):ℝ)
      exact_mod_cast Nat.sub_pos_of_lt hmn
    have he : 0 < e := by
      change 0 < ((n-(m+1) : ℕ):ℝ)
      exact_mod_cast Nat.sub_pos_of_lt hm
    have hde : e+1=d := by
      change ((n-(m+1) : ℕ):ℝ)+1 = ((n-m : ℕ):ℝ)
      exact_mod_cast (show n-(m+1)+1 = n-m by omega)
    have hratio : e/d-1 = -(1/d) := by
      field_simp [hd.ne'] <;> linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos he hd)
    rw [hratio,Real.log_div he.ne' hd.ne'] at hlog
    have hinc : 1/d ≤ Real.log d-Real.log e := by linarith
    have hprev := ih hmn
    change harmonicTail n m ≤ Real.log n-Real.log d at hprev
    have hs : harmonicTail n (m+1)=harmonicTail n m + 1/d := by
      simp only [harmonicTail,Finset.sum_range_succ,d]
    rw [hs]
    change harmonicTail n m + 1/d ≤ Real.log n-Real.log e
    linarith

/-- Finite two-tilt inequality. Parameters q and u may be chosen separately
    on the forward prefix and reversed suffix. -/
theorem maximum_tail_exp (L : Schedule n) (r b ℓ : ℕ) (hr : 0 < r) (hrn : r < n)
    (q u : ℝ) (hq : 1 ≤ q) (hu : 1 ≤ u) :
    freq (fun π : Order n => ∃ v, b+ℓ+1 < visitCount L π n v) ≤
      (n:ℝ) * (Real.exp ((q-1) * (Real.log n - Real.log r)) / q^(b+1)) +
      (n:ℝ)^2 * (Real.exp ((u-1) * ((r:ℝ) / ((n-r:ℕ):ℝ))) / u^(ℓ+1)) := by
  have hcut : n-r < n := by omega
  have he := harmonicTail_log n (n-r) hcut
  rw [show n-(n-r)=r by omega] at he
  have hbulk := (genBound_le_exp n (n-r) q hq).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hq)))
  have hrev := (genBound_le_exp n r u hu).trans
    (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (harmonicTail_linear n r hrn) (sub_nonneg.mpr hu)))
  refine (maximum_tail_le L r b ℓ hrn.le q u hq hu).trans ?_
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hbulk (pow_nonneg (by linarith : 0 ≤ q) _)) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hrev (pow_nonneg (by linarith : 0 ≤ u) _)) (by positivity)

#print axioms maximum_tail_exp
end FiniteGroupBirthday.Latin.ExtremeUpper
