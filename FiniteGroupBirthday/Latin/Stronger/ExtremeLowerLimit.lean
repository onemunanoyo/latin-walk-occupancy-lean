import FiniteGroupBirthday.Latin.Stronger.ExtremeLowerTwoTerms
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The sharp constant in the lower tail of the maximal load

Select a growing k just below (log n)/(log log n). The previously
proved second-moment bound has only two scalar terms. The computations
below bound them by decaying exponentials of log(n).
-/

namespace FiniteGroupBirthday.Latin.Stronger.ExtremeLower
open Filter Real Empirical ConditionalReservoir
noncomputable section
open Classical

def LowerClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 2 < N ∧
    ∀ n ≥ N, ∀ L : Schedule n,
      freq (fun σ : Equiv.Perm (Fin n) => ∀ v : Fin n,
        (visitCount L σ n v : ℝ) < (1-ε)*(log n / log (log n))) ≤ δ

private theorem frequency_as_average {X : Type*} [Fintype X] (P : X → Prop) :
    freq P = avg (fun x => if P x then (1:ℝ) else 0) := by
  classical
  unfold freq avg
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [Finset.sum_boole]

/-- A deliberately coarse estimate for the exceptional long-gap term. -/
private theorem poly_exp_bound (r : ℕ) : (r:ℝ)^2 * (4:ℝ)^r ≤ exp (6*(r:ℝ)) := by
  have hr : (r:ℝ) ≤ exp (r:ℝ) := by linarith [Real.add_one_le_exp (r:ℝ)]
  have h4 : (4:ℝ) ≤ exp 4 := by linarith [Real.add_one_le_exp (4:ℝ)]
  calc
    _ ≤ (exp (r:ℝ))^2 * (exp 4)^r :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2)
        (pow_le_pow_left₀ (by norm_num) h4 r) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1 <;> push_cast <;> ring

private theorem lower_estimate {n : ℕ} (hn : 0<n) (L : Schedule n)
    (c ε : ℝ) (hc : 0<c) (hc8 : c≤1/8) (hε : 4*c≤ε)
    (ht : 0 < log (n:ℝ)) (hy : 48 ≤ log (log (n:ℝ)))
    (h32 : log 32 ≤ c*log (log (n:ℝ)))
    (hh : 1 ≤ c*(log (n:ℝ)/log (log (n:ℝ))))
    (hs : (100:ℝ) ≤ sqrt n) (hsmall : 335*exp (-log (n:ℝ)/4) ≤ 1) :
    freq (fun σ : Equiv.Perm (Fin n) => ∀ v : Fin n,
      (visitCount L σ n v : ℝ) < (1-ε)*(log (n:ℝ)/log (log (n:ℝ)))) ≤
      4*exp (-c*log (n:ℝ)) + 1005*exp (-log (n:ℝ)/4) := by
  let t := log (n:ℝ)
  let y := log t
  let h := t/y
  let k := ⌊(1-2*c)*h⌋₊
  change 0<t at ht
  change 48≤y at hy
  change log 32 ≤ c*y at h32
  change 1≤c*h at hh
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hy0 : 0<y := by linarith
  have hh0 : 0<h := div_pos ht hy0
  have hhy : h*y=t := div_mul_cancel₀ _ hy0.ne'
  have htheta : 0≤1-2*c := by linarith
  have hkHi : (k:ℝ)≤(1-2*c)*h := Nat.floor_le (mul_nonneg htheta hh0.le)
  have hkLo : (1-2*c)*h < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkh : (k:ℝ)≤h := hkHi.trans (by nlinarith [mul_nonneg hc.le hh0.le])
  have hkp : 0<(k:ℝ) := by
    have hz := mul_nonneg (show 0≤1-4*c by linarith) hh0.le
    nlinarith only [hkLo,hz,hh]
  have hk : 0<k := by exact_mod_cast hkp
  have hkMin : (1-ε)*h ≤ (k:ℝ) := by
    have hz := mul_nonneg (sub_nonneg.mpr hε) hh0.le
    nlinarith only [hz,hh,hkLo]
  have hky : (k:ℝ)*y ≤ (1-2*c)*t := by
    calc
      _ ≤ ((1-2*c)*h)*y := mul_le_mul_of_nonneg_right hkHi hy0.le
      _ = _ := by rw [mul_assoc,hhy]
  have hkyt : (k:ℝ)*y ≤ t := by
    calc
      _ ≤ h*y := mul_le_mul_of_nonneg_right hkh hy0.le
      _ = _ := hhy
  have hkt : (k:ℝ) ≤ t := by nlinarith only [hkyt,mul_nonneg hkp.le (show 0≤y-1 by linarith)]
  have hlog : (k:ℝ)*(log 32 + y) ≤ (1-c)*t := by
    have hl := mul_le_mul_of_nonneg_left h32 hkp.le
    have hcy := mul_le_mul_of_nonneg_left hkyt hc.le
    nlinarith only [hl,hcy,hky]
  have het : exp t = (n:ℝ) := Real.exp_log hnR
  have hey : exp y = t := Real.exp_log ht
  have hsqrt : sqrt (n:ℝ) = exp (t/2) := by
    have he2 : (exp (t/2))^2 = (n:ℝ) := by
      rw [pow_two, ← Real.exp_add, show t/2+t/2=t by ring, het]
    calc
      _ = sqrt ((exp (t/2))^2) := congrArg sqrt he2.symm
      _ = _ := Real.sqrt_sq (Real.exp_pos _).le
  have hpower : (32*(k:ℝ))^k ≤ exp ((1-c)*t) := by
    have hb : 32*(k:ℝ) ≤ exp (log 32+y) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<32),hey]
      exact mul_le_mul_of_nonneg_left hkt (by norm_num)
    calc
      _ ≤ (exp (log 32+y))^k := pow_le_pow_left₀ (by positivity) hb k
      _ = exp ((k:ℝ)*(log 32+y)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  have hscarce : (32*(k:ℝ))^k/(n:ℝ) ≤ exp (-c*t) := calc
    _ ≤ exp ((1-c)*t)/(n:ℝ) := div_le_div_of_nonneg_right hpower hnR.le
    _ = _ := by rw [← het, ← Real.exp_sub]; congr 1 <;> ring
  have hearg : 6*((k+k:ℕ):ℝ) ≤ t/4 := by
    push_cast
    nlinarith only [hkyt,mul_nonneg hkp.le (show 0≤y-48 by linarith)]
  have hepoly : ((k+k:ℕ):ℝ)^2 * (4:ℝ)^(k+k) ≤ exp (t/4) :=
    (poly_exp_bound (k+k)).trans (Real.exp_le_exp.mpr hearg)
  have hR2 : ((k+k:ℕ):ℝ)^2 ≤ sqrt (n:ℝ) := calc
    _ ≤ ((k+k:ℕ):ℝ)^2 * (4:ℝ)^(k+k) := by
      simpa using (mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=k+k) (by norm_num : (1:ℝ)≤4))
        (sq_nonneg (((k+k:ℕ):ℝ))))
    _ ≤ exp (t/4) := hepoly
    _ ≤ exp (t/2) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := hsqrt.symm
  have hCutR : 12 + 64*((k+k:ℕ):ℝ)^2 < (n:ℝ) := by
    have hz := mul_nonneg (show 0 ≤ sqrt (n:ℝ)-100 by linarith) (Real.sqrt_nonneg (n:ℝ))
    nlinarith only [hz,hs,hR2,Real.sq_sqrt hnR.le]
  have hCut : 12+64*(k+k)^2 < n := by exact_mod_cast hCutR
  have hN2 : sizeCutoff (k+k-1)<n := by
    rw [sizeCutoff,show k+k-1+1 = k+k by omega]
    convert hCut using 1 <;> ring
  have hN1 : sizeCutoff (k-1)<n := by
    apply lt_of_le_of_lt _ hN2
    unfold sizeCutoff
    gcongr <;> omega
  have he : envelope n (k+k) ≤ 335*exp (-t/4) := by
    calc
      _ = 335*(((k+k:ℕ):ℝ)^2*(4:ℝ)^(k+k))/sqrt n := by unfold envelope; ring
      _ ≤ 335*exp (t/4)/sqrt n := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hepoly (by norm_num)) (Real.sqrt_nonneg _)
      _ = _ := by rw [hsqrt, mul_div_assoc, ←Real.exp_sub]; congr 2 <;> ring
  have hfinite := fullFailure_two_terms hk hN1 hN2 (he.trans hsmall) L
  rw [frequency_as_average]
  have hinc : avg (fun σ : Equiv.Perm (Fin n) => if ∀ v : Fin n,
      (visitCount L σ n v : ℝ) < (1-ε)*h then (1:ℝ) else 0) ≤
      avg (fun σ : Equiv.Perm (Fin n) => if ∀ v, visitCount L σ n v < k then (1:ℝ) else 0) := by
    apply avg_mono
    intro σ
    by_cases hσ : ∀ v : Fin n, (visitCount L σ n v : ℝ) < (1-ε)*h
    · have hσ' : ∀ v, visitCount L σ n v < k := fun v => by exact_mod_cast ((hσ v).trans_le hkMin)
      simp [hσ,hσ']
    · simp only [hσ, if_false]; split_ifs <;> norm_num
  have hbound : 4*(32*(k:ℝ))^k/(n:ℝ) + 3*envelope n (k+k) ≤
      4*exp (-c*t) + 1005*exp (-t/4) := by
    calc
      _ = 4*((32*(k:ℝ))^k/(n:ℝ)) + 3*envelope n (k+k) := by ring
      _ ≤ 4*exp (-c*t) + 3*(335*exp (-t/4)) :=
        add_le_add (mul_le_mul_of_nonneg_left hscarce (by norm_num : (0:ℝ)≤4))
          (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤3))
      _ = _ := by ring
  -- The frequency bridge uses classical decidability; the finite average
  -- may use decidability of a universal proposition over Fin n instead.
  -- Both indicators agree pointwise, regardless of their decision instances.
  refine le_trans ?_ ((hinc.trans hfinite).trans hbound)
  apply avg_mono
  intro σ
  have hsame (P : Prop) (d₁ d₂ : Decidable P) :
      @ite ℝ P d₁ 1 0 ≤ @ite ℝ P d₂ 1 0 := by
    have hd : d₁ = d₂ := Subsingleton.elim _ _
    rw [hd] <;> exact le_rfl
  exact hsame _ _ _

/-- The probability that every site lies below (1−ε)log n/loglog n
tends to zero, uniformly in the entire deterministic Latin schedule. -/
theorem lowerClaim : LowerClaim := by
  intro ε hε δ hδ
  let c : ℝ := min (ε/4) (1/8)
  have hc : 0<c := lt_min (by positivity) (by norm_num)
  have hc8 : c≤1/8 := min_le_right _ _
  have hcε : 4*c≤ε := by have h : c≤ε/4 := min_le_left _ _; linarith
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => log (log (n:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  have hh' := ((Real.tendsto_exp_div_pow_atTop 1).comp hy).eventually_ge_atTop (1/c)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ L : Schedule n,
      freq (fun σ : Equiv.Perm (Fin n) => ∀ v : Fin n,
        (visitCount L σ n v : ℝ) < (1-ε)*(log (n:ℝ)/log (log (n:ℝ)))) ≤ δ := by
    filter_upwards [eventually_ge_atTop (10000:ℕ),ht.eventually_ge_atTop 1,
        hy.eventually_ge_atTop 48,hy.eventually_ge_atTop (log 32/c),hh',
        ht.eventually_ge_atTop (-log (δ/8)/c),
        ht.eventually_ge_atTop (-4*log (min (δ/2010) (1/335)))] with
        n hn htn hyn h32 hH hδ1 hδ2
    have hnR : (10000:ℝ)≤n := by exact_mod_cast hn
    have htn' : 0 < log (n:ℝ) := by change 1≤log (n:ℝ) at htn; linarith
    change 48 ≤ log (log (n:ℝ)) at hyn
    change log 32/c ≤ log (log (n:ℝ)) at h32
    change 1/c ≤ exp (log (log (n:ℝ))) / (log (log (n:ℝ)))^1 at hH
    rw [Real.exp_log htn',pow_one] at hH
    change -log (δ/8)/c ≤ log (n:ℝ) at hδ1
    change -4*log (min (δ/2010) (1/335)) ≤ log (n:ℝ) at hδ2
    have hs : (100:ℝ)≤sqrt n := by
      have := Real.sqrt_le_sqrt hnR
      norm_num at this
      exact this
    have hx : exp (-c*log (n:ℝ)) ≤ δ/8 := by
      rw [← Real.exp_log (by positivity : 0<δ/8)]
      apply Real.exp_le_exp.mpr
      nlinarith only [(div_le_iff₀ hc).1 hδ1]
    have hm : 0 < min (δ/2010) (1/335:ℝ) := lt_min (by positivity) (by norm_num)
    have hx' : exp (-log (n:ℝ)/4) ≤ min (δ/2010) (1/335) := by
      rw [← Real.exp_log hm]
      exact Real.exp_le_exp.mpr (by linarith only [hδ2])
    intro L
    apply (lower_estimate (by omega) L c ε hc hc8 hcε htn' hyn
      (by simpa [mul_comm] using (div_le_iff₀ hc).1 h32)
      (by simpa [mul_comm] using (div_le_iff₀ hc).1 hH) hs
      (by linarith only [hx'.trans (min_le_right _ _)])).trans
    linarith only [hx,hx'.trans (min_le_left _ _)]
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  exact ⟨max N 3, by omega, fun n hn => hN n ((le_max_left _ _).trans hn)⟩

#print axioms lowerClaim
end
end FiniteGroupBirthday.Latin.Stronger.ExtremeLower
