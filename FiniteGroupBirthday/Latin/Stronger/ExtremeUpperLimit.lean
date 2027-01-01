import FiniteGroupBirthday.Latin.Stronger.ExtremeUpperEnvelope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Uniform upper bound for the largest visit count

Split the walk with a reserve of order n/(log n)^K. A moderate tilt for
the long part preserves the leading constant 1. A much larger tilt for
the reversed short part pays for the union over possible starting points.
The rounding of the reserve is upwards; both visit budgets are rounded down.
-/

namespace FiniteGroupBirthday.Latin.ExtremeUpper

open Filter Real ConditionalReservoir

private theorem freq_mono_event {X : Type*} [Finite X] (P Q : X → Prop)
    (h : ∀ x, P x → Q x) : freq P ≤ freq Q := by
  let f : {x : X // P x} → {x : X // Q x} := fun x => ⟨x.1, h x.1 x.2⟩
  have hf : Function.Injective f := fun x y he => Subtype.ext (congrArg (fun z : {z : X // Q z} => z.val) he)
  unfold freq
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective f hf

private lemma absorb_linear (c K : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, K*y ≤ c*exp (c*y) := by
  have hm : Tendsto (fun y : ℝ => c*y) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have h := ((Real.tendsto_exp_div_pow_atTop 1).comp hm).eventually_ge_atTop (K/(c*c))
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with y hy hypos
  change K/(c*c) ≤ exp (c*y)/(c*y)^1 at hy
  rw [pow_one, div_le_div_iff₀ (mul_pos hc hc) (mul_pos hc hypos)] at hy
  apply (mul_le_mul_iff_left₀ hc).mp
  nlinarith only [hy]

private lemma exp_normalize (x y z : ℝ) (k : ℕ) :
    exp x * (exp y / exp z ^ k) = exp (x+y-(k:ℝ)*z) := by
  rw [← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add]
  congr 1 <;> ring

/-- A deterministic parameter choice for the finite envelope. The hypotheses
on the iterated logarithm hold eventually for each fixed slack c. -/
private theorem two_tilt_estimate {n : ℕ} (hn : 0 < n) (L : Schedule n)
    (c K ε : ℝ) (hc : 0 < c) (hc8 : c ≤ 1/8) (heps : 8*c ≤ ε)
    (hK : c*K=4) (hy1 : 1 ≤ log (log (n:ℝ)))
    (hg : K*log (log (n:ℝ)) ≤ c*exp (c*log (log (n:ℝ)))) :
    freq (fun σ : Equiv.Perm (Fin n) => ∃ v : Fin n,
      (1+ε)*(log (n:ℝ)/log (log (n:ℝ))) < (visitCount L σ n v : ℝ)) ≤
      exp (-c*log (n:ℝ)) + exp (4-2*log (n:ℝ)) := by
  let t := log (n:ℝ)
  let y := log t
  let m := t/y
  let q := exp ((1-c)*y)
  let u := exp (K*y)
  let w := exp (t-K*y)
  let r := ⌈w⌉₊
  let b := ⌊(1+4*c)*m⌋₊
  let l := ⌊c*m⌋₊
  change 1 ≤ y at hy1
  change K*y ≤ c*exp (c*y) at hg
  change freq (fun σ : Equiv.Perm (Fin n) => ∃ v : Fin n,
    (1+ε)*m < (visitCount L σ n v : ℝ)) ≤ exp (-c*t)+exp (4-2*t)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hEt : exp t = (n:ℝ) := Real.exp_log hnR
  have ht0 : 0 < t := by
    by_contra! h
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have ht' : 0 ≤ t := Real.log_nonneg hn1
    have hzero : t = 0 := le_antisymm h ht'
    change 1 ≤ log t at hy1
    norm_num [hzero] at hy1
  have hEy : exp y = t := Real.exp_log ht0
  have hy0 : 0 < y := by linarith
  have hm0 : 0 ≤ m := (div_pos ht0 hy0).le
  have hmy : m*y=t := div_mul_cancel₀ _ hy0.ne'
  have hK4 : 4 ≤ K := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_left h hc
    nlinarith only [h', hK, hc8]
  have hKy : 4 ≤ K*y := by
    calc
      4 ≤ K := hK4
      _ = K*1 := by ring
      _ ≤ K*y := mul_le_mul_of_nonneg_left hy1 (by linarith)
  have hcy : c*y ≤ y := by nlinarith only [mul_nonneg (show 0 ≤ 1-c by linarith) hy0.le]
  have hKt : K*y ≤ c*t := hg.trans (mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr hcy).trans_eq hEy) hc.le)
  have hKy_t : K*y ≤ t := hKt.trans (by nlinarith only [mul_nonneg (show 0 ≤ 1-c by linarith) ht0.le])
  have hyKt : y ≤ K*y := by nlinarith only [mul_nonneg (show 0 ≤ K-1 by linarith) hy0.le]
  have hcm : 1 ≤ c*m := by
    have h : (1:ℝ) ≤ (c*t)/y := (le_div_iff₀ hy0).2 (by linarith only [hyKt,hKt])
    simpa only [m, mul_div_assoc] using h
  have hq1 : 1 ≤ q := by
    change 1 ≤ exp _
    exact Real.one_le_exp (by exact mul_nonneg (by linarith) hy0.le)
  have hu4 : 4 ≤ u := by
    have h := Real.add_one_le_exp (K*y)
    change 4 ≤ exp (K*y)
    linarith only [hKy, h]
  have hw1 : 1 ≤ w := Real.one_le_exp (sub_nonneg.mpr hKy_t)
  have hwu : w*u = (n:ℝ) := by
    change exp (t-K*y)*exp (K*y) = _
    rw [← Real.exp_add, sub_add_cancel, hEt]
  have hwr : w ≤ (r:ℝ) := Nat.le_ceil _
  have hr2w : (r:ℝ) ≤ 2*w := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ w by linarith)
    change (r:ℝ) < w+1 at h
    linarith only [hw1,h]
  have hrR : 0 < (r:ℝ) := by linarith only [hw1,hwr]
  have hru : (r:ℝ)*u ≤ 2*(n:ℝ) := by
    calc
      (r:ℝ)*u ≤ (2*w)*u := mul_le_mul_of_nonneg_right hr2w (by linarith)
      _ = 2*(n:ℝ) := by rw [mul_assoc,hwu]
  have h2r : 2*(r:ℝ) ≤ n := by
    have hu := mul_le_mul_of_nonneg_left hu4 hrR.le
    linarith only [hu,hru]
  have hrnR : (r:ℝ) < n := by linarith only [hrR,h2r]
  have hrn : r < n := by exact_mod_cast hrnR
  have hnr : ((n-r:ℕ):ℝ) = (n:ℝ)-r := Nat.cast_sub hrn.le
  have hlog := Real.log_le_log (show 0 < w by linarith) hwr
  change log (exp (t-K*y)) ≤ log (r:ℝ) at hlog
  rw [Real.log_exp] at hlog
  have hqKy : q*(K*y) ≤ c*t := by
    calc
      q*(K*y) ≤ q*(c*exp (c*y)) := mul_le_mul_of_nonneg_left hg (by linarith)
      _ = c*t := by
        change exp ((1-c)*y)*(c*exp (c*y)) = c*t
        rw [show exp ((1-c)*y)*(c*exp (c*y)) =
            c*(exp ((1-c)*y)*exp (c*y)) by ring, ← Real.exp_add,
            show (1-c)*y+c*y=y by ring, hEy]
  have hF : (q-1)*(t-log r) ≤ c*t := by
    calc
      (q-1)*(t-log r) ≤ (q-1)*(K*y) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlog]) (by linarith)
      _ ≤ q*(K*y) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ c*t := hqKy
  have hR : (u-1)*((r:ℝ)/((n-r:ℕ):ℝ)) ≤ 4 := by
    rw [hnr, ← mul_div_assoc]
    apply (div_le_iff₀ (sub_pos.mpr hrnR)).2
    nlinarith only [hru,h2r,hrR]
  have hb0 : 0 ≤ (1+4*c)*m := mul_nonneg (by linarith) hm0
  have hl0 : 0 ≤ c*m := mul_nonneg hc.le hm0
  have hb_hi : (b:ℝ) ≤ (1+4*c)*m := Nat.floor_le hb0
  have hl_hi : (l:ℝ) ≤ c*m := Nat.floor_le hl0
  have hb_lo : (1+4*c)*m ≤ (b:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hl_lo : c*m ≤ (l:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hf_exp : (1+2*c)*t ≤ ((b:ℝ)+1)*((1-c)*y) := by
    calc
      (1+2*c)*t ≤ ((1+4*c)*(1-c))*t := by
        apply mul_le_mul_of_nonneg_right _ ht0.le
        nlinarith only [mul_nonneg hc.le (show 0 ≤ 1-4*c by linarith)]
      _ = ((1+4*c)*m)*((1-c)*y) := by rw [← hmy]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb_lo
        (mul_nonneg (by linarith) hy0.le)
  have hr_exp : 4*t ≤ ((l:ℝ)+1)*(K*y) := by
    calc
      4*t = (c*m)*(K*y) := by rw [← hK, ← hmy]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl_lo (by linarith)
  have budget : ((b+l+1:ℕ):ℝ) ≤ (1+ε)*m := by
    push_cast
    have hcε := mul_le_mul_of_nonneg_right heps hm0
    nlinarith only [hb_hi,hl_hi,hcm,hcε,hl0]
  have hF' : (n:ℝ)*(exp ((q-1)*(t-log r))/q^(b+1)) ≤ exp (-c*t) := by
    calc
      _ = exp (t+(q-1)*(t-log r)-((b+1:ℕ):ℝ)*((1-c)*y)) := by
        simpa only [hEt,q] using exp_normalize t ((q-1)*(t-log r)) ((1-c)*y) (b+1)
      _ ≤ exp (-c*t) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith only [hF,hf_exp]
  have hEt2 : exp (2*t) = (n:ℝ)^2 := by rw [two_mul, Real.exp_add, hEt, pow_two]
  have hR' : (n:ℝ)^2*(exp ((u-1)*((r:ℝ)/((n-r:ℕ):ℝ)))/u^(l+1)) ≤ exp (4-2*t) := by
    calc
      _ = exp (2*t+(u-1)*((r:ℝ)/((n-r:ℕ):ℝ))-((l+1:ℕ):ℝ)*(K*y)) := by
        simpa only [hEt2,u] using exp_normalize (2*t)
          ((u-1)*((r:ℝ)/((n-r:ℕ):ℝ))) (K*y) (l+1)
      _ ≤ exp (4-2*t) := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith only [hR,hr_exp]
  refine (freq_mono_event _ (fun σ : Equiv.Perm (Fin n) =>
    ∃ v : Fin n, b+l+1 < visitCount L σ n v) ?_).trans ?_
  · rintro σ ⟨v,hv⟩
    exact ⟨v, by exact_mod_cast budget.trans_lt hv⟩
  · exact (maximum_tail_exp L r b l (by exact_mod_cast hrR) hrn q u hq1
      (by linarith)).trans (add_le_add hF' hR')

/-- Uniform, in the Latin schedule, sharp-constant upper tail. -/
theorem upperClaim : UpperClaim := by
  intro ε hε δ hδ
  let c : ℝ := min (ε/8) (1/8)
  let K : ℝ := 4/c
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hc8 : c ≤ 1/8 := min_le_right _ _
  have hε' : 8*c ≤ ε := by have h : c ≤ ε/8 := min_le_left _ _; linarith
  have hK : c*K=4 := by dsimp [K]; field_simp [hc.ne'] <;> ring
  have htn : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hyn : Tendsto (fun n : ℕ => log (log (n:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp htn
  have hev : ∀ᶠ n : ℕ in atTop, ∀ L : Schedule n,
      freq (fun σ : Equiv.Perm (Fin n) => ∃ v : Fin n,
        (1+ε)*(log (n:ℝ)/log (log (n:ℝ))) < (visitCount L σ n v : ℝ)) ≤ δ := by
    filter_upwards [eventually_gt_atTop (0:ℕ), hyn.eventually_ge_atTop 1,
        hyn.eventually (absorb_linear c K hc),
        htn.eventually_ge_atTop (-log (δ/2)/c),
        htn.eventually_ge_atTop ((4-log (δ/2))/2)] with n hn hy hg h1 h2
    change -log (δ/2)/c ≤ log (n:ℝ) at h1
    change (4-log (δ/2))/2 ≤ log (n:ℝ) at h2
    have h1' := (div_le_iff₀ hc).mp h1
    have hd : exp (log (δ/2))=δ/2 := Real.exp_log (by positivity)
    intro L
    apply (two_tilt_estimate hn L c K ε hc hc8 hε' hK hy hg).trans
    have H1 : exp (-c*log (n:ℝ)) ≤ δ/2 := by
      rw [← hd]
      apply Real.exp_le_exp.mpr
      nlinarith only [h1']
    have H2 : exp (4-2*log (n:ℝ)) ≤ δ/2 := by
      rw [← hd]
      exact Real.exp_le_exp.mpr (by linarith only [h2])
    linarith only [H1,H2]
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  exact ⟨max N 3, by omega, fun n hn => hN n (le_trans (le_max_left _ _) hn)⟩

#print axioms upperClaim

end FiniteGroupBirthday.Latin.ExtremeUpper
