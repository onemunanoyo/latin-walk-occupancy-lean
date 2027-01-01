import FiniteGroupBirthday.Latin.ActualHitBounds

/-!
# Finite estimates at growing moment order

No unspecified threshold may depend on the moment order. Specialise the
four-slot comparison to the half-time grid and give the constants explicitly.
All probabilities below refer to the actual uniform random permutation.
-/

open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.ExtremeLower
open ConditionalReservoir PathFactorization LongGapEstimate
open UniformMomentBridge SortedObservation SeparatedTimes
noncomputable section

-- Kept local so that the previously certified module need not be modified.
-- This scalar lemma is the algebraic calculation from LongGapAsymptotics.
private theorem scaledErrorAlgebra {x y k d z η : ℝ} (r : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
    (hxy : x ≤ k*y) (hd : 0 < d) (hdhalf : (1/2:ℝ) ≤ d) (hd1 : d ≤ 1)
    (L : ℝ) (hL : 1 ≤ L) (hs : L ≤ Real.sqrt x)
    (hlx : L ≤ x)
    (hc : 1-d ≤ ((4*(r+1):ℕ):ℝ)^2 / y)
    (herr : |z-(1/x)^(r+1)| ≤
      ((1/y)^r*((r+1:ℕ):ℝ)*(x*((3*x*Real.sqrt x+9*x)/y^3)/y) +
        ((4*(r+1):ℕ):ℝ)^2/y^(r+2) +
        (1/x)^(r+1)*(1-d))/d)
    (hη : 2*(12*((r+1:ℕ):ℝ)*k^(r+4) +
      ((4*(r+1):ℕ):ℝ)^2*k^(r+2) + ((4*(r+1):ℕ):ℝ)^2*k) ≤ η*L) :
    |z*x^(r+1)-1| ≤ η := by
  let B := ((4*(r+1):ℕ):ℝ)^2
  let e := (1/y)^r*((r+1:ℕ):ℝ)*(x*((3*x*Real.sqrt x+9*x)/y^3)/y)
  let b := B/y^(r+2)
  let c := (1/x)^(r+1)
  let C := 12*((r+1:ℕ):ℝ)*k^(r+4) + B*k^(r+2) + B*k
  have hLs : 0 < L := by linarith
  have hratio : x/y ≤ k := (div_le_iff₀ hy).2 hxy
  have hratnon : 0 ≤ x/y := by positivity
  have hS : 1 ≤ Real.sqrt x := hL.trans hs
  have hSq := Real.sq_sqrt hx.le
  have hfactor : (3*Real.sqrt x+9)/x ≤ 12/L := by
    apply (div_le_div_iff₀ hx hLs).2
    calc
      _ ≤ (12*Real.sqrt x)*L := mul_le_mul_of_nonneg_right (by linarith) hLs.le
      _ ≤ (12*Real.sqrt x)*Real.sqrt x :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 12*x := by nlinarith
  have hInv : 1/x ≤ 1/L := one_div_le_one_div_of_le hLs hlx
  have heq : x^(r+1)*e =
      ((r+1:ℕ):ℝ)*(x/y)^(r+4)*((3*Real.sqrt x+9)/x) := by
    unfold e
    simp only [div_pow, one_pow, pow_add, pow_one]
    field_simp [hx.ne',hy.ne'] <;> ring
  have heBound : x^(r+1)*e ≤ (12*((r+1:ℕ):ℝ)*k^(r+4))/L := by
    rw [heq]
    calc
      _ ≤ ((r+1:ℕ):ℝ)*k^(r+4)*(12/L) := by
        have hp := pow_le_pow_left₀ hratnon hratio (r+4)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hfactor
          (by positivity) (by positivity)
      _ = _ := by ring
  have hbeq : x^(r+1)*b = B*(x/y)^(r+2)/x := by
    unfold b
    simp only [div_pow, pow_add, pow_one]
    field_simp [hx.ne',hy.ne'] <;> ring
  have hbBound : x^(r+1)*b ≤ (B*k^(r+2))/L := by
    rw [hbeq]
    have hp := pow_le_pow_left₀ hratnon hratio (r+2)
    have hn : 0 ≤ B := by positivity
    calc
      _ ≤ B*k^(r+2)/x := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp hn) hx.le
      _ = B*k^(r+2)*(1/x) := by ring
      _ ≤ B*k^(r+2)*(1/L) :=
        mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by ring
  have hceq : x^(r+1)*c = 1 := by
    unfold c
    have hx1 : x*(1/x)=1 := by field_simp [hx.ne']
    rw [← mul_pow, hx1, one_pow]
  have hcBound : x^(r+1)*(c*(1-d)) ≤ B*k/L := by
    rw [← mul_assoc, hceq, one_mul]
    change 1-d ≤ B*k/L
    calc
      _ ≤ B/y := hc
      _ = B*(x/y)/x := by field_simp [hx.ne',hy.ne'] <;> ring
      _ ≤ B*k/x := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio (by positivity)) hx.le
      _ = B*k*(1/x) := by ring
      _ ≤ B*k*(1/L) := mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by ring
  have hw : x^(r+1)*(e+b+c*(1-d)) ≤ C/L := by
    rw [mul_add, mul_add]
    calc
      _ ≤ (12*((r+1:ℕ):ℝ)*k^(r+4))/L +
          (B*k^(r+2))/L + B*k/L :=
        add_le_add (add_le_add heBound hbBound) hcBound
      _ = _ := by unfold C; ring
  have hCn : 0 ≤ C/L := by unfold C B; positivity
  calc
    |z*x^(r+1)-1| = x^(r+1)*|z-c| := by
      calc
        _ = |x^(r+1)*(z-c)| := by congr 1; rw [mul_sub, hceq]; ring
        _ = _ := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x^(r+1))]
    _ ≤ x^(r+1)*((e+b+c*(1-d))/d) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    _ = (x^(r+1)*(e+b+c*(1-d)))/d := by ring
    _ ≤ (C/L)/d := div_le_div_of_nonneg_right hw hd.le
    _ ≤ (C/L)/(1/2:ℝ) :=
      div_le_div_of_nonneg_left hCn (by norm_num) hdhalf
    _ = (2*C)/L := by ring
    _ ≤ η := (div_le_iff₀ hLs).2 hη


/-- Half-time reservoir comparison constant for a word of length r+1. -/
def gapConstant (r : ℕ) : ℝ :=
  12*((r+1:ℕ):ℝ)*(2:ℝ)^(r+4) +
    ((4*(r+1):ℕ):ℝ)^2*(2:ℝ)^(r+2) + ((4*(r+1):ℕ):ℝ)^2*2

def gapError (n r : ℕ) : ℝ := 2 * gapConstant r / Real.sqrt n

/-- A concrete sufficient finite size, quadratic in the order. -/
def sizeCutoff (r : ℕ) : ℕ := 12 + 4*(4*(r+1))^2

/-- Fully finite estimate. It applies to any choice of r depending on n
as long as the explicitly displayed size inequality is met. -/
theorem plan_error {n r : ℕ} (hn : sizeCutoff r < n)
    (L : Schedule n) (P : SeparatedPlan n (r+1)) (u : ℕ → Fin n)
    (hu : u 0 = L.start) (hres : n ≤ 2 * P.hidden.card) :
    |freq (fun π : Equiv.Perm (Fin n) =>
      ∀ i ≤ r+1, stateAt L π (P.t i) = u i)*(n:ℝ)^(r+1)-1| ≤ gapError n r := by
  let M := P.hidden.card
  change n ≤ 2*M at hres
  unfold sizeCutoff at hn
  have hnpos : 0 < n := by omega
  have h6 : 6 ≤ M := by omega
  have hbig : 2*((4*(r+1))^2) < M := by omega
  have hD : (4*(r+1))^2 < M := by omega
  obtain ⟨hdpos,hdl,hd1,herr⟩ := jointHit_long L P u hu h6 hD
  let d := freq (fun f : Fin (r+1) × Fin 4 → Fin M => Function.Injective f)
  change 0 < d at hdpos
  change 1-((4*(r+1):ℕ):ℝ)^2/M ≤ d at hdl
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hnpos
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hMR : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hrel : (n:ℝ) ≤ (2:ℝ)*M := by exact_mod_cast hres
  have hbigR : 2*((4*(r+1):ℕ):ℝ)^2 < (M:ℝ) := by exact_mod_cast hbig
  have hdhalf : (1/2:ℝ) ≤ d := by
    have hrat : ((4*(r+1):ℕ):ℝ)^2/(M:ℝ) ≤ 1/2 :=
      (div_le_iff₀ hMR).2 (by linarith)
    linarith
  have hpos : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hnR
  have hone : (1:ℝ) ≤ Real.sqrt (n:ℝ) := by
    simpa using (Real.sqrt_le_sqrt hn1)
  have hs : Real.sqrt (n:ℝ) ≤ n := by
    nlinarith [Real.sq_sqrt hnR.le, mul_nonneg hpos.le (sub_nonneg.mpr hone)]
  apply scaledErrorAlgebra r hnR hMR (by norm_num : (0:ℝ)<2)
    hrel hdpos hdhalf hd1 (Real.sqrt n) hone le_rfl hs (by linarith [hdl]) herr
  change 2*gapConstant r ≤ (2*gapConstant r / Real.sqrt (n:ℝ)) * Real.sqrt (n:ℝ)
  rw [div_mul_cancel₀ _ hpos.ne']

/-- Finite mixed binomial-moment error times the matching factorials.
In contrast to a fixed-r convergence claim, both error and cutoff here
are explicit functions of the moment order. -/
theorem mixed_error_half {I : Type*} [Fintype I] {n r : ℕ}
    (hn : sizeCutoff r < n) (L : Schedule n) (v : I ↪ Fin n)
    (a : I → ℕ) (num : Fin (r+1) ≃ Slots a) :
    |(∑ π : Equiv.Perm (Fin n), ∏ i, ((visitCount L π (n/2) (v i)).choose (a i):ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)):ℝ) -
        ∏ i, MomentLimit.powerWeight (1/2) (a i)| ≤
      (gapError n r +
        (((3*(r+1)+4*(r+1)^2:ℕ):ℝ)*((2:ℝ)^(r+1)+1)+((r+1:ℕ):ℝ)^2)/n) /
        (∏ i, ((a i).factorial:ℝ)) := by
  let g : Fin 2 := ⟨1, by decide⟩
  have hnpos : 0 < n := by unfold sizeCutoff at hn; omega
  have hm : interiorTime n 2 g ≤ n := (interiorTime_lt hnpos g).le
  have he : 0 ≤ gapError n r := by unfold gapError gapConstant; positivity
  have h := scaled_mixed_error hnpos (by decide : 0 < 2) g L v a num
    (gapError n r) ((2:ℝ)^(r+1)) he (by positivity) (by
      intro e w heLong
      rw [ActualHitBounds.jointHitProb_eq_sorted_freq]
      exact plan_error hn L (separatedPlan e hm heLong) (targets e w L.start)
        (targets_zero e w L.start) (ActualHitBounds.separated_reserve hnpos g e heLong)) (by
      intro e w
      apply (ActualHitBounds.scaled_upper L hm e w).trans
      exact pow_le_pow_left₀ (by positivity) (ActualHitBounds.interior_ratio_bound hnpos g) _)
  simpa [interiorTime, g] using h

#print axioms plan_error
#print axioms mixed_error_half
end
end FiniteGroupBirthday.Latin.Stronger.ExtremeLower
