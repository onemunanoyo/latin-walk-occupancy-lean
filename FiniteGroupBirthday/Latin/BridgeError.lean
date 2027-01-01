import FiniteGroupBirthday.Latin.BridgeVariance

/-! Explicit bias and absolute-deviation bounds for the actual bridge count.
All means below are equal-weight means over all size-m subsets. -/
namespace FiniteGroupBirthday.Latin.BridgeStats
open FiniteGroupBirthday.Latin
open Finset
open scoped BigOperators

private theorem gap (x n j : ℝ) (hj : 0 ≤ j) (hjx : j ≤ x)
    (hxn : x ≤ n) (hn : 0 < n) (hhalf : 2*j ≤ n) (hjn : j < n) :
    0 ≤ x/n-(x-j)/(n-j) ∧ x/n-(x-j)/(n-j) ≤ 2*j/n := by
  have hd : 0 < n-j := sub_pos.mpr hjn
  have hx : 0 ≤ x := hj.trans hjx
  constructor
  · exact sub_nonneg.mpr (ratio_remove x n j hj hxn hn hjn)
  · calc
      x/n-(x-j)/(n-j) = j*(1-x/n)/(n-j) := by
        field_simp [ne_of_gt hd, ne_of_gt hn] <;> ring
      _ ≤ j/(n-j) := by
        apply div_le_div_of_nonneg_right _ hd.le
        simpa using mul_le_mul_of_nonneg_left (sub_le_self (1:ℝ) (div_nonneg hx hn.le)) hj
      _ ≤ 2*j/n := by
        apply (div_le_div_iff₀ hd hn).2
        nlinarith [mul_nonneg hj (sub_nonneg.mpr hhalf)]

theorem incl_three_bias (m n : ℕ) (hm : m ≤ n) (h6 : 6 ≤ m) :
    |inclRatio m n 3 - ((m:ℝ)/n)^3| ≤ 6/(n:ℝ) := by
  let a : ℝ := (m:ℝ)/n
  let b : ℝ := ((m:ℝ)-1)/((n:ℝ)-1)
  let c : ℝ := ((m:ℝ)-2)/((n:ℝ)-2)
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast hm
  have hs : (6:ℝ) ≤ m := by exact_mod_cast h6
  have hn : 0 < (n:ℝ) := by linarith
  have ha : 0 ≤ a := div_nonneg (by positivity) hn.le
  have ha1 : a ≤ 1 := (div_le_one hn).2 hmn
  have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
  have hc : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  have h1 := gap (m:ℝ) n 1 (by norm_num) (by linarith) hmn hn (by linarith) (by linarith)
  have h2 := gap (m:ℝ) n 2 (by norm_num) (by linarith) hmn hn (by linarith) (by linarith)
  change 0 ≤ a-b ∧ a-b ≤ 2*1/(n:ℝ) at h1
  change 0 ≤ a-c ∧ a-c ≤ 2*2/(n:ℝ) at h2
  have hb1 : b ≤ 1 := by linarith
  have haa : a*a ≤ 1 := by simpa using mul_le_mul ha1 ha1 ha zero_le_one
  have hab : a*b ≤ 1 := by simpa using mul_le_mul ha1 hb1 hb zero_le_one
  have heq : inclRatio m n 3 = a*b*c := by
    simp [inclRatio, Finset.prod_range_succ, a,b,c, div_mul_div_comm]
  rw [heq]
  change |a*b*c-a^3| ≤ _
  have he : a^3-a*b*c = a*a*(a-b)+a*b*(a-c) := by ring
  have hnon : 0 ≤ a^3-a*b*c := by rw [he]; exact add_nonneg (mul_nonneg (mul_nonneg ha ha) h1.1) (mul_nonneg (mul_nonneg ha hb) h2.1)
  rw [abs_sub_comm, abs_of_nonneg hnon, he]
  have hle1 := mul_le_mul_of_nonneg_right haa h1.1
  have hle2 := mul_le_mul_of_nonneg_right hab h2.1
  simp only [one_mul] at hle1 hle2
  calc
    _ ≤ (a-b)+(a-c) := add_le_add hle1 hle2
    _ ≤ 2*1/(n:ℝ)+2*2/(n:ℝ) := add_le_add h1.2 h2.2
    _ = 6/(n:ℝ) := by ring

variable {S C : Type*} [Fintype C] [DecidableEq C] [DecidableEq S]
variable (L₁ L₂ L₃ : LatinStep S C) (s t : S)

/-- Paper (1) with explicit constant nine, via the three-factor inclusion
ratio and the at most 3n valid triples having repeated coordinates. -/
theorem mean_bias (m : ℕ) (hm : m ≤ Fintype.card C) (h6 : 6 ≤ m) :
    |avg (slice C m) (count L₁ L₂ L₃ s t) - (m:ℝ)^3/Fintype.card C| ≤
      9*(Fintype.card C : ℝ) := by
  classical
  let n := Fintype.card C
  let B := allBridges L₁ L₂ L₃ s t
  let D := duplicates L₁ L₂ L₃ s t
  let p := inclRatio m n 3
  have h3 : 3 ≤ m := by omega
  have hd (x : C × C × C) (hx : x ∈ B) :
      |inclRatio m n (colors3 x).card - p| ≤ if x ∈ D then (1:ℝ) else 0 := by
    by_cases h : x ∈ D
    · rw [if_pos h,abs_le]
      have hp := incl_bounds m n 3 hm h3
      have hq := incl_bounds m n _ hm ((card_colors3_le x).trans h3)
      dsimp [p]
      constructor <;> linarith [hp.1,hp.2,hq.1,hq.2]
    · rw [if_neg h]
      rcases x with ⟨a,b,c⟩
      have hv : run3 L₁ L₂ L₃ s (a,b,c) = t := (Finset.mem_filter.mp hx).2
      have hn : ¬(a=b ∨ a=c ∨ b=c) := by
        intro hrep
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hrep⟩)
      have hab : a ≠ b := fun k => hn (Or.inl k)
      have hac : a ≠ c := fun k => hn (Or.inr (Or.inl k))
      have hbc : b ≠ c := fun k => hn (Or.inr (Or.inr k))
      simp [colors3,hab,hac,hbc,p]
  have hcard : B.card = n^2 := card_allBridges L₁ L₂ L₃ s t
  have hcardR : (B.card : ℝ) = (n:ℝ)^2 := by exact_mod_cast hcard
  have hrep : |(∑ x ∈ B, inclRatio m n (colors3 x).card) - (n:ℝ)^2*p| ≤ 3*n := by
    have he : (∑ _x ∈ B, p) = (n:ℝ)^2*p := by simp [hcardR,nsmul_eq_mul]
    rw [← he, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ x ∈ B, |inclRatio m n (colors3 x).card - p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ B, (if x ∈ D then 1 else 0 : ℝ) := Finset.sum_le_sum hd
      _ ≤ (D.card : ℝ) := by
        rw [Finset.sum_boole]
        exact_mod_cast Finset.card_le_card (show B.filter (fun x => x ∈ D) ⊆ D from
          fun x hx => (Finset.mem_filter.mp hx).2)
      _ ≤ 3*n := by exact_mod_cast card_duplicates L₁ L₂ L₃ s t
  have hr : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have hmain : |(n:ℝ)^2*p-(m:ℝ)^3/n| ≤ 6*n := by
    have he : (n:ℝ)^2*p-(m:ℝ)^3/n = (n:ℝ)^2*(p-((m:ℝ)/n)^3) := by
      field_simp [ne_of_gt hr] <;> ring
    rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (n:ℝ)^2*(6/n) := mul_le_mul_of_nonneg_left (incl_three_bias m n hm h6) (sq_nonneg _)
      _ = 6*n := by field_simp [ne_of_gt hr] <;> ring
  rw [first_moment L₁ L₂ L₃ s t m hm h3]
  exact (abs_sub_le _ ((n:ℝ)^2*p) _).trans (by linarith [hrep,hmain])


section FiniteAverage
variable {α : Type*}

theorem avg_nonneg (A : Finset α) (f : α → ℝ) (hf : ∀ i ∈ A, 0 ≤ f i) :
    0 ≤ avg A f := div_nonneg (Finset.sum_nonneg hf) (by positivity)

theorem avg_mono (A : Finset α) (f g : α → ℝ) (h : ∀ i ∈ A, f i ≤ g i) :
    avg A f ≤ avg A g := div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

theorem avg_add (A : Finset α) (f g : α → ℝ) :
    avg A (fun i => f i+g i) = avg A f + avg A g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub (A : Finset α) (f g : α → ℝ) :
    avg A (fun i => f i-g i) = avg A f - avg A g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_mul_const (A : Finset α) (f : α → ℝ) (c : ℝ) :
    avg A (fun i => f i*c) = avg A f * c := by
  simp only [avg, ← Finset.sum_mul]
  ring

theorem avg_const (A : Finset α) (hA : A.Nonempty) (c : ℝ) : avg A (fun _ => c) = c := by
  have h : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
  unfold avg
  rw [Finset.sum_const,nsmul_eq_mul]
  field_simp [h] <;> ring

theorem variance_center (A : Finset α) (hA : A.Nonempty) (f : α → ℝ) :
    avg A (fun x => (f x-avg A f)^2) = avg A (fun x => (f x)^2) - (avg A f)^2 := by
  let μ := avg A f
  change avg A (fun x => (f x-μ)^2) = _ - μ^2
  have he : (fun x => (f x-μ)^2) = (fun x => (f x)^2 - f x*(2*μ) + μ^2) := by
    funext x
    ring
  rw [he,avg_add,avg_sub,avg_mul_const,avg_const A hA]
  dsimp [μ]
  ring

theorem avg_abs_sq_le (A : Finset α) (hA : A.Nonempty) (f : α → ℝ) :
    (avg A (fun x => |f x|))^2 ≤ avg A (fun x => (f x)^2) := by
  have h : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hc := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun x => |f x|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hc
  unfold avg
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos h)).2
  calc
    _ ≤ (A.card : ℝ)*(∑ i ∈ A, (f i)^2) := hc
    _ = ((∑ i ∈ A, (f i)^2) / A.card) * (A.card : ℝ)^2 := by
      field_simp [ne_of_gt h] <;> ring

end FiniteAverage

theorem slice_nonempty (m : ℕ) (hm : m ≤ Fintype.card C) : (slice C m).Nonempty := by
  apply Finset.card_pos.mp
  rw [slice_card]
  exact Nat.choose_pos hm

/-- Finite, literal form of manuscript (3), for fixed starting state.
Order is O(n^(-3/2)) if m≥δn, δ fixed. -/
theorem three_slot_error (m : ℕ) (hm : m ≤ Fintype.card C) (h6 : 6 ≤ m) :
    avg (slice C m) (fun A => |count L₁ L₂ L₃ s t A/(m:ℝ)^3 - 1/Fintype.card C|) ≤
      (3*(Fintype.card C : ℝ)*Real.sqrt (Fintype.card C) + 9*Fintype.card C)/(m:ℝ)^3 := by
  let A := slice C m
  let f := count L₁ L₂ L₃ s t
  let μ := avg A f
  let n := (Fintype.card C : ℝ)
  have hA : A.Nonempty := slice_nonempty m hm
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < Fintype.card C by omega)
  have hmp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hM : (0:ℝ) < (m:ℝ)^3 := by positivity
  have hc := avg_abs_sq_le A hA (fun x => f x-μ)
  have hv : avg A (fun x => (f x-μ)^2) ≤ 9*n^3 := by
    change avg A (fun x => (f x-avg A f)^2) ≤ 9*n^3
    rw [variance_center A hA f]
    exact variance_bound L₁ L₂ L₃ s t m hm h6
  have hbound : avg A (fun x => |f x-μ|) ≤ 3*n*Real.sqrt n := by
    have hh : (3*n*Real.sqrt n)^2 = 9*n^3 := by
      rw [mul_pow, Real.sq_sqrt hn]
      ring
    have hnon : 0 ≤ 3*n*Real.sqrt n := by positivity
    have he := hc.trans hv
    rw [← hh] at he
    by_contra! hlt
    have hpos : 0 < avg A (fun x => |f x-μ|) + 3*n*Real.sqrt n := by linarith
    have hmul := mul_pos (sub_pos.mpr hlt) hpos
    nlinarith only [he, hmul]
  let d := (m:ℝ)^3/n
  have hb : |μ-d| ≤ 9*n := mean_bias L₁ L₂ L₃ s t m hm h6
  have hmean : avg A (fun x => |f x-d|) ≤ 3*n*Real.sqrt n + 9*n := by
    calc
      _ ≤ avg A (fun x => |f x-μ|+|μ-d|) := avg_mono A _ _ (fun x _ => abs_sub_le _ _ _)
      _ = avg A (fun x => |f x-μ|)+|μ-d| := by rw [avg_add,avg_const A hA]
      _ ≤ _ := add_le_add hbound hb
  have he (x : Finset C) : |f x/(m:ℝ)^3-1/n| = |f x-d| * ((m:ℝ)^3)⁻¹ := by
    have hd : (f x-d)/(m:ℝ)^3 = f x/(m:ℝ)^3-1/n := by
      dsimp [d]
      rw [sub_div]
      field_simp [ne_of_gt hM,ne_of_gt hn',ne_of_gt hmp] <;> ring
    rw [← hd,abs_div,abs_of_pos hM,div_eq_mul_inv]
  change avg A (fun x => |f x/(m:ℝ)^3-1/n|) ≤ _
  simp_rw [he]
  rw [avg_mul_const, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hmean hM.le

/-- An arbitrary reservoir-dependent first row chooses m distinct next
states; averaged fixed-start errors control the smoothed error. -/
theorem four_slot_error [Fintype S] (L₀ : LatinStep S C)
    (start : Finset C → S) (m : ℕ) (hm : m ≤ Fintype.card C) (h6 : 6 ≤ m) :
    avg (slice C m) (fun A =>
      |(∑ x ∈ A.map ((L₀.row (start A)).toEmbedding),
        count L₁ L₂ L₃ x t A/(m:ℝ)^3)/(m:ℝ) - 1/Fintype.card C|) ≤
    (Fintype.card S : ℝ) *
      ((3*(Fintype.card C : ℝ)*Real.sqrt (Fintype.card C) + 9*Fintype.card C)/(m:ℝ)^3) / m := by
  classical
  let Ω := slice C m
  let q := fun (A : Finset C) (x : S) => count L₁ L₂ L₃ x t A/(m:ℝ)^3
  let R := fun A : Finset C => A.map ((L₀.row (start A)).toEmbedding)
  let c := (1:ℝ)/Fintype.card C
  let err := (3*(Fintype.card C : ℝ)*Real.sqrt (Fintype.card C) + 9*Fintype.card C)/(m:ℝ)^3
  have hmp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  change avg Ω (fun A => |(∑ x ∈ R A, q A x)/(m:ℝ) - c|) ≤ _
  calc
    _ ≤ avg Ω (fun A => (∑ x : S, |q A x - c|)/(m:ℝ)) := by
      apply avg_mono
      intro A hA
      have hcard : (R A).card = m := by
        dsimp [R]
        rw [Finset.card_map]
        exact (Finset.mem_powersetCard.mp hA).2
      have hnon : (R A).Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
      simpa only [hcard] using subset_average_error (R A) hnon (q A) c
    _ = (∑ x : S, avg Ω (fun A => |q A x - c|)) / m := by
      simp only [avg, ← Finset.sum_div]
      rw [Finset.sum_comm]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hmp.le
      calc
        _ ≤ ∑ _x : S, err := Finset.sum_le_sum (fun x _ => three_slot_error L₁ L₂ L₃ x t m hm h6)
        _ = (Fintype.card S : ℝ)*err := by simp [nsmul_eq_mul]

/-- An exposed start need not be measurable with respect to the reservoir alone.
No independence of the start and reservoir is assumed. The remaining model-specific
input is the *marginal* uniformity of the reservoir (equal finite averages). -/
theorem exposed_four_slot_error [Fintype S] {ι : Type*} (I : Finset ι)
    (L₀ : LatinStep S C) (res : ι → Finset C) (start : ι → S)
    (m : ℕ) (hm : m ≤ Fintype.card C) (h6 : 6 ≤ m)
    (hcard : ∀ i ∈ I, (res i).card = m)
    (hmarg : ∀ g : Finset C → ℝ, avg I (fun i => g (res i)) = avg (slice C m) g) :
    avg I (fun i =>
      |(∑ x ∈ (res i).map ((L₀.row (start i)).toEmbedding),
        count L₁ L₂ L₃ x t (res i)/(m:ℝ)^3)/(m:ℝ) - 1/Fintype.card C|) ≤
    (Fintype.card S : ℝ) *
      ((3*(Fintype.card C : ℝ)*Real.sqrt (Fintype.card C) + 9*Fintype.card C)/(m:ℝ)^3) / m := by
  classical
  let q := fun (A : Finset C) (x : S) => count L₁ L₂ L₃ x t A/(m:ℝ)^3
  let c := (1:ℝ)/Fintype.card C
  let R := fun i : ι => (res i).map ((L₀.row (start i)).toEmbedding)
  let err := (3*(Fintype.card C : ℝ)*Real.sqrt (Fintype.card C) + 9*Fintype.card C)/(m:ℝ)^3
  have hmp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  change avg I (fun i => |(∑ x ∈ R i, q (res i) x)/(m:ℝ) - c|) ≤ _
  calc
    _ ≤ avg I (fun i => (∑ x : S, |q (res i) x - c|)/(m:ℝ)) := by
      apply avg_mono
      intro i hi
      have hri : (R i).card = m := by simpa only [R,Finset.card_map] using hcard i hi
      have hne : (R i).Nonempty := Finset.card_pos.mp (by rw [hri]; omega)
      simpa only [hri] using subset_average_error (R i) hne (q (res i)) c
    _ = avg (slice C m) (fun A => (∑ x : S, |q A x - c|)/(m:ℝ)) := hmarg (fun A => (∑ x : S, |q A x - c|)/(m:ℝ))
    _ = (∑ x : S, avg (slice C m) (fun A => |q A x - c|))/m := by
      simp only [avg, ← Finset.sum_div]
      rw [Finset.sum_comm]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hmp.le
      calc
        _ ≤ ∑ _x : S, err := Finset.sum_le_sum (fun x _ => three_slot_error L₁ L₂ L₃ x t m hm h6)
        _ = (Fintype.card S : ℝ)*err := by simp [nsmul_eq_mul]

#print axioms exposed_four_slot_error
#print axioms incl_three_bias
#print axioms mean_bias
#print axioms three_slot_error
#print axioms four_slot_error
end FiniteGroupBirthday.Latin.BridgeStats
