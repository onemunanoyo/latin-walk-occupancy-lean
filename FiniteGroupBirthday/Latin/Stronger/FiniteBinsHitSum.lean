import FiniteGroupBirthday.Latin.Stronger.FiniteBins

/-! # Interior hit sums with arbitrary deterministic time masks

The mask may depend on n and may be sparse. The error is absolute and
uniform over masks; in particular no division by their density is used. -/

open Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.FiniteBins
noncomputable section
open Classical SeparatedTimes UniformMomentBridge

/-- L¹ error of the actual joint probabilities against the flat mass
on *all* distinct-time allocations. Any deterministic mask can be applied
after this bound. -/
theorem hit_l1_bound {n m r : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (L : Schedule n) (w : Fin (r+1) → Fin n)
    (η B : ℝ) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hl : ∀ e : Alloc (r+1) m, ¬ Short e →
       |jointHitProb L e w * (n : ℝ)^(r+1) - 1| ≤ η)
    (hu : ∀ e : Alloc (r+1) m,
       jointHitProb L e w * (n : ℝ)^(r+1) ≤ B) :
    ∑ e : Alloc (r+1) m, |jointHitProb L e w - 1/(n:ℝ)^(r+1)| ≤
      η + ((3*(r+1)+4*(r+1)^2 : ℕ) : ℝ) * (B+1) / n := by
  classical
  let z := (n:ℝ)^(r+1)
  let C := 3*(r+1)+4*(r+1)^2
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hz : 0<z := by dsimp [z]; positivity
  have scale (e : Alloc (r+1) m) (b : ℝ)
      (h : |jointHitProb L e w*z-1| ≤ b) :
      |jointHitProb L e w-1/z| ≤ b/z := by
    apply (le_div_iff₀ hz).2
    calc
      _ = |(jointHitProb L e w - 1/z)*z| := by rw [abs_mul,abs_of_pos hz]
      _ = |jointHitProb L e w*z-1| := by
        rw [sub_mul,div_mul_cancel₀ 1 hz.ne']
      _ ≤ _ := h
  let p := fun e : Alloc (r+1) m => |jointHitProb L e w-1/z|
  have pl : ∀ e : Alloc (r+1) m, ¬ Short e → |p e - 0| ≤ η/z := by
    intro e he
    simpa only [p,sub_zero,abs_abs] using scale e η (hl e he)
  have ps : ∀ e : Alloc (r+1) m, Short e → |p e - 0| ≤ (B+1)/z := by
    intro e _
    have hpos := mul_nonneg (jointHitProb_nonneg L e w) hz.le
    have hupper : jointHitProb L e w*z ≤ B := hu e
    have he := scale e (B+1) (abs_le.mpr ⟨by linarith,by linarith⟩)
    simpa only [p,sub_zero,abs_abs] using he
  have H := normalized_error p 0 (η/z) ((B+1)/z) 1 (div_nonneg hη hz.le)
      (div_nonneg (by linarith) hz.le) zero_lt_one pl ps
  have HF : (m.descFactorial (r+1) : ℝ) ≤ z := by
    change (m.descFactorial (r+1) : ℝ) ≤ (n:ℝ)^(r+1)
    exact_mod_cast (Nat.descFactorial_le_pow m (r+1)).trans (Nat.pow_le_pow_left hm (r+1))
  have hmain : (m.descFactorial (r+1) : ℝ)*(η/z) ≤ η := by
    calc
      _ ≤ z*(η/z) := mul_le_mul_of_nonneg_right HF (div_nonneg hη hz.le)
      _ = _ := by field_simp [hz.ne']
  have hres : ((C*m^r:ℕ):ℝ)*((B+1)/z) ≤ (C:ℝ)*(B+1)/n := by
    rw [Nat.cast_mul,Nat.cast_pow]
    have hpow : (m:ℝ)^r ≤ (n:ℝ)^r := by exact_mod_cast Nat.pow_le_pow_left hm r
    calc
      _ ≤ ((C:ℝ)*(n:ℝ)^r)*((B+1)/z) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
          (div_nonneg (by linarith) hz.le)
      _ = _ := by dsimp [z]; rw [pow_succ]; field_simp [hn'.ne'] <;> ring
  have hh : |∑ e, p e| ≤
      (m.descFactorial (r+1):ℝ)*(η/z) + ((C*m^r:ℕ):ℝ)*((B+1)/z) := by
    simpa only [div_one,mul_zero,sub_zero,C] using H
  exact (le_abs_self _).trans (hh.trans (add_le_add hmain hres))

/-- Uniform L¹ convergence at any fixed interior rational mesh time. -/
theorem uniform_hit_l1 (K : ℕ) (hK : 0<K) (g : Fin K) (hg : 0<g.val)
    (r : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ (L : Schedule n) (w : Fin (r+1) → Fin n),
      ∑ e : Alloc (r+1) (interiorTime n K g),
        |jointHitProb L e w-1/(n:ℝ)^(r+1)| ≤ δ := by
  obtain ⟨B,hB,N₁,h₁⟩ := ActualHitBounds.allHitUpper K hK g hg r
  obtain ⟨N₂,h₂⟩ := ActualHitBounds.separatedHitLaw K hK g hg r (δ/2) (by linarith)
  let C : ℝ := ((3*(r+1)+4*(r+1)^2 : ℕ):ℝ)*(B+1)
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (C/(δ/2))
  refine ⟨max 1 (max N₀ (max N₁ N₂)), by omega, ?_⟩
  intro n hn L w
  have hnpos : 0<n := by omega
  have hn' : (0:ℝ)<n := by exact_mod_cast hnpos
  have hN₀ : N₀ ≤ n := by omega
  have hN₀' : (N₀:ℝ) ≤ n := by exact_mod_cast hN₀
  have hC : C/(n:ℝ) ≤ δ/2 := by
    apply (div_le_iff₀ hn').2
    have h := (div_lt_iff₀ (by linarith : 0<δ/2)).1 (h₀.trans_le hN₀')
    linarith
  have he := hit_l1_bound hnpos (interiorTime_lt hnpos g).le L w
    (δ/2) B (by linarith) hB (fun e he => h₂ n (by omega) L e w he)
    (fun e => h₁ n (by omega) L e w)
  change _ ≤ δ/2 + C/n at he
  linarith

/-- Counts of masked allocations use the original n, not the cardinality
of the mask, as the reference denominator. -/
theorem mask_error {n m R : ℕ} (L : Schedule n) (w : Fin R → Fin n)
    (A : Finset (Alloc R m)) :
    |(∑ e ∈ A, jointHitProb L e w) - (A.card:ℝ)/(n:ℝ)^R| ≤
      ∑ e : Alloc R m, |jointHitProb L e w - 1/(n:ℝ)^R| := by
  classical
  have hc : (∑ _e ∈ A, (1:ℝ)/(n:ℝ)^R) = (A.card:ℝ)/(n:ℝ)^R := by
    simp [div_eq_mul_inv,nsmul_eq_mul]
  rw [← hc, ← Finset.sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (by
      intro x _ _; exact abs_nonneg _))

/-- First asymptotic reduction of actual mixed binomial moments of per-bin
counts for marked sites. The target here is a deterministic finite
combinatorial number, not yet the limiting independent Poisson moment. -/
theorem uniform_binned_moment_to_count (K : ℕ) (hK : 0<K) (g : Fin K)
    (hg : 0<g.val) (r : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ N : ℕ, 0<N ∧ ∀ n : ℕ, N ≤ n → ∀ (L : Schedule n)
      (d : ℕ) (I : Type) [Fintype I] (v : I ↪ Fin n)
      (a : I × Fin d → ℕ) (num : Fin (r+1) ≃ Slots a)
      (bin : Fin (interiorTime n K g) → Fin d),
      let A := Finset.univ.filter (Fits bin num)
      let D := ∏ i : I × Fin d, ((a i).factorial : ℝ)
      |(∑ π : Equiv.Perm (Fin n), ∏ i : I × Fin d,
          ((visits L π bin (v i.1) i.2).choose (a i):ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)):ℝ) -
        (A.card:ℝ)/(n:ℝ)^(r+1)/D| ≤ δ/D := by
  classical
  obtain ⟨N,hN,h⟩ := uniform_hit_l1 K hK g hg r δ hδ
  refine ⟨N,hN,?_⟩
  intro n hn L d I _ v a num bin
  dsimp only
  let A := Finset.univ.filter (Fits bin num)
  let D := ∏ i : I × Fin d, ((a i).factorial : ℝ)
  have hD : 0<D := Finset.prod_pos (fun i _ => by positivity)
  rw [binned_ordered_moment L bin v a num, ← Finset.sum_filter, ← sub_div,
      abs_div, abs_of_pos hD]
  exact div_le_div_of_nonneg_right
    ((mask_error L (fun k => v (num k).1.1) A).trans (h n hn L _)) hD.le

end
end FiniteGroupBirthday.Latin.Stronger.FiniteBins
