import FiniteGroupBirthday.Latin.SiteMomentReduction
import FiniteGroupBirthday.Latin.OccupancyReduction

/-! Quantitative bridge from the actual permutation hit laws to uniform mixed
binomial moments. All probability estimates are premises; the estimates here
concern counting, scaling and the rational-time rounding only. -/

open Finset
open scoped BigOperators

namespace FiniteGroupBirthday.Latin.UniformMomentBridge

open SeparatedTimes SiteMomentReduction
noncomputable section
open Classical

/-- Probability of the prescribed states at distinct POSITIVE times.
The labels need not be distinct: repeated sites are essential for moments. -/
def jointHitProb {n m R : ℕ} (L : Schedule n) (e : Alloc R m)
    (v : Fin R → Fin n) : ℝ :=
  ((univ.filter (fun π : Equiv.Perm (Fin n) =>
    ∀ k, stateAt L π ((e k).val+1) = v k)).card : ℝ) /
    Fintype.card (Equiv.Perm (Fin n))

theorem jointHitProb_nonneg {n m R : ℕ} (L : Schedule n) (e : Alloc R m)
    (v : Fin R → Fin n) : 0 ≤ jointHitProb L e v := by
  unfold jointHitProb
  positivity

/-- Uniform in schedules, ordered time allocations, and all site assignments. -/
def SeparatedHitLaw : Prop :=
  ∀ K : ℕ, 0 < K → ∀ g : Fin K, 0 < g.val → ∀ r : ℕ,
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ L : Schedule n,
      ∀ (e : Alloc (r+1) (interiorTime n K g)) (v : Fin (r+1) → Fin n),
        ¬ Short e → |jointHitProb L e v * (n:ℝ)^(r+1) - 1| ≤ η

/-- The all-distinct-times bound is needed even for adjacent or early hits. -/
def AllHitUpper : Prop :=
  ∀ K : ℕ, 0 < K → ∀ g : Fin K, 0 < g.val → ∀ r : ℕ,
    ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ L : Schedule n,
      ∀ (e : Alloc (r+1) (interiorTime n K g)) (v : Fin (r+1) → Fin n),
        jointHitProb L e v * (n:ℝ)^(r+1) ≤ B

/-- The downstream hypothesis; this concerns the actual finite permutation
model, at a fixed rational interior time, uniformly in the marked sites. -/
def UniformMixedMoments : Prop :=
  ∀ K : ℕ, 0 < K → ∀ g : Fin K, 0 < g.val →
    ∀ (I : Type) [Fintype I] (a : I → ℕ) (δ : ℝ), 0 < δ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (L : Schedule n) (v : I ↪ Fin n),
        |(∑ π : Equiv.Perm (Fin n),
            ∏ i, ((visitCount L π (interiorTime n K g) (v i)).choose (a i) : ℝ)) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) -
          ∏ i, MomentLimit.powerWeight ((g.val:ℝ)/K) (a i)| ≤ δ

/-- A change of numbering preserves the event exactly. -/
theorem orderedProb_eq_joint {I : Type*} [Fintype I]
    {n m R : ℕ} (L : Schedule n) (v : I ↪ Fin n) (a : I → ℕ)
    (num : Fin R ≃ Slots a) (e : Alloc R m) :
    orderedProb (fun π i t => stateAt L π (t.val+1) = v i) (reindex num e) =
      jointHitProb L e (fun k => v (num k).1) := by
  classical
  unfold orderedProb jointHitProb
  apply congrArg (fun s : Finset (Equiv.Perm (Fin n)) =>
    (s.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ))
  apply Finset.ext
  intro π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h k
    simpa [reindex] using h (num k)
  · intro h z
    obtain ⟨k,rfl⟩ := num.surjective z
    simpa [reindex] using h k

/-- Rounding on the rational mesh, and subtracting at most k previously
occupied slots, perturbs a single normalized factor by at most (k+1)/n. -/
private theorem factor_error {n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (g : Fin K) (k : ℕ) :
    |((interiorTime n K g-k:ℕ):ℝ)/n - (g.val:ℝ)/K| ≤ ((k:ℝ)+1)/n := by
  let m := interiorTime n K g
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hloN : m * K ≤ n*g.val := Nat.div_mul_le_self _ _
  have hupN : n*g.val ≤ (m+1)*K := by
    apply Nat.le_of_lt
    exact (Nat.div_lt_iff_lt_mul hK).1 (Nat.lt_succ_self m)
  have hlo : (m:ℝ)*K ≤ (n:ℝ)*g.val := by exact_mod_cast hloN
  have hup : (n:ℝ)*g.val ≤ ((m:ℝ)+1)*K := by exact_mod_cast hupN
  have hsub : ((m-k:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m k
  have hsub' : (m:ℝ) ≤ ((m-k:ℕ):ℝ)+k := by
    exact_mod_cast (show m ≤ m-k+k by omega)
  have h1 : ((m-k:ℕ):ℝ)/n ≤ (g.val:ℝ)/K :=
    (div_le_div_iff₀ hn' hK').2 (by
      exact (mul_le_mul_of_nonneg_right hsub hK'.le).trans (by simpa [mul_comm] using hlo))
  rw [abs_of_nonpos (sub_nonpos.mpr h1)]
  change -(((m-k:ℕ):ℝ)/n - (g.val:ℝ)/K) ≤ ((k:ℝ)+1)/n
  have h2 : (g.val:ℝ)/K ≤ ((m-k:ℕ):ℝ)/n + ((k:ℝ)+1)/n := by
    rw [← add_div]
    apply (div_le_div_iff₀ hK' hn').2
    have hz := mul_le_mul_of_nonneg_right hsub' hK'.le
    nlinarith only [hz,hup]
  linarith

/-- Explicit scalar normalization error, valid even when m < R.
The constant R² is conservative and independent of the schedule. -/
theorem normalized_descFactorial_error {n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (g : Fin K) (R : ℕ) :
    |((interiorTime n K g).descFactorial R:ℝ)/(n:ℝ)^R -
      ((g.val:ℝ)/K)^R| ≤ (R:ℝ)^2/n := by
  let m := interiorTime n K g
  let a : ℝ := (g.val:ℝ)/K
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hK' : (0:ℝ)<K := by exact_mod_cast hK
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    apply (div_le_iff₀ hK').2
    have hg : (g.val:ℝ) ≤ K := by exact_mod_cast g.isLt.le
    simpa using hg
  induction R with
  | zero => simp
  | succ k ih =>
    let x : ℝ := ((m-k:ℕ):ℝ)/n
    let b : ℝ := (m.descFactorial k:ℝ)/(n:ℝ)^k
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 := by
      apply (div_le_iff₀ hn').2
      have hmn : m ≤ n := (interiorTime_lt hn g).le
      have h : ((m-k:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.sub_le m k).trans hmn
      simpa using h
    have hap : 0 ≤ a^k := pow_nonneg ha _
    have hap1 : a^k ≤ 1 := pow_le_one₀ ha ha1
    have hb : |b-a^k| ≤ (k:ℝ)^2/n := ih
    have hf : |x-a| ≤ ((k:ℝ)+1)/n := factor_error hn hK g k
    have he : ((m.descFactorial (k+1):ℕ):ℝ)/(n:ℝ)^(k+1) = x*b := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      dsimp [x,b]
      field_simp [ne_of_gt hn'] <;> ring
    change |((m.descFactorial (k+1):ℕ):ℝ)/(n:ℝ)^(k+1)-a^(k+1)| ≤ _
    rw [he, pow_succ]
    calc
      |x*b - a^k*a| = |x*(b-a^k) + a^k*(x-a)| := by congr 1; ring
      _ ≤ |x*(b-a^k)| + |a^k*(x-a)| := abs_add_le _ _
      _ = x*|b-a^k| + a^k*|x-a| := by simp [abs_mul, abs_of_nonneg hx, abs_of_nonneg hap]
      _ ≤ |b-a^k| + |x-a| := by
        have h₁ := mul_le_mul_of_nonneg_right hx1 (abs_nonneg (b-a^k))
        have h₂ := mul_le_mul_of_nonneg_right hap1 (abs_nonneg (x-a))
        linarith
      _ ≤ (k:ℝ)^2/n + ((k:ℝ)+1)/n := add_le_add hb hf
      _ ≤ ((k+1:ℕ):ℝ)^2/n := by
        rw [← add_div, Nat.cast_succ]
        apply div_le_div_of_nonneg_right _ hn'.le
        have hk : (0:ℝ) ≤ k := by positivity
        nlinarith only [hk]

/-- Positive-order mixed moment bound: the short contribution is O(1/n),
not just a vanishing fraction of the time allocations. -/
theorem scaled_mixed_error {I : Type*} [Fintype I] {n K r : ℕ}
    (hn : 0<n) (hK : 0<K) (g : Fin K) (L : Schedule n) (v : I ↪ Fin n)
    (a : I → ℕ) (num : Fin (r+1) ≃ Slots a)
    (η B : ℝ) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (long : ∀ (e : Alloc (r+1) (interiorTime n K g)) (w : Fin (r+1) → Fin n),
      ¬ Short e → |jointHitProb L e w*(n:ℝ)^(r+1)-1| ≤ η)
    (upper : ∀ (e : Alloc (r+1) (interiorTime n K g)) (w : Fin (r+1) → Fin n),
      jointHitProb L e w*(n:ℝ)^(r+1) ≤ B) :
    |(∑ π : Equiv.Perm (Fin n), ∏ i, ((visitCount L π (interiorTime n K g) (v i)).choose (a i):ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)):ℝ) -
        ∏ i, MomentLimit.powerWeight ((g.val:ℝ)/K) (a i)| ≤
      (η + (((3*(r+1)+4*(r+1)^2:ℕ):ℝ)*(B+1)+((r+1:ℕ):ℝ)^2)/n) /
        (∏ i, ((a i).factorial:ℝ)) := by
  classical
  let m := interiorTime n K g
  let R := r+1
  let C := 3*R+4*R^2
  let z : ℝ := (n:ℝ)^R
  let D : ℝ := ∏ i, ((a i).factorial:ℝ)
  let A : ℝ := (g.val:ℝ)/K
  have hD : 0<D := Finset.prod_pos (fun i _ => by positivity)
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hz : 0<z := by dsimp [z]; positivity
  let hit := fun (π : Equiv.Perm (Fin n)) i (t : Fin m) => stateAt L π (t.val+1) = v i
  have hex : ∀ π i j t, hit π i t → hit π j t → i=j :=
    fun _ _ _ _ hi hj => v.injective (hi.symm.trans hj)
  have scaled (e : Alloc R m) (E : ℝ)
      (h : |jointHitProb L e (fun k => v (num k).1)*z-1| ≤ E) :
      |orderedProb hit (reindex num e)-1/z| ≤ E/z := by
    change |orderedProb (fun π i t => stateAt L π (t.val+1) = v i)
      (reindex num e)-1/z| ≤ E/z
    rw [orderedProb_eq_joint]
    apply (le_div_iff₀ hz).2
    calc
      _ = |(jointHitProb L e (fun k => v (num k).1)-1/z)*z| := by
        rw [abs_mul, abs_of_pos hz]
      _ = |jointHitProb L e (fun k => v (num k).1)*z-1| := by
        rw [sub_mul, div_mul_cancel₀ 1 (ne_of_gt hz)]
      _ ≤ E := h
  have hlong (e : Alloc R m) (he : ¬ Short e) :
      |orderedProb hit (reindex num e)-1/z| ≤ η/z :=
    scaled e η (long e _ he)
  have hshort (e : Alloc R m) (_ : Short e) :
      |orderedProb hit (reindex num e)-1/z| ≤ (B+1)/z := by
    apply scaled
    have hp := mul_nonneg (jointHitProb_nonneg L e (fun k => v (num k).1)) hz.le
    have hu := upper e (fun k => v (num k).1)
    change jointHitProb L e (fun k => v (num k).1)*z ≤ B at hu
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have herr := mixed_error hit hex a num (1/z) (η/z) ((B+1)/z)
    (div_nonneg hη hz.le) (div_nonneg (by linarith) hz.le) hlong hshort
  let M : ℝ := (∑ π : Equiv.Perm (Fin n),
    ∏ i, ((visitCount L π m (v i)).choose (a i):ℝ)) /
      (Fintype.card (Equiv.Perm (Fin n)):ℝ)
  let F : ℝ := (m.descFactorial R:ℝ)
  have hM : |M-F*(1/z)/D| ≤ (F*(η/z)+((C*m^r:ℕ):ℝ)*((B+1)/z))/D := by
    simpa only [M,F,D,C,R,hit,hitCard_schedule] using herr
  have hmn : m≤n := (interiorTime_lt hn g).le
  have hF : F≤z := by
    change (m.descFactorial R:ℝ) ≤ (n:ℝ)^R
    have h := (Nat.descFactorial_le_pow m R).trans (Nat.pow_le_pow_left hmn R)
    exact_mod_cast h
  have hmpr : ((m:ℝ)^r)≤(n:ℝ)^r := by
    exact_mod_cast Nat.pow_le_pow_left hmn r
  have hFη : F*(η/z)≤η := by
    have h := mul_le_mul_of_nonneg_right hF (div_nonneg hη hz.le)
    calc
      _ ≤ z*(η/z) := h
      _ = η := by field_simp [ne_of_gt hz]
  have hshort' : ((C*m^r:ℕ):ℝ)*((B+1)/z) ≤ (C:ℝ)*(B+1)/n := by
    rw [Nat.cast_mul,Nat.cast_pow]
    calc
      _ ≤ ((C:ℝ)*(n:ℝ)^r)*((B+1)/z) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmpr (by positivity))
          (div_nonneg (by linarith) hz.le)
      _ = _ := by dsimp [z,R]; rw [pow_succ]; field_simp [ne_of_gt hn'] <;> ring
  have hnorm : |F*(1/z)/D-A^R/D| ≤ ((R:ℝ)^2/n)/D := by
    rw [← sub_div, abs_div, abs_of_pos hD, mul_one_div]
    exact div_le_div_of_nonneg_right (normalized_descFactorial_error hn hK g R) hD.le
  have hR : (∑ i, a i) = R := by
    have h := Fintype.card_congr num
    simpa [Fintype.card_sigma] using h.symm
  have hprod : (∏ i, MomentLimit.powerWeight A (a i)) = A^R/D := by
    simp only [MomentLimit.powerWeight, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hR, D]
  change |M-∏ i, MomentLimit.powerWeight A (a i)| ≤ _
  rw [hprod]
  calc
    _ ≤ |M-F*(1/z)/D| + |F*(1/z)/D-A^R/D| := abs_sub_le _ _ _
    _ ≤ (F*(η/z)+((C*m^r:ℕ):ℝ)*((B+1)/z))/D + ((R:ℝ)^2/n)/D :=
      add_le_add hM hnorm
    _ ≤ (η+(C:ℝ)*(B+1)/n)/D + ((R:ℝ)^2/n)/D :=
      add_le_add (div_le_div_of_nonneg_right (add_le_add hFη hshort') hD.le) le_rfl
    _ = _ := by dsimp [C,R,D]; ring

/-- Uniform convergence follows for every fixed multiplicity vector.
Order zero has a constant moment (including an empty label set). -/
theorem uniformMixedMoments_of_hitLaw (hL : SeparatedHitLaw) (hU : AllHitUpper) :
    UniformMixedMoments := by
  classical
  intro K hK g hg I _ a δ hδ
  let R := ∑ i, a i
  let D : ℝ := ∏ i, ((a i).factorial:ℝ)
  have hD : 0<D := Finset.prod_pos (fun i _ => by positivity)
  by_cases hR : R=0
  · have haz : ∀ i, a i=0 := by
      intro i
      have h := Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ i)
      change a i ≤ R at h
      omega
    refine ⟨1,fun n hn L v => ?_⟩
    simp only [haz, Nat.choose_zero_right, Nat.cast_one, Finset.prod_const_one,
      MomentLimit.powerWeight, pow_zero, Nat.factorial_zero, div_one]
    have hΩ : (Fintype.card (Equiv.Perm (Fin n)):ℝ) ≠ 0 := by positivity
    simpa [hΩ] using hδ.le
  · obtain ⟨r,hr⟩ : ∃ r : ℕ, R=r+1 := ⟨R-1,by omega⟩
    have hcard : Fintype.card (Fin (r+1)) = Fintype.card (Slots a) := by
      simp [Fintype.card_sigma, ← hr, R]
    let num : Fin (r+1) ≃ Slots a := Fintype.equivOfCardEq hcard
    let η : ℝ := δ*D/2
    have hη : 0<η := by dsimp [η]; positivity
    obtain ⟨B,hB,N₁,hN₁⟩ := hU K hK g hg r
    obtain ⟨N₂,hN₂⟩ := hL K hK g hg r η hη
    let C : ℝ := ((3*(r+1)+4*(r+1)^2:ℕ):ℝ)*(B+1)+((r+1:ℕ):ℝ)^2
    obtain ⟨N₀,hN₀⟩ := exists_nat_gt (C/η)
    refine ⟨max 1 (max N₀ (max N₁ N₂)), ?_⟩
    intro n hn L v
    have hnpos : 0<n := by omega
    have hn' : (0:ℝ)<n := by exact_mod_cast hnpos
    have hn₀ : N₀≤n := by omega
    have hn₁ : N₁≤n := by omega
    have hn₂ : N₂≤n := by omega
    have hC : C/(n:ℝ) ≤ η := by
      apply (div_le_iff₀ hn').2
      have hn₀' : (N₀:ℝ)≤n := by exact_mod_cast hn₀
      have h := (div_lt_iff₀ hη).1 (hN₀.trans_le hn₀')
      linarith
    have hv := scaled_mixed_error hnpos hK g L v a num η B hη.le hB
      (hN₂ n hn₂ L) (hN₁ n hn₁ L)
    change _ ≤ (η+C/n)/D at hv
    apply hv.trans
    apply (div_le_iff₀ hD).2
    dsimp [η] at hC ⊢
    linarith

#print axioms normalized_descFactorial_error
#print axioms scaled_mixed_error
#print axioms uniformMixedMoments_of_hitLaw

end
end FiniteGroupBirthday.Latin.UniformMomentBridge
