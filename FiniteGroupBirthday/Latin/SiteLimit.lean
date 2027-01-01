import FiniteGroupBirthday.Latin.UniformMomentBridge

/-! From the uniform mixed binomial moments of the actual walk to the
one- and two-site cell estimates used by the empirical occupancy theorem.
The integer observation time is rounded down; the moving Poisson mean
and its limiting rational value are explicitly distinguished. -/

open Filter Topology Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.SiteLimit
noncomputable section
open Empirical MomentLimit UniformMomentBridge

/-- A schedule and a prescribed injection of marked sites. -/
structure Marked (I : Type) (n : ℕ) where
  schedule : Schedule n
  sites : I ↪ Fin n

private theorem uniform_mixed_avg {Ω : Type*} [Fintype Ω]
    (X Y : Ω → ℕ) (s t : ℕ) :
    Exact.mixed (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) X Y s t =
      avg (fun ω => ((X ω).choose s : ℝ) * ((Y ω).choose t : ℝ)) := by
  rw [Exact.mixed, ← avg_weight]
  apply Finset.sum_congr rfl
  intro ω _
  ring

private theorem uniform_atom_avg {Ω : Type*} [Fintype Ω]
    (X Y : Ω → ℕ) (j k : ℕ) :
    Exact.exactPMF (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) X Y j k =
      avg (fun ω => if X ω = j ∧ Y ω = k then 1 else 0) := by
  rw [Exact.exactPMF, ← avg_weight]

/-- Sequential criterion for uniform estimates, allowing the object being
estimated to live in a different finite-size type for each n. -/
private theorem uniform_of_paths {A : ℕ → Type} (f : ∀ n, A n → ℝ)
    (h : ∀ (ns : ℕ → ℕ) (xs : ∀ i, A (ns i)),
      (∀ i, i ≤ ns i) → Tendsto (fun i => f (ns i) (xs i)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a : A n, |f n a| ≤ δ := by
  classical
  by_contra! hFail
  have bad (i : ℕ) : ∃ q : Σ n, A n, i ≤ q.1 ∧ δ < |f q.1 q.2| := by
    obtain ⟨n,hn,a,ha⟩ := hFail i
    exact ⟨⟨n,a⟩,hn,ha⟩
  choose q hq using bad
  have hc := h (fun i => (q i).1) (fun i => (q i).2) (fun i => (hq i).1)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hc δ hδ
  have hs := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hs
  exact (not_lt_of_ge (hq N).2.le) hs

/-- The upstream uniform estimate implies each moving-sequence limit. -/
private theorem marked_product_limit (hmom : UniformMixedMoments)
    {K : ℕ} (hK : 0 < K) (g : Fin K) (hg : 0 < g.val)
    {I : Type} [Fintype I] (a : I → ℕ)
    (ns : ℕ → ℕ) (xs : ∀ i, Marked I (ns i)) (hns : ∀ i, i ≤ ns i) :
    Tendsto (fun i => avg (fun π : Equiv.Perm (Fin (ns i)) =>
      ∏ s : I, ((visitCount (xs i).schedule π (interiorTime (ns i) K g)
        ((xs i).sites s)).choose (a s) : ℝ))) atTop
      (𝓝 (∏ s : I, powerWeight ((g.val : ℝ)/K) (a s))) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := hmom K hK g hg I a (ε/2) (by positivity)
  refine ⟨N, fun i hi => ?_⟩
  rw [Real.dist_eq]
  have h := hN (ns i) (hi.trans (hns i)) (xs i).schedule (xs i).sites
  exact lt_of_le_of_lt h (half_lt_self hε)

/-- The error caused by rounding the observation time is less than one
observation, i.e. 1/n in the Poisson mean. -/
private theorem mean_rounding {n K : ℕ} (hn : 0 < n) (g : Fin K) :
    |(interiorTime n K g : ℝ)/n - (g.val : ℝ)/K| < 1/(n:ℝ) := by
  have hK : 0 < K := (Nat.zero_le g.val).trans_lt g.isLt
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  let m := interiorTime n K g
  let rem := (n*g.val) % K
  have heqNat : m*K + rem = n*g.val := by
    dsimp [m,rem,interiorTime]
    simpa [Nat.mul_comm] using Nat.div_add_mod (n*g.val) K
  have heq : (m:ℝ)*K + (rem:ℝ) = (n:ℝ)*g.val := by exact_mod_cast heqNat
  have hrem : (rem:ℝ) < K := by exact_mod_cast Nat.mod_lt (n*g.val) hK
  have hrewrite : (g.val:ℝ)/K - (m:ℝ)/n = (rem:ℝ)/((n:ℝ)*K) := by
    field_simp [hn'.ne',hK'.ne'] <;> nlinarith
  change |(m:ℝ)/n - (g.val:ℝ)/K| < _
  rw [abs_sub_comm, hrewrite, abs_of_nonneg (by positivity)]
  apply (div_lt_div_iff₀ (mul_pos hn' hK') hn').2
  nlinarith [mul_lt_mul_of_pos_right hrem hn']

private theorem mean_limit {K : ℕ} (g : Fin K)
    (ns : ℕ → ℕ) (hns : ∀ i, i ≤ ns i) :
    Tendsto (fun i => (interiorTime (ns i) K g : ℝ)/ns i) atTop
      (𝓝 ((g.val:ℝ)/K)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨max N 1, fun i hi => ?_⟩
  have hsize : N ≤ ns i := (le_max_left _ _).trans (hi.trans (hns i))
  have hn : 0 < ns i := by
    have : 1 ≤ ns i := (le_max_right _ _).trans (hi.trans (hns i))
    omega
  have hn' : 0 < (ns i:ℝ) := by exact_mod_cast hn
  have hsize' : (N:ℝ) ≤ ns i := by exact_mod_cast hsize
  rw [Real.dist_eq]
  apply (mean_rounding hn g).trans
  exact (div_lt_iff₀ hn').2 (by
    have h := (div_lt_iff₀ hε).1 (hN.trans_le hsize')
    linarith)

private theorem poisson_mean_limit {K : ℕ} (g : Fin K) (c : ℕ)
    (ns : ℕ → ℕ) (hns : ∀ i, i ≤ ns i) :
    Tendsto (fun i => poissonMass ((interiorTime (ns i) K g : ℝ)/ns i) c)
      atTop (𝓝 (poissonMass ((g.val:ℝ)/K) c)) := by
  have hc : Continuous (fun a : ℝ => poissonMass a c) := by
    unfold poissonMass
    exact ((Real.continuous_exp.comp continuous_neg).mul (continuous_id.pow c)).div_const _
  exact hc.continuousAt.tendsto.comp (mean_limit g ns hns)

/-- Two actual visit counts, at the same permutation and distinct sites. -/
private theorem paired_limit (hmom : UniformMixedMoments)
    {K : ℕ} (hK : 0 < K) (g : Fin K) (hg : 0 < g.val) (c : ℕ)
    (ns : ℕ → ℕ) (xs : ∀ i, Marked (Fin 2) (ns i)) (hns : ∀ i, i ≤ ns i) :
    Tendsto (fun i => two (xs i).schedule (interiorTime (ns i) K g) c
      ((xs i).sites 0) ((xs i).sites 1)) atTop
      (𝓝 (poissonMass ((g.val:ℝ)/K) c ^ 2)) := by
  let Ω (i : ℕ) := Equiv.Perm (Fin (ns i))
  let w (i : ℕ) (_ : Ω i) : ℝ := (Fintype.card (Ω i) : ℝ)⁻¹
  let X (i : ℕ) (π : Ω i) := visitCount (xs i).schedule π
    (interiorTime (ns i) K g) ((xs i).sites 0)
  let Y (i : ℕ) (π : Ω i) := visitCount (xs i).schedule π
    (interiorTime (ns i) K g) ((xs i).sites 1)
  have hm (s t : ℕ) : Tendsto (fun i => Exact.mixed (w i) (X i) (Y i) s t)
      atTop (𝓝 (powerWeight ((g.val:ℝ)/K) s * powerWeight ((g.val:ℝ)/K) t)) := by
    simpa [w,X,Y,uniform_mixed_avg,Fin.prod_univ_two] using
      marked_product_limit hmom hK g hg (![s,t] : Fin 2 → ℕ) ns xs hns
  have hp := exactPMF_limit_of_mixed (Ω := Ω) w X Y (fun i π => by
    dsimp [w]; positivity) ((g.val:ℝ)/K) ((g.val:ℝ)/K) hm c c
  have he (i : ℕ) : Exact.exactPMF (w i) (X i) (Y i) c c =
      two (xs i).schedule (interiorTime (ns i) K g) c ((xs i).sites 0) ((xs i).sites 1) := by
    dsimp only [w]
    rw [uniform_atom_avg]
    unfold two hit
    congr 1
    funext π
    by_cases hx : X i π = c <;> by_cases hy : Y i π = c <;>
      simp [X,Y] at hx hy ⊢ <;> simp_all
  simpa only [he,pow_two] using hp

/-- A one-site marginal is the same inversion with second count
identically zero and mean zero; no additional site is needed. -/
private theorem single_limit (hmom : UniformMixedMoments)
    {K : ℕ} (hK : 0 < K) (g : Fin K) (hg : 0 < g.val) (c : ℕ)
    (ns : ℕ → ℕ) (xs : ∀ i, Marked (Fin 1) (ns i)) (hns : ∀ i, i ≤ ns i) :
    Tendsto (fun i => one (xs i).schedule (interiorTime (ns i) K g) c
      ((xs i).sites 0)) atTop (𝓝 (poissonMass ((g.val:ℝ)/K) c)) := by
  let Ω (i : ℕ) := Equiv.Perm (Fin (ns i))
  let w (i : ℕ) (_ : Ω i) : ℝ := (Fintype.card (Ω i) : ℝ)⁻¹
  let X (i : ℕ) (π : Ω i) := visitCount (xs i).schedule π
    (interiorTime (ns i) K g) ((xs i).sites 0)
  let Y (i : ℕ) (_ : Ω i) : ℕ := 0
  have hm (s t : ℕ) : Tendsto (fun i => Exact.mixed (w i) (X i) (Y i) s t)
      atTop (𝓝 (powerWeight ((g.val:ℝ)/K) s * powerWeight 0 t)) := by
    cases t with
    | zero =>
      simpa [w,X,Y,uniform_mixed_avg,powerWeight,Fin.prod_univ_one] using
        marked_product_limit hmom hK g hg (fun _ : Fin 1 => s) ns xs hns
    | succ t =>
      simp [w,X,Y,Exact.mixed,powerWeight,Nat.choose]
  have hp := exactPMF_limit_of_mixed (Ω := Ω) w X Y (fun i π => by
    dsimp [w]; positivity) ((g.val:ℝ)/K) 0 hm c 0
  have he (i : ℕ) : Exact.exactPMF (w i) (X i) (Y i) c 0 =
      one (xs i).schedule (interiorTime (ns i) K g) c ((xs i).sites 0) := by
    dsimp only [w]
    rw [uniform_atom_avg]
    unfold one hit
    congr 1
    funext π
    by_cases hx : X i π = c <;>
      simp [X,Y] at hx ⊢ <;> simp_all
  simpa only [he,show poissonMass 0 0 = 1 by simp [poissonMass],mul_one] using hp

/-- The factorial moments of actual permutation laws imply precisely the
uniform moving-mean cell bounds required by the empirical TV proof. -/
theorem rationalSiteApprox_of_mixed (hmom : UniformMixedMoments) :
    RationalSiteApprox := by
  classical
  intro K hK g hg c δ hδ
  obtain ⟨N₁,h₁⟩ := uniform_of_paths
    (A := Marked (Fin 1))
    (fun n z => one z.schedule (interiorTime n K g) c (z.sites 0) -
      poissonMass ((interiorTime n K g:ℝ)/n) c)
    (fun ns xs hns => by
      simpa only [sub_self] using
        (single_limit hmom hK g hg c ns xs hns).sub (poisson_mean_limit g c ns hns))
    δ hδ
  obtain ⟨N₂,h₂⟩ := uniform_of_paths
    (A := Marked (Fin 2))
    (fun n z => two z.schedule (interiorTime n K g) c (z.sites 0) (z.sites 1) -
      poissonMass ((interiorTime n K g:ℝ)/n) c ^ 2)
    (fun ns xs hns => by
      simpa only [sub_self] using
        (paired_limit hmom hK g hg c ns xs hns).sub ((poisson_mean_limit g c ns hns).pow 2))
    δ hδ
  refine ⟨max N₁ N₂, fun n hn L => ⟨?_,?_⟩⟩
  · intro x
    let v : Fin 1 ↪ Fin n :=
      ⟨fun _ => x, fun i j _ => Subsingleton.elim i j⟩
    exact h₁ n ((le_max_left _ _).trans hn) ⟨L,v⟩
  · intro x y hxy
    let v : Fin 2 ↪ Fin n :=
      ⟨![x,y], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all⟩
    simpa [v] using h₂ n ((le_max_right _ _).trans hn) ⟨L,v⟩

theorem uniformOccupancy_of_mixed (hmom : UniformMixedMoments) :
    UniformOccupancyClaim :=
  uniformOccupancy_of_sites (rationalSiteApprox_of_mixed hmom)

#print axioms rationalSiteApprox_of_mixed
#print axioms uniformOccupancy_of_mixed
end
end FiniteGroupBirthday.Latin.SiteLimit
