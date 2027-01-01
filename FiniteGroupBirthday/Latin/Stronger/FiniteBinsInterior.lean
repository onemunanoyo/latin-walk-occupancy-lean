import FiniteGroupBirthday.Latin.Stronger.FiniteBinsTail

/-! # Actual marked-site vector atoms at an interior observation time

Here the bin assignment may change with n. The centering always uses
the moving vector of actual bin rates, not a fixed rational Poisson mean.
We use compactness solely to invert along convergent subsequences. -/
open Finset Filter Topology
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.FiniteBins
noncomputable section
open Classical Empirical SeparatedTimes MomentLimit

variable {I : Type} [Fintype I] {d : ℕ}

private theorem slots_product {R : ℕ} (a : I × Fin d → ℕ)
    (num : Fin R ≃ Slots a) (rates : Fin d → ℝ) :
    (∏ k, rates (num k).1.2) / (∏ i, ((a i).factorial : ℝ)) =
      ∏ i, powerWeight (rates i.2) (a i) := by
  simp only [powerWeight, Finset.prod_div_distrib]
  congr 1
  calc
    _ = ∏ z : Slots a, rates z.1.2 := num.prod_comp (fun z : Slots a => rates z.1.2)
    _ = _ := by rw [Fintype.prod_sigma]; simp

/-- All fixed-order moments, now with the usual per-coordinate normalization
and with no supplied numbering or omitted zero-order case. -/
theorem uniform_moment (K : ℕ) (hK : 0<K) (g : Fin K) (hg : 0<g.val)
    (a : I × Fin d → ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (L : Schedule n) (v : I ↪ Fin n)
      (bin : Fin (interiorTime n K g) → Fin d),
      |avg (fun π => ∏ i : I × Fin d, ((visits L π bin (v i.1) i.2).choose (a i):ℝ)) -
        ∏ i, powerWeight (rate n bin i.2) (a i)| ≤ δ := by
  classical
  let R := ∑ i, a i
  let D : ℝ := ∏ i, ((a i).factorial:ℝ)
  have hD : 0<D := Finset.prod_pos (fun i _ => by positivity)
  by_cases hR : R=0
  · have haz (i) : a i=0 := by
      have h := Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ i)
      change a i ≤ R at h
      omega
    refine ⟨1,fun n _ L v bin => ?_⟩
    simpa only [haz,Nat.choose_zero_right,Nat.cast_one,Finset.prod_const_one,avg_const,
      powerWeight,pow_zero,Nat.factorial_zero,div_one,sub_self,abs_zero] using hδ.le
  · obtain ⟨r,hr⟩ : ∃ r : ℕ, R=r+1 := ⟨R-1,by omega⟩
    have hcard : Fintype.card (Fin (r+1)) = Fintype.card (Slots a) := by
      simp [Fintype.card_sigma, ← hr, R]
    let num : Fin (r+1) ≃ Slots a := Fintype.equivOfCardEq hcard
    obtain ⟨N,_,hN⟩ := binned_factorial_rate K hK g hg r (δ*D) (mul_pos hδ hD)
    refine ⟨N,fun n hn L v bin => ?_⟩
    have h := hN n hn L d I v a num bin
    change |avg _ - _ / _| ≤ (δ*D)/D at h
    have hc : (δ*D)/D = δ := by field_simp [hD.ne']
    rw [slots_product a num _,hc] at h
    exact h

/-- Averages retain all marks simultaneously under the same permutation. -/
def markedAtom {n m : ℕ} (L : Schedule n) (bin : Fin m → Fin d)
    (v : I ↪ Fin n) (x : I × Fin d → ℕ) : ℝ :=
  avg (fun π => ∏ i : I × Fin d, atomInd (visits L π bin (v i.1) i.2) (x i))

def markedMass {m : ℕ} (n : ℕ) (bin : Fin m → Fin d) (x : I × Fin d → ℕ) : ℝ :=
  ∏ i, poissonMass (rate n bin i.2) (x i)

/-- For any sequence whose bin rates converge, the actual marked counts
have the limiting product Poisson atoms. -/
theorem marked_atom_on_rates {K : ℕ} (hK : 0<K) (g : Fin K) (hg : 0<g.val)
    (ns : ℕ → ℕ) (hns : ∀ i, i ≤ ns i) (L : ∀ i, Schedule (ns i))
    (v : ∀ i, I ↪ Fin (ns i)) (bin : ∀ i, Fin (interiorTime (ns i) K g) → Fin d)
    (μ : Fin d → ℝ) (hμ : ∀ j, Tendsto (fun i => rate (ns i) (bin i) j) atTop (𝓝 (μ j)))
    (x : I × Fin d → ℕ) :
    Tendsto (fun i => markedAtom (L i) (bin i) (v i) x) atTop
      (𝓝 (∏ c : I × Fin d, poissonMass (μ c.2) (x c))) := by
  let Ω := fun i => Equiv.Perm (Fin (ns i))
  let w := fun i (_ : Ω i) => (Fintype.card (Ω i):ℝ)⁻¹
  let X := fun i (π : Ω i) (c : I × Fin d) => visits (L i) π (bin i) (v i c.1) c.2
  have hm (a : I × Fin d → ℕ) :
      Tendsto (fun i => avg (fun π => ∏ c, ((X i π c).choose (a c):ℝ))) atTop
        (𝓝 (∏ c, powerWeight (μ c.2) (a c))) := by
    let M := fun i => avg (fun π => ∏ c, ((X i π c).choose (a c):ℝ))
    let P := fun i => ∏ c, powerWeight (rate (ns i) (bin i) c.2) (a c)
    have herr : Tendsto (fun i => M i-P i) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.2
      intro ε hε
      obtain ⟨N,hN⟩ := uniform_moment K hK g hg a (by linarith : 0<ε/2)
      refine ⟨N,fun i hi => ?_⟩
      rw [Real.dist_eq,sub_zero]
      exact (hN (ns i) (hi.trans (hns i)) (L i) (v i) (bin i)).trans_lt (half_lt_self hε)
    have hP : Tendsto P atTop (𝓝 (∏ c, powerWeight (μ c.2) (a c))) := by
      apply tendsto_finset_prod
      intro c _
      exact ((hμ c.2).pow (a c)).div_const _
    simpa only [sub_add_cancel,zero_add] using herr.add hP
  have hv := vector_atom_limit (Ω:=Ω) (l:=atTop) (univ : Finset (I × Fin d))
    X (fun c => μ c.2) w (fun i π => by dsimp [w]; positivity) 1
    (fun a => by simpa only [w,avg_weight,one_mul] using hm a) x
  simpa only [w,avg_weight,one_mul,markedAtom,X] using hv

/-- The actual rates have compact range, including bins that disappear along
a subsequence. Convergence of the rates is *not* an input to this theorem. -/
theorem uniform_marked_atom {K : ℕ} (hK : 0<K) (g : Fin K) (hg : 0<g.val)
    (x : I × Fin d → ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (L : Schedule n)
      (bin : Fin (interiorTime n K g) → Fin d) (v : I ↪ Fin n),
      |markedAtom L bin v x-markedMass n bin x| ≤ δ := by
  classical
  by_contra! hbad
  choose ns hns L bin v hfail using hbad
  have hunit (i j) : rate (ns i) (bin i) j ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · unfold rate; positivity
    · by_cases hn : ns i=0
      · simp [rate,hn]
      · have hle : (univ.filter (fun t => bin i t = j)).card ≤ ns i := by
          calc
            _ ≤ interiorTime (ns i) K g := by simpa using
              (Finset.card_filter_le univ (fun t => bin i t = j))
            _ ≤ ns i := (interiorTime_lt (Nat.pos_of_ne_zero hn) g).le
        apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn : (0:ℝ)<ns i)).2
        exact_mod_cast hle
  let z : ℕ → (Fin d → Set.Icc (0:ℝ) 1) := fun i j => ⟨rate (ns i) (bin i) j,hunit i j⟩
  obtain ⟨q,φ,hφ,hq⟩ := CompactSpace.tendsto_subseq z
  have hq' (j : Fin d) : Tendsto (fun i => rate (ns (φ i)) (bin (φ i)) j) atTop
      (𝓝 (q j).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hq) j)
  have ha := marked_atom_on_rates hK g hg (fun i => ns (φ i))
    (fun i => (hφ.id_le i).trans (hns (φ i))) (fun i => L (φ i))
    (fun i => v (φ i)) (fun i => bin (φ i)) (fun j => (q j).val) hq' x
  have hp : Tendsto (fun i => markedMass (ns (φ i)) (bin (φ i)) x) atTop
      (𝓝 (∏ c, poissonMass (q c.2).val (x c))) := by
    apply tendsto_finset_prod
    intro c _
    have hc : Continuous (fun a : ℝ => poissonMass a (x c)) := by
      unfold poissonMass
      exact ((Real.continuous_exp.comp continuous_neg).mul (continuous_id.pow _)).div_const _
    exact hc.continuousAt.tendsto.comp (hq' c.2)
  have hzero := ha.sub hp
  rw [sub_self] at hzero
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.1 hzero δ hδ
  have hc := hM M le_rfl
  rw [Real.dist_eq,sub_zero] at hc
  exact (not_lt_of_ge (hfail (φ M)).le) hc

end
end FiniteGroupBirthday.Latin.Stronger.FiniteBins
