import FiniteGroupBirthday.Latin.Stronger.FiniteBinsInterior

/-! # Prescribed sites at arbitrary real interior densities

A fixed rational mesh point strictly above the desired real density is
chosen once. An exact two-bin mask keeps precisely the first floor(α n)
positive visits. The auxiliary bin contributes a zeroth moment, so no
limit interchange or independence assumption is introduced. -/

open Finset Filter Topology
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.RealInterior
noncomputable section
open Classical Empirical MomentLimit SeparatedTimes SiteMomentReduction FiniteBins

/-- Bin zero is exactly the prefix of length p. -/
def cutBin {m : ℕ} (p : ℕ) : Fin m → Fin 2 :=
  fun t => if t.val < p then 0 else 1

private theorem cutBin_zero {m p : ℕ} (t : Fin m) :
    cutBin p t = 0 ↔ t.val < p := by
  by_cases h : t.val < p <;> simp [cutBin,h]

/-- The size of the retained bin is exactly p, even when p=0. -/
theorem cut_rate {n m p : ℕ} (hp : p ≤ m) :
    rate n (cutBin p : Fin m → Fin 2) 0 = (p:ℝ)/n := by
  classical
  let e : {t : Fin m // cutBin p t = 0} ≃ Fin p :=
    { toFun := fun t => ⟨t.val.val,(cutBin_zero t.val).1 t.property⟩
      invFun := fun t => ⟨⟨t.val,t.isLt.trans_le hp⟩,(cutBin_zero _).2 t.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_subtype,Fintype.card_fin] at hc
  unfold rate
  rw [hc]

/-- This is equality of finite counts, not closeness in probability. -/
theorem cut_visits {n m p : ℕ} (hp : p ≤ m) (L : Schedule n)
    (π : Equiv.Perm (Fin n)) (s : Fin n) :
    visits L π (cutBin p : Fin m → Fin 2) s 0 = visitCount L π p s := by
  classical
  unfold visits hitCard visitCount
  let A := {t : Fin m // cutBin p t = 0 ∧ stateAt L π (t.val+1) = s}
  let B := ↥((range p).filter (fun t => stateAt L π (t+1) = s))
  let e : A ≃ B :=
    { toFun := fun t => ⟨t.val.val,mem_filter.mpr
        ⟨mem_range.mpr ((cutBin_zero t.val).1 t.property.1), t.property.2⟩⟩
      invFun := fun t => ⟨⟨t.val,(mem_range.mp (mem_filter.mp t.property).1).trans_le hp⟩,
        ⟨(cutBin_zero _).2 (mem_range.mp (mem_filter.mp t.property).1),
          (mem_filter.mp t.property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- Keep the decision instance used by the original generic hitCard.
  letI fA : Fintype A :=
    @Subtype.fintype (Fin m) (fun t => cutBin p t = 0 ∧ stateAt L π (t.val+1) = s)
      (fun t => Classical.propDecidable _) (Fin.fintype m)
  calc
    _ = Fintype.card B := @Fintype.card_congr A B fA _ e
    _ = _ := Fintype.card_coe _

/-- Set all multiplicities in bin one to zero. All actual sites and all
permutations remain unchanged. The error is uniform even over p. -/
theorem uniform_cut_moment {K b : ℕ} (hK : 0<K) (g : Fin K) (hg : 0<g.val)
    (a : Fin b → ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ (L : Schedule n) (v : Fin b ↪ Fin n)
      (p : ℕ), p ≤ interiorTime n K g →
      |avg (fun π => ∏ i : Fin b, ((visitCount L π p (v i)).choose (a i):ℝ)) -
        ∏ i : Fin b, powerWeight ((p:ℝ)/n) (a i)| ≤ δ := by
  classical
  let w : Fin b × Fin 2 → ℕ := fun c => if c.2 = 0 then a c.1 else 0
  obtain ⟨N,hN⟩ := uniform_moment K hK g hg w hδ
  refine ⟨N,fun n hn L v p hp => ?_⟩
  let bin : Fin (interiorTime n K g) → Fin 2 := cutBin p
  have hprod (π : Equiv.Perm (Fin n)) :
      (∏ c : Fin b × Fin 2, ((visits L π bin (v c.1) c.2).choose (w c):ℝ)) =
        ∏ i : Fin b, ((visitCount L π p (v i)).choose (a i):ℝ) := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    simp [Fin.prod_univ_two,w,bin,cut_visits hp]
  have hmean :
      (∏ c : Fin b × Fin 2, powerWeight (rate n bin c.2) (w c)) =
        ∏ i : Fin b, powerWeight ((p:ℝ)/n) (a i) := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    simp [Fin.prod_univ_two,w,bin,cut_rate hp,powerWeight]
  simpa only [hprod,hmean] using hN n hn L v bin

/-- An Archimedean rational upper mesh covers every real prefix, for
all n simultaneously, with a strictly positive distance from time n. -/
theorem rational_cover (α : ℝ) (hα : 0<α) (hα1 : α<1) :
    ∃ K : ℕ, 0<K ∧ ∃ g : Fin K, 0<g.val ∧
      ∀ n : ℕ, ⌊α*(n:ℝ)⌋₊ ≤ interiorTime n K g := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(1-α))
  let K := k+2
  let g : Fin K := ⟨k+1,by dsimp [K]; omega⟩
  have hK : 0<K := by dsimp [K]; omega
  have hK' : 0<(K:ℝ) := by exact_mod_cast hK
  have hk' : 1 < (k:ℝ)*(1-α) :=
    (div_lt_iff₀ (sub_pos.mpr hα1)).1 hk
  have hmesh : α*(K:ℝ) ≤ (g.val:ℝ) := by
    dsimp [K,g]
    push_cast
    nlinarith
  refine ⟨K,hK,g,by dsimp [g]; omega,fun n => ?_⟩
  have hf := Nat.floor_le (mul_nonneg hα.le (Nat.cast_nonneg n))
  have h₁ : (⌊α*(n:ℝ)⌋₊:ℝ)*(K:ℝ) ≤ α*(n:ℝ)*(K:ℝ) :=
    mul_le_mul_of_nonneg_right hf hK'.le
  have h₂ : α*(n:ℝ)*(K:ℝ) ≤ (n:ℝ)*(g.val:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hmesh (Nat.cast_nonneg n)]
  change ⌊α*(n:ℝ)⌋₊ ≤ (n*g.val)/K
  apply (Nat.le_div_iff_mul_le hK).2
  exact_mod_cast h₁.trans h₂

/-- The actual floored bin rate converges to the prescribed real α. -/
theorem floor_rate_limit (α : ℝ) (hα : 0≤α)
    (ns : ℕ → ℕ) (hns : ∀ i, i≤ns i) :
    Tendsto (fun i => (⌊α*(ns i:ℝ)⌋₊:ℝ)/(ns i:ℝ)) atTop (𝓝 α) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨max N 1,fun i hi => ?_⟩
  have hsize : N≤ns i := (le_max_left _ _).trans (hi.trans (hns i))
  have hn : 0<ns i := by
    have : 1≤ns i := (le_max_right _ _).trans (hi.trans (hns i))
    omega
  have hn' : 0<(ns i:ℝ) := by exact_mod_cast hn
  have hs' : (N:ℝ)≤ns i := by exact_mod_cast hsize
  let p := ⌊α*(ns i:ℝ)⌋₊
  have hlo : (p:ℝ) ≤ α*(ns i:ℝ) :=
    Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg _))
  have hup : α*(ns i:ℝ) < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have hq : (p:ℝ)/(ns i:ℝ) ≤ α := (div_le_iff₀ hn').2 hlo
  have hdiff : α-(p:ℝ)/(ns i:ℝ) < 1/(ns i:ℝ) := by
    apply (lt_div_iff₀ hn').2
    have he : ((p:ℝ)/(ns i:ℝ))*(ns i:ℝ) = p :=
      div_mul_cancel₀ _ hn'.ne'
    nlinarith only [hup,he]
  rw [Real.dist_eq]
  change |(p:ℝ)/(ns i:ℝ)-α| < ε
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hq)]
  exact hdiff.trans ((div_lt_iff₀ hn').2 (by
    have h := (div_lt_iff₀ hε).1 (hN.trans_le hs')
    nlinarith only [h]))

private theorem indicator_product {b : ℕ} (x a : Fin b → ℕ) :
    (∏ i, atomInd (x i) (a i)) = (if ∀ i,x i=a i then (1:ℝ) else 0) := by
  classical
  by_cases h : ∀ i,x i=a i
  · simp [atomInd,h]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (mem_univ i) (by simp [atomInd,hi])

/-- Match the literal raw-count contract, rather than a different PMF. -/
theorem fixedSiteAtom_eq_avg {n b : ℕ} (L : Schedule n) (v : Fin b ↪ Fin n)
    (m : ℕ) (a : Fin b → ℕ) :
    Contract.fixedSiteAtom L v m a =
      avg (fun π => ∏ i, atomInd (visitCount L π m (v i)) (a i)) := by
  classical
  -- The raw definition's predicate is on functions, so Lean coerces the
  -- permutation finset by an injective image. Transport this image back
  -- to the original permutations before comparing the counts.
  let f : Equiv.Perm (Fin n) → (Fin n → Fin n) := fun π => π
  have hf : Function.Injective f := by
    intro π ρ h
    apply Equiv.ext
    intro t
    exact congrFun h t
  let A := (univ : Finset (Equiv.Perm (Fin n))).filter
    (fun π => ∀ i, visitCount L π m (v i) = a i)
  -- Parameterize the numerator by its exact decision procedures.
  let R := fun q : Fin n → Fin n =>
    ∀ i, Contract.rawCount L.start (Contract.physical L) q m (v i) = a i
  have hnum (deq : DecidableEq (Fin n → Fin n)) (dp : DecidablePred R) :
      ((@Finset.filter _ R dp (@Finset.image _ _ deq f univ)).card : ℝ) =
        (A.card:ℝ) := by
    letI : DecidableEq (Fin n → Fin n) := deq
    -- Both finite sets use the very same image instance, and equality of
    -- the filters is proved by their membership predicates.
    let B := @Finset.image _ _ deq f A
    have hsame : @Finset.filter _ R dp (@Finset.image _ _ deq f univ) = B := by
      ext q
      simp only [mem_filter,mem_image,R,A,B,mem_univ,true_and]
      constructor
      · rintro ⟨⟨π,rfl⟩,hr⟩
        refine ⟨π,?_,rfl⟩
        intro i
        rw [← Contract.rawCount_physical L π m (v i)]
        exact hr i
      · rintro ⟨π,hπ,rfl⟩
        refine ⟨⟨π,rfl⟩,?_⟩
        intro i
        change Contract.rawCount L.start (Contract.physical L) π m (v i) = a i
        rw [Contract.rawCount_physical L π m (v i)]
        exact hπ i
    have hcard : B.card = A.card := Finset.card_image_of_injective A hf
    calc
      _ = (B.card:ℝ) := congrArg (fun S : Finset (Fin n → Fin n) => (S.card:ℝ)) hsame
      _ = _ := congrArg (fun k : ℕ => (k:ℝ)) hcard
  unfold Contract.fixedSiteAtom avg
  -- The coercion is elaborated as Finset's monadic bind/pure, not image
  -- definitionally. These pinned Mathlib lemmas identify the two.
  simp only [Finset.bind_def,Finset.pure_def,Finset.sup_singleton_apply]
  apply congrArg (fun x : ℝ => x / (Fintype.card (Equiv.Perm (Fin n)):ℝ))
  calc
    _ = (A.card:ℝ) := hnum _ _
    _ = _ := by
      simp_rw [indicator_product]
      simp only [A,Finset.sum_boole]

/-- Convergence along every moving sequence of actual schedules and sites. -/
theorem atom_on_paths (α : ℝ) (hα : 0<α) (hα1 : α<1)
    {b : ℕ} (a : Fin b → ℕ)
    (ns : ℕ → ℕ) (hns : ∀ i, i≤ns i)
    (L : ∀ i, Schedule (ns i)) (v : ∀ i, Fin b ↪ Fin (ns i)) :
    Tendsto (fun i => Contract.fixedSiteAtom (L i) (v i) ⌊α*(ns i:ℝ)⌋₊ a)
      atTop (𝓝 (∏ j, poissonMass α (a j))) := by
  obtain ⟨K,hK,g,hg,hcover⟩ := rational_cover α hα hα1
  let Ω := fun i => Equiv.Perm (Fin (ns i))
  let p := fun i => ⌊α*(ns i:ℝ)⌋₊
  let w := fun i (_ : Ω i) => (Fintype.card (Ω i):ℝ)⁻¹
  let X := fun i (π : Ω i) (j : Fin b) => visitCount (L i) π (p i) (v i j)
  have hm (c : Fin b → ℕ) :
      Tendsto (fun i => avg (fun π => ∏ j, ((X i π j).choose (c j):ℝ))) atTop
        (𝓝 (∏ j, powerWeight α (c j))) := by
    let M := fun i => avg (fun π => ∏ j, ((X i π j).choose (c j):ℝ))
    let Q := fun i => ∏ j, powerWeight ((p i:ℝ)/(ns i:ℝ)) (c j)
    have herr : Tendsto (fun i => M i-Q i) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.2
      intro ε hε
      obtain ⟨N,hN⟩ := uniform_cut_moment hK g hg c (by linarith : 0<ε/2)
      refine ⟨N,fun i hi => ?_⟩
      rw [Real.dist_eq,sub_zero]
      exact (hN (ns i) (hi.trans (hns i)) (L i) (v i) (p i) (hcover (ns i))).trans_lt
        (half_lt_self hε)
    have hQ : Tendsto Q atTop (𝓝 (∏ j, powerWeight α (c j))) := by
      apply tendsto_finset_prod
      intro j _
      exact ((floor_rate_limit α hα.le ns hns).pow (c j)).div_const _
    simpa only [sub_add_cancel,zero_add] using herr.add hQ
  have hv := vector_atom_limit (Ω:=Ω) (l:=atTop) (univ : Finset (Fin b))
    X (fun _ => α) w (fun i π => by dsimp [w]; positivity) 1
    (fun c => by simpa only [w,avg_weight,one_mul] using hm c) a
  have he : (fun i => Contract.fixedSiteAtom (L i) (v i) (p i) a) =
      (fun i => avg (fun π => ∏ j, atomInd (X i π j) (a j))) := by
    funext i
    exact fixedSiteAtom_eq_avg (L i) (v i) (p i) a
  change Tendsto (fun i => Contract.fixedSiteAtom (L i) (v i) (p i) a)
    atTop (𝓝 (∏ j, poissonMass α (a j)))
  rw [he]
  simpa only [w,avg_weight,one_mul] using hv

/-- The original literal fixed-site contract, for every real 0<α<1.
The single threshold N is uniform in actual schedules and prescribed
distinct marked sites, and can depend only on α,b,a,ε. -/
theorem fixedSiteAtom_real : Contract.FixedSiteAtomClaim := by
  classical
  intro α hα hα1 b hb a ε hε
  by_contra! hbad
  have bad (i : ℕ) : ∃ n : ℕ, i≤n ∧ ∃ (L : Schedule n) (v : Fin b ↪ Fin n),
      ε < |Contract.fixedSiteAtom L v ⌊α*(n:ℝ)⌋₊ a - ∏ j, poissonMass α (a j)| := by
    obtain ⟨n,hn,L,v,hfail⟩ := hbad (max (i+1) b) (by omega) (by omega)
    exact ⟨n,by omega,L,v,hfail⟩
  choose ns hns L v hfail using bad
  have h := atom_on_paths α hα hα1 a ns hns L v
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.1 h ε hε
  have hc := hM M le_rfl
  rw [Real.dist_eq] at hc
  exact (not_lt_of_ge (hfail M).le) hc

#print axioms uniform_cut_moment
#print axioms atom_on_paths
#print axioms fixedSiteAtom_real

end
end FiniteGroupBirthday.Latin.Stronger.RealInterior
