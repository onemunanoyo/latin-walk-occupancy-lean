import FiniteGroupBirthday.Latin.ExposureLaw
import FiniteGroupBirthday.Latin.ConditionalReservoir
import FiniteGroupBirthday.Latin.DuplicatePivots

/-! Finite probability reductions for Section 3 of latin-range-draft.
The conditional law uses the success-and-duplicate intersection, not a
generic total-variation estimate. -/
namespace FiniteGroupBirthday.Latin.JointHitReduction
open Finset
open FiniteGroupBirthday.Latin
open FiniteGroupBirthday.Latin.BridgeStats
open FiniteGroupBirthday.Latin.ConditionalReservoir
open scoped BigOperators

/-- Product sensitivity on the *rare-event* scale. -/
theorem rare_product (f g : ℕ → ℝ) (b : ℝ) (hb : 0 < b)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ b) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ b)
    (r : ℕ) :
    |(∏ i ∈ range (r+1), f i) - (∏ i ∈ range (r+1), g i)| ≤
      b^r * ∑ i ∈ range (r+1), |f i-g i| := by
  have hf' (i : ℕ) : 0 ≤ f i/b ∧ f i/b ≤ 1 :=
    ⟨div_nonneg (hf i).1 hb.le, (div_le_iff₀ hb).2 (by simpa using (hf i).2)⟩
  have hg' (i : ℕ) : 0 ≤ g i/b ∧ g i/b ≤ 1 :=
    ⟨div_nonneg (hg i).1 hb.le, (div_le_iff₀ hb).2 (by simpa using (hg i).2)⟩
  have h := product_lipschitz (fun i => f i/b) (fun i => g i/b) hf' hg' (r+1)
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    ← sub_div, abs_div, abs_of_pos hb, abs_of_pos (pow_pos hb _), ← Finset.sum_div] at h
  have h' := (div_le_div_iff₀ (pow_pos hb (r+1)) hb).1 h
  rw [pow_succ] at h'
  calc
    _ = (|(∏ i ∈ range (r+1), f i) - (∏ i ∈ range (r+1), g i)| * b)/b := by
      field_simp [hb.ne']
    _ ≤ ((∑ i ∈ range (r+1), |f i-g i|)*(b^r*b))/b :=
      div_le_div_of_nonneg_right h' hb.le
    _ = _ := by field_simp [hb.ne'] <;> ring

theorem abs_avg_le {X : Type*} (D : Finset X) (f : X → ℝ) :
    |avg D f| ≤ avg D (fun x => |f x|) := by
  unfold avg
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ D.card)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem avg_sum {X Y : Type*} (D : Finset X) (E : Finset Y) (f : X → Y → ℝ) :
    avg D (fun x => ∑ y ∈ E, f x y) = ∑ y ∈ E, avg D (fun x => f x y) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Averaged independent product estimate, requiring pointwise bounds and
averaged one-block errors. Neither exposure independence nor a product
law for dependent events is asserted by this lemma. -/
theorem averaged_rare_product {X : Type*} (D : Finset X) (hne : D.Nonempty)
    (p : X → ℕ → ℝ) (c b e : ℝ) (hb : 0<b)
    (hc : 0≤c ∧ c≤b) (hp : ∀ x ∈ D, ∀ i, 0≤p x i ∧ p x i≤b)
    (r : ℕ) (he : ∀ i, avg D (fun x => |p x i-c|) ≤ e) :
    |avg D (fun x => ∏ i ∈ range (r+1), p x i) - c^(r+1)| ≤
      b^r * ((r+1:ℕ):ℝ) * e := by
  rw [← avg_const D hne (c^(r+1)), ← avg_sub]
  apply (abs_avg_le D _).trans
  calc
    _ ≤ avg D (fun x => (∑ i ∈ range (r+1), |p x i-c|)*b^r) := by
      apply avg_mono
      intro x hx
      simpa only [Finset.prod_const,Finset.card_range,mul_comm] using
        rare_product (p x) (fun _ => c) b hb (hp x hx) (fun _ => hc) r
    _ = (∑ i ∈ range (r+1), avg D (fun x => |p x i-c|))*b^r := by
      rw [avg_mul_const,avg_sum]
    _ ≤ _ := by
      calc
        _ ≤ (∑ _i ∈ range (r+1), e)*b^r :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun i _ => he i)) (by positivity)
        _ = _ := by simp [nsmul_eq_mul] <;> ring

/-- Cardinal decomposition of independent block successes; all draws are
functions on the full cartesian-index space, not injections. -/
theorem freq_independent {B U : Type*} [Fintype B] [Fintype U]
    (P : B → U → Prop) :
    freq (fun f : B → U => ∀ b, P b (f b)) =
      ∏ b : B, freq (P b) := by
  classical
  let e : {f : B → U // ∀ b, P b (f b)} ≃ (∀ b, {u : U // P b u}) :=
    { toFun := fun f b => ⟨f.val b,f.property b⟩
      invFun := fun f => ⟨fun b => (f b).val, fun b => (f b).property⟩
      left_inv := fun f => Subtype.ext rfl
      right_inv := fun f => by funext b; exact Subtype.ext rfl }
  unfold freq
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_pi,Nat.cast_prod,Finset.prod_div_distrib]

/-- Probability as an explicit sum of indicators over a finite type. -/
theorem freq_eq_avg {U : Type*} [Fintype U] (P : U → Prop) [DecidablePred P] :
    freq P = avg (univ : Finset U) (fun u => if P u then 1 else 0) := by
  classical
  unfold freq avg
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [Finset.card_univ, Finset.sum_boole]

theorem freq_union_bound {U V : Type*} [Fintype U] [Fintype V]
    (P : U → Prop) (Q : V → U → Prop)
    (h : ∀ u, P u → ∃ v, Q v u) :
    freq P ≤ ∑ v : V, freq (Q v) := by
  classical
  simp_rw [freq_eq_avg]
  rw [← avg_sum]
  apply avg_mono
  intro u hu
  by_cases hp : P u
  · obtain ⟨v,hv⟩ := h u hp
    simp only [if_pos hp]
    calc
      (1:ℝ) = if Q v u then 1 else 0 := by simp [hv]
      _ ≤ ∑ w : V, if Q w u then 1 else 0 :=
        Finset.single_le_sum (f := fun w => if Q w u then (1:ℝ) else 0)
          (fun w _ => by by_cases hw : Q w u <;> simp [hw]) (Finset.mem_univ v)
  · simp only [if_neg hp]
    exact Finset.sum_nonneg (fun w _ => by split <;> norm_num)

theorem freq_partition {U : Type*} [Fintype U] (P Q : U → Prop) :
    freq P = freq (fun u => P u ∧ Q u) + freq (fun u => P u ∧ ¬Q u) := by
  classical
  simp_rw [freq_eq_avg]
  rw [← avg_add]
  congr 1
  funext u
  by_cases hp : P u <;> by_cases hq : Q u <;> simp [hp,hq]

/-- Conditional sample-space identity with the exact denominator. -/
theorem freq_condition {U : Type*} [Fintype U] (P Q : U → Prop)
    (hU : 0 < Nat.card U) (hQ : 0 < Nat.card {u : U // Q u}) :
    freq (fun x : {u : U // Q u} => P x.val) =
      freq (fun u => P u ∧ Q u)/freq Q := by
  let e : {x : {u : U // Q u} // P x.val} ≃ {u : U // P u ∧ Q u} :=
    { toFun := fun x => ⟨x.val.val,x.property,x.val.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩
      left_inv := by intro x; cases x; rfl
      right_inv := by intro x; cases x; rfl }
  unfold freq
  rw [Nat.card_congr e]
  have hu : (Nat.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hq : (Nat.card {u : U // Q u} : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  field_simp [hu,hq]

/-- At most |K|² ordered candidate pairs. Retain the rare success event
while taking the union over duplicate pairs. -/
theorem block_duplicate_union {B A S C : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [Nonempty A] (into : A ↪ C) (T : B → Fin 4 → LatinStep S C)
    (start target : B → S) :
    freq (fun f : (B × Fin 4) → A =>
      (∀ b, DuplicatePivots.run4 (T b) (start b) (fun i => into (f (b,i))) = target b) ∧
      ¬Function.Injective f) ≤
      (Fintype.card (B × Fin 4) : ℝ)^2 / (Fintype.card A : ℝ)^(Fintype.card B+1) := by
  classical
  let U := (B × Fin 4) → A
  let P (f : U) := ∀ b, DuplicatePivots.run4 (T b) (start b) (fun i => into (f (b,i))) = target b
  let Q (v : (B × Fin 4) × (B × Fin 4)) (f : U) :=
    P f ∧ v.1 ≠ v.2 ∧ f v.1 = f v.2
  have hcover : ∀ f : U, (P f ∧ ¬Function.Injective f) → ∃ v, Q v f := by
    intro f hf
    have hn := hf.2
    unfold Function.Injective at hn
    push_neg at hn
    obtain ⟨i,j,hij,hne⟩ := hn
    exact ⟨(i,j),hf.1,hne,hij⟩
  have hpair (v : (B × Fin 4) × (B × Fin 4)) :
      freq (Q v) ≤ 1/(Fintype.card A : ℝ)^(Fintype.card B+1) := by
    by_cases hn : v.1 = v.2
    · rw [freq_eq_avg]
      simp [Q,hn,avg] <;> positivity
    · let good := (univ : Finset U).filter (Q v)
      have hb := DuplicatePivots.block_duplicate_frequency into T start target v.1 v.2 hn good
        (fun f hf => (Finset.mem_filter.mp hf).2.1)
        (fun f hf => (Finset.mem_filter.mp hf).2.2.2)
      unfold freq
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
      exact hb
  calc
    _ ≤ ∑ v, freq (Q v) := freq_union_bound _ Q hcover
    _ ≤ ∑ _v : (B × Fin 4) × (B × Fin 4), 1/(Fintype.card A : ℝ)^(Fintype.card B+1) :=
      Finset.sum_le_sum (fun v _ => hpair v)
    _ = _ := by simp [Fintype.card_prod,Nat.cast_mul,nsmul_eq_mul,pow_two] <;> ring

/-- Exact averaged conditioning identity. d is the deterministic
distinctness denominator (its value follows separately from the uniform
reservoir size). e is a bound on the average *joint* duplicate mass. -/
theorem averaged_conditioning {X : Type*} (D : Finset X) (hne : D.Nonempty)
    (p bad q : X → ℝ) (d c e δ : ℝ) (hd : 0<d) (hd1 : d≤1)
    (hc : 0≤c) (hbad : ∀ x, 0≤bad x)
    (hrel : ∀ x, q x = (p x-bad x)/d)
    (hp : |avg D p-c|≤e) (hB : avg D bad≤δ) :
    |avg D q-c| ≤ (e+δ+c*(1-d))/d := by
  have hq : avg D q = (avg D p-avg D bad)/d := by
    have hfun : q = fun x => (p x-bad x)/d := funext hrel
    rw [hfun]
    simp_rw [div_eq_mul_inv]
    rw [avg_mul_const,avg_sub]
  rw [hq]
  have heq : (avg D p-avg D bad)/d-c =
      ((avg D p-c)-avg D bad+c*(1-d))/d := by field_simp [hd.ne'] <;> ring
  rw [heq,abs_div,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  have hbn := avg_nonneg D bad (fun x _ => hbad x)
  calc
    _ ≤ |(avg D p-c)-avg D bad| + |c*(1-d)| := abs_add_le _ _
    _ ≤ |avg D p-c| + |avg D bad| + |c*(1-d)| :=
      add_le_add (by simpa using abs_sub_le (avg D p-c) 0 (avg D bad)) le_rfl
    _ ≤ _ := by rw [abs_of_nonneg hbn,abs_of_nonneg (mul_nonneg hc (sub_nonneg.mpr hd1))]
                linarith

/-- All time gaps, including short gaps: a fixed set of pivots is forced
by the remaining draws. Conditioning costs the exact distinctness
probability; no long-gap assumption is used. -/
theorem forced_conditioned_upper {K A : Type*} [Fintype K] [DecidableEq K]
    [Fintype A] [Nonempty A] (P : Finset K) (Q : (K → A) → Prop)
    (force : ∀ f, Q f → ∀ g, Q g → (∀ i ∉ P, f i = g i) → f = g)
    (hd : 0 < Nat.card (DistinctDraws K A)) :
    freq (fun f : DistinctDraws K A => Q f.val) ≤
      (1/(Fintype.card A : ℝ)^P.card) /
        freq (fun f : K → A => Function.Injective f) := by
  classical
  let good := (univ : Finset (K → A)).filter (fun f => Q f ∧ Function.Injective f)
  have hcount := iid_forced_bound P good (fun f hf g hg ha =>
    force f (Finset.mem_filter.mp hf).2.1 g (Finset.mem_filter.mp hg).2.1 ha)
  have hdim : P.card ≤ Fintype.card K := Finset.card_le_univ _
  have hM : 0 < (Fintype.card A : ℝ) := by exact_mod_cast (Fintype.card_pos (α := A))
  have hn : good.card * Fintype.card A ^ P.card ≤ Fintype.card A ^ Fintype.card K := by
    calc
      _ ≤ _ := Nat.mul_le_mul_right _ hcount
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel hdim]
  have hp : freq (fun f : K → A => Q f ∧ Function.Injective f) ≤
      1/(Fintype.card A : ℝ)^P.card := by
    unfold freq
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,
        Fintype.card_fun,Nat.cast_pow]
    apply (div_le_div_iff₀ (pow_pos hM _) (pow_pos hM _)).2
    rw [one_mul]
    exact_mod_cast hn
  have hfull : 0 < Nat.card (K → A) := Nat.card_pos
  have hden : 0 ≤ freq (fun f : K → A => Function.Injective f) := by unfold freq; positivity
  change freq (fun f : {f : K → A // Function.Injective f} => Q f.val) ≤ _
  rw [freq_condition Q Function.Injective hfull hd]
  exact div_le_div_of_nonneg_right hp hden

/-- Long-gap product before distinctness conditioning, over actual
exposed assignments. p is required to be the four-slot bridge probability;
the separate path factorization identifies the joint event with this
product. The one-block averaged error is derived from the reservoir law. -/
theorem exposed_bridge_product {I C S : Type*} [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
    (H : Finset I) (σ₀ : I ≃ C)
    (T : ℕ → Fin 4 → LatinStep S C) (target : ℕ → S)
    (start : ℕ → (I → Option C) → S)
    (p : (I → Option C) → ℕ → ℝ) (r : ℕ) (h6 : 6 ≤ H.card)
    (hp : ∀ a ∈ ExposureLaw.assignments H, ∀ i, 0 ≤ p a i ∧ p a i ≤ 1/(H.card:ℝ))
    (hbridge : ∀ a ∈ ExposureLaw.assignments H, ∀ i,
      p a i = (∑ x ∈ (ExposureLaw.remaining a).map (((T i 0).row (start i a)).toEmbedding),
        count (T i 1) (T i 2) (T i 3) x (target i) (ExposureLaw.remaining a)/(H.card:ℝ)^3)/(H.card:ℝ)) :
    |avg (ExposureLaw.assignments H) (fun a => ∏ i ∈ range (r+1), p a i) -
       (1/(Fintype.card C:ℝ))^(r+1)| ≤
      (1/(H.card:ℝ))^r * ((r+1:ℕ):ℝ) *
      ((Fintype.card S:ℝ) *
        ((3*(Fintype.card C:ℝ)*Real.sqrt (Fintype.card C)+9*Fintype.card C)/(H.card:ℝ)^3)/H.card) := by
  classical
  have hne : (ExposureLaw.assignments (C := C) H).Nonempty := by
    refine ⟨ExposureLaw.expose H σ₀,?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hm : H.card ≤ Fintype.card C := by
    rw [← Finset.card_image_of_injective H σ₀.injective]
    exact Finset.card_le_univ _
  have hmp : (0:ℝ)<H.card := by exact_mod_cast (show 0<H.card by omega)
  have hnp : (0:ℝ)<Fintype.card C := by exact_mod_cast (show 0<Fintype.card C by omega)
  have hcb : 1/(Fintype.card C:ℝ) ≤ 1/(H.card:ℝ) :=
    one_div_le_one_div_of_le hmp (by exact_mod_cast hm)
  apply averaged_rare_product _ hne p _ _ _ (by positivity) ⟨by positivity,hcb⟩ hp r
  intro i
  have he := ExposureLaw.four_slot_over_exposures H σ₀ (T i 0) (T i 1) (T i 2) (T i 3)
    (target i) (start i) h6
  apply le_trans _ he
  apply avg_mono
  intro a ha
  rw [hbridge a ha i]

/-- Conditioning on distinctness has the same denominator for any two
reservoirs of the same cardinality. The exact color identities cancel. -/
theorem distinctness_equiv {K A A' : Type*} (e : A ≃ A') :
    freq (fun f : K → A => Function.Injective f) =
      freq (fun f : K → A' => Function.Injective f) := by
  let E : (K → A) ≃ (K → A') :=
    { toFun := fun f => e ∘ f
      invFun := fun f => e.symm ∘ f
      left_inv := by intro f; funext k; simp
      right_inv := by intro f; funext k; simp }
  have hP : (fun f : K → A => Function.Injective f) =
      (fun f : K → A => Function.Injective (E f)) := by
    funext f
    apply propext
    constructor
    · intro hf
      exact e.injective.comp hf
    · intro hf i j hij
      exact hf (congrArg e hij)
  rw [hP]
  exact freq_equiv E Function.Injective

theorem distinctness_by_size {K A A' : Type*} [Fintype A] [Fintype A']
    (hcard : Fintype.card A = Fintype.card A') :
    freq (fun f : K → A => Function.Injective f) =
      freq (fun f : K → A' => Function.Injective f) :=
    distinctness_equiv (Fintype.equivOfCardEq hcard)

/-- Uniform denominator is at least 1 - |K|²/M. Using ordered pairs
loses an irrelevant factor of two and avoids an ordering of K. -/
theorem distinctness_lower {K A : Type*} [Fintype K] [DecidableEq K]
    [Fintype A] [Nonempty A] :
    1-(Fintype.card K:ℝ)^2/Fintype.card A ≤
      freq (fun f : K → A => Function.Injective f) := by
  classical
  let Q (v : K × K) (f : K → A) := v.1 ≠ v.2 ∧ f v.1 = f v.2
  have hcover : ∀ f : K → A, ¬Function.Injective f → ∃ v, Q v f := by
    intro f hn
    unfold Function.Injective at hn
    push_neg at hn
    obtain ⟨i,j,hij,hne⟩ := hn
    exact ⟨(i,j),hne,hij⟩
  have hm : (0:ℝ)<Fintype.card A := by exact_mod_cast (Fintype.card_pos (α := A))
  have hpair (v : K × K) : freq (Q v) ≤ 1/(Fintype.card A:ℝ) := by
    by_cases hv : v.1 = v.2
    · rw [freq_eq_avg]
      simp [Q,hv,avg] <;> positivity
    · let good := (univ : Finset (K → A)).filter (Q v)
      have hcount := DuplicatePivots.duplicate_forced_bound (∅ : Finset K) v.1 v.2
        (by simp) (by simp) hv good
        (fun f hf => (Finset.mem_filter.mp hf).2.2)
        (fun f hf g hg h => funext (fun i => h i (by simp)))
      simp only [Finset.card_empty,zero_add] at hcount
      have hK : 0 < Fintype.card K := by
        letI : Nonempty K := ⟨v.1⟩
        exact Fintype.card_pos
      have hN : good.card * Fintype.card A ≤ Fintype.card A ^ Fintype.card K := by
        calc
          _ ≤ _ := Nat.mul_le_mul_right (Fintype.card A) hcount
          _ = _ := by rw [← pow_succ,Nat.sub_add_cancel (show 1≤Fintype.card K by omega)]
      unfold freq
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,Fintype.card_fun,Nat.cast_pow]
      apply (div_le_div_iff₀ (pow_pos hm _) hm).2
      rw [one_mul]
      exact_mod_cast hN
  have hbad : freq (fun f : K → A => ¬Function.Injective f) ≤
      (Fintype.card K:ℝ)^2/Fintype.card A := by
    calc
      _ ≤ ∑ v, freq (Q v) := freq_union_bound _ Q hcover
      _ ≤ ∑ _v : K × K, 1/(Fintype.card A:ℝ) := Finset.sum_le_sum (fun v _ => hpair v)
      _ = _ := by simp [Fintype.card_prod,Nat.cast_mul,nsmul_eq_mul,pow_two] <;> ring
  have h := freq_partition (fun _ : K → A => True) Function.Injective
  have htotal : freq (fun _ : K → A => True) = 1 := by
    rw [freq_eq_avg]
    exact avg_const univ (Finset.univ_nonempty) 1
  simp only [true_and,htotal] at h
  linarith

#print axioms distinctness_by_size
#print axioms distinctness_lower
#print axioms exposed_bridge_product
#print axioms rare_product
#print axioms averaged_rare_product
#print axioms freq_independent
#print axioms freq_condition
#print axioms block_duplicate_union
#print axioms averaged_conditioning
#print axioms forced_conditioned_upper
end FiniteGroupBirthday.Latin.JointHitReduction
