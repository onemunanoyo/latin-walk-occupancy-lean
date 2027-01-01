import Mathlib

/-! Uniform completions of an exact exposure.  A full ordering σ is a
witness that the exposed assignment is consistent.  Conditioning specifies
each visible value, not just the set of visible or hidden colors. -/

namespace FiniteGroupBirthday.Latin.ConditionalReservoir

variable {I C K : Type*}

/-- The uniform finite sample space after exposing all slots outside H. -/
def Completion (H : Set I) (σ : I ≃ C) :=
  {τ : I ≃ C // ∀ i, i ∉ H → τ i = σ i}

/-- The colors left by this exposure. -/
def available (H : Set I) (σ : I ≃ C) : Set C := {c | σ.symm c ∈ H}

theorem completion_mem_iff (H : Set I) (σ : I ≃ C) (τ : Completion H σ) (i : I) :
    i ∈ H ↔ τ.val i ∈ available H σ := by
  change i ∈ H ↔ σ.symm (τ.val i) ∈ H
  constructor
  · intro hi
    by_contra ho
    have h := τ.property (σ.symm (τ.val i)) ho
    rw [σ.apply_symm_apply] at h
    have he := τ.val.injective h
    exact ho (he.symm ▸ hi)
  · intro hc
    by_contra hi
    rw [τ.property i hi, σ.symm_apply_apply] at hc
    exact hi hc

def restrictHidden (H : Set I) (σ : I ≃ C) (τ : Completion H σ) :
    H ≃ available H σ :=
  τ.val.subtypeEquiv (completion_mem_iff H σ τ)

def visibleEquiv (H : Set I) (σ : I ≃ C) :
    {i : I // i ∉ H} ≃ {c : C // c ∉ available H σ} :=
  σ.subtypeEquiv (fun i => by simp [available])

noncomputable def extendHidden (H : Set I) (σ : I ≃ C) (e : H ≃ available H σ) :
    I ≃ C := by
  classical
  exact (Equiv.sumCompl (fun i => i ∈ H)).symm.trans
    ((Equiv.sumCongr e (visibleEquiv H σ)).trans
      (Equiv.sumCompl (fun c => c ∈ available H σ)))

theorem extendHidden_mem (H : Set I) (σ : I ≃ C) (e : H ≃ available H σ)
    (i : I) (hi : i ∈ H) : extendHidden H σ e i = (e ⟨i,hi⟩).val := by
  classical
  simp only [extendHidden, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]

theorem extendHidden_notMem (H : Set I) (σ : I ≃ C) (e : H ≃ available H σ)
    (i : I) (hi : i ∉ H) : extendHidden H σ e i = σ i := by
  classical
  simp only [extendHidden, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr] <;> rfl

/-- Bijection: full completions agreeing with the actual exposed values
are exactly arbitrary bijections from hidden slots to the available colors. -/
noncomputable def completionEquiv (H : Set I) (σ : I ≃ C) :
    Completion H σ ≃ (H ≃ available H σ) where
  toFun := restrictHidden H σ
  invFun e := ⟨extendHidden H σ e, extendHidden_notMem H σ e⟩
  left_inv τ := by
    classical
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ H
    · exact extendHidden_mem H σ (restrictHidden H σ τ) i hi
    · exact (extendHidden_notMem H σ (restrictHidden H σ τ) i hi).trans
        (τ.property i hi).symm
  right_inv e := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact extendHidden_mem H σ e i.val i.property

/-- A compatible exposure has exactly (number of hidden slots)! completions. -/
theorem completion_card [Fintype I] [Fintype C] (H : Set I) (σ : I ≃ C) :
    Nat.card (Completion H σ) = (Nat.card H).factorial := by
  classical
  let h : H ≃ available H σ := σ.subtypeEquiv (fun i => by simp [available])
  let e : Completion H σ ≃ Equiv.Perm H :=
    (completionEquiv H σ).trans (Equiv.equivCongr (Equiv.refl H) h.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_perm]

/-- Ordered colors read at the nominated distinct hidden positions. -/
def project {S A : Type*} (slots : K ↪ S) (e : S ≃ A) : K ↪ A :=
  slots.trans e.toEmbedding

/-- Relabel the colors by a single permutation, without changing positions. -/
def postCompose {S A : Type*} (g : Equiv.Perm A) : (S ≃ A) ≃ (S ≃ A) where
  toFun e := e.trans g
  invFun e := e.trans g.symm
  left_inv e := by ext x; simp
  right_inv e := by ext x; simp

/-- Any two injections of the same labelled positions are conjugate by a
permutation of a finite color set. -/
theorem moveColors {A : Type*} [Finite A] (u v : K ↪ A) :
    ∃ g : Equiv.Perm A, ∀ i, g (u i) = v i := by
  classical
  -- Identify both ranges with their common label type; no enumeration of K is needed.
  let eu := Equiv.ofInjective u u.injective
  let ev := Equiv.ofInjective v v.injective
  let f := eu.symm.trans ev
  refine ⟨f.extendSubtype, ?_⟩
  intro i
  rw [f.extendSubtype_apply_of_mem (u i) (Set.mem_range_self i)]
  change (ev (eu.symm (eu i))).val = v i
  rw [Equiv.symm_apply_apply] <;> rfl

/-- Every ordered injective choice of observed hidden colors has the same
number of completions, even when not all hidden slots are observed. -/
noncomputable def projectionFiberEquiv {S A : Type*} [Finite A] (slots : K ↪ S)
    (u v : K ↪ A) :
    {e : S ≃ A // project slots e = u} ≃
    {e : S ≃ A // project slots e = v} := by
  classical
  let g := Classical.choose (moveColors u v)
  have hg : ∀ k, g (u k) = v k := Classical.choose_spec (moveColors u v)
  apply (postCompose (S := S) g).subtypeEquiv
  intro e
  constructor
  · intro h
    apply Function.Embedding.ext
    intro k
    change g (e (slots k)) = v k
    have hk : e (slots k) = u k := congrArg (fun f : K ↪ A => f k) h
    rw [hk, hg]
  · intro h
    apply Function.Embedding.ext
    intro k
    change e (slots k) = u k
    apply g.injective
    have hk : g (e (slots k)) = v k := congrArg (fun f : K ↪ A => f k) h
    exact hk.trans (hg k).symm

/-- Finite uniform probability of a predicate. Used below only for
nonempty spaces, even though Lean totalizes real division. -/
noncomputable def freq {X : Type*} (P : X → Prop) : ℝ :=
  (Nat.card {x : X // P x} : ℝ) / (Nat.card X : ℝ)

private def sigmaConst (B D : Type*) : (Σ _ : B, D) ≃ B × D where
  toFun p := (p.1,p.2)
  invFun p := ⟨p.1,p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

private def splitEvent {X Y : Type*} (f : X → Y) (P : Y → Prop) :
    {x : X // P (f x)} ≃ Σ y : {y : Y // P y}, {x : X // f x = y.val} where
  toFun x := ⟨⟨f x.val,x.property⟩,⟨x.val,rfl⟩⟩
  invFun p := ⟨p.2.val, by rw [p.2.property]; exact p.1.property⟩
  left_inv x := by cases x; rfl
  right_inv := by
    rintro ⟨⟨b,hb⟩,⟨a,ha⟩⟩
    change f a = b at ha
    subst b
    rfl

/-- Finite uniform pushforward, proved by an actual product decomposition
of both the sample space and the event. -/
theorem freq_equal_fibers {X Y : Type*} [Finite X] [Finite Y]
    (x₀ : X) (f : X → Y) (P : Y → Prop)
    (eqfib : ∀ y z, {x : X // f x = y} ≃ {x : X // f x = z}) :
    freq (fun x => P (f x)) = freq P := by
  classical
  let D := {x : X // f x = f x₀}
  let e : X ≃ Y × D := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight (fun y => eqfib y (f x₀))).trans (sigmaConst Y D))
  let eP : {x : X // P (f x)} ≃ {y : Y // P y} × D :=
    (splitEvent f P).trans
      ((Equiv.sigmaCongrRight (fun y : {y : Y // P y} => eqfib y.val (f x₀))).trans
        (sigmaConst _ D))
  have hX : Nat.card X = Nat.card Y * Nat.card D := by
    rw [Nat.card_congr e, Nat.card_prod]
  have hP : Nat.card {x : X // P (f x)} = Nat.card {y : Y // P y} * Nat.card D := by
    rw [Nat.card_congr eP, Nat.card_prod]
  letI : Nonempty X := ⟨x₀⟩
  letI : Nonempty Y := ⟨f x₀⟩
  have hxn : 0 < Nat.card X := Nat.card_pos
  have hyn : 0 < Nat.card Y := Nat.card_pos
  have hx : (Nat.card X : ℝ) ≠ 0 := by exact_mod_cast hxn.ne'
  have hy : (Nat.card Y : ℝ) ≠ 0 := by exact_mod_cast hyn.ne'
  unfold freq
  apply (div_eq_div_iff hx hy).2
  exact_mod_cast (show Nat.card {x : X // P (f x)} * Nat.card Y =
    Nat.card {y : Y // P y} * Nat.card X by rw [hX,hP]; ring)

theorem freq_equiv {X Y : Type*} (e : X ≃ Y) (P : Y → Prop) :
    freq (fun x => P (e x)) = freq P := by
  unfold freq
  let eP : {x : X // P (e x)} ≃ {y : Y // P y} := e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr eP, Nat.card_congr e]

/-- Conditional iid sample space: all K-indexed functions, conditioned on
their values being pairwise distinct. No replacement law is presumed. -/
def DistinctDraws (K A : Type*) := {f : K → A // Function.Injective f}

def drawsEquivEmbedding (K A : Type*) : DistinctDraws K A ≃ (K ↪ A) where
  toFun f := ⟨f.val,f.property⟩
  invFun e := ⟨e,e.injective⟩
  left_inv f := by cases f; rfl
  right_inv e := by cases e; rfl

/-- Exact conditional law as an equality for every predicate on named
ordered colors: expose actual visible values of an ordering, read any
distinct hidden slots; this has the iid-with-distinctness law on A. -/
theorem exposed_projection_eq_distinct_iid [Fintype I] [Fintype C] [Fintype K]
    (H : Set I) (σ : I ≃ C) (slots : K ↪ H)
    (P : (K ↪ available H σ) → Prop) :
    freq (fun τ : Completion H σ =>
      P (project slots (restrictHidden H σ τ))) =
    freq (fun f : DistinctDraws K (available H σ) => P (drawsEquivEmbedding _ _ f)) := by
  classical
  let e₀ : H ≃ available H σ := σ.subtypeEquiv (fun i => by simp [available])
  calc
    _ = freq (fun e : H ≃ available H σ => P (project slots e)) :=
      freq_equiv (completionEquiv H σ) (fun e => P (project slots e))
    _ = freq P := freq_equal_fibers e₀ (project slots) P (projectionFiberEquiv slots)
    _ = _ := (freq_equiv (drawsEquivEmbedding K (available H σ)) P).symm

theorem projected_color {H : Set I} (σ : I ≃ C) (slots : K ↪ H)
    (τ : Completion H σ) (k : K) :
    ((project slots (restrictHidden H σ τ)) k).val = τ.val (slots k).val := rfl

#print axioms completionEquiv
#print axioms completion_card
#print axioms exposed_projection_eq_distinct_iid

end FiniteGroupBirthday.Latin.ConditionalReservoir
