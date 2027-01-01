import FiniteGroupBirthday.Latin.Bridge

open scoped BigOperators
namespace FiniteGroupBirthday.Latin

variable {S C T : Type*}

section Completion
variable [DecidableEq C]

def completions (U D : Finset C) (m : ℕ) : Finset (Finset C) :=
  (U.powersetCard m).filter fun A => D ⊆ A

theorem card_completions (U D : Finset C) (m : ℕ)
    (hDU : D ⊆ U) (hm : D.card ≤ m) :
    (completions U D m).card = Nat.choose (U.card - D.card) (m - D.card) := by
  rw [← Finset.card_sdiff_of_subset hDU, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun A => A \ D) (fun A => A ∪ D) ?_ ?_ ?_ ?_
  · intro A hA
    change A ∈ completions U D m at hA
    change A \ D ∈ (U \ D).powersetCard (m - D.card)
    have h := Finset.mem_filter.mp hA
    obtain ⟨hU,hc⟩ := Finset.mem_powersetCard.mp h.1
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hxA,hxD⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hU hxA,hxD⟩
    · rw [Finset.card_sdiff_of_subset h.2, hc]
  · intro A hA
    change A ∈ (U \ D).powersetCard (m - D.card) at hA
    change A ∪ D ∈ completions U D m
    obtain ⟨hU,hc⟩ := Finset.mem_powersetCard.mp hA
    have hdis : Disjoint A D := by
      apply Finset.disjoint_left.mpr
      intro x hx hD
      exact (Finset.mem_sdiff.mp (hU hx)).2 hD
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_sdiff.mp (hU hx)).1
      · exact hDU hx
    · rw [Finset.card_union_of_disjoint hdis, hc]
      omega
    · intro x hx
      exact Finset.mem_union.mpr (Or.inr hx)
  · intro A hA
    change A ∈ completions U D m at hA
    have hD := (Finset.mem_filter.mp hA).2
    change A \ D ∪ D = A
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hx,_⟩ | hx)
      · exact hx
      · exact hD hx
    · intro hx
      by_cases hd : x ∈ D
      · exact Or.inr hd
      · exact Or.inl ⟨hx,hd⟩
  · intro A hA
    change A ∈ (U \ D).powersetCard (m - D.card) at hA
    have hU := (Finset.mem_powersetCard.mp hA).1
    change (A ∪ D) \ D = A
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hx,hn⟩
      exact hx.resolve_right hn
    · intro hx
      exact ⟨Or.inl hx, (Finset.mem_sdiff.mp (hU hx)).2⟩

theorem sum_restricted_completions (U : Finset C) (m : ℕ)
    (B : Finset T) (support : T → Finset C) :
    (∑ A ∈ U.powersetCard m, (B.filter fun p => support p ⊆ A).card) =
      ∑ p ∈ B, (completions U (support p) m).card := by
  simp_rw [completions, Finset.card_filter]
  exact Finset.sum_comm

theorem sum_restricted_choose (U : Finset C) (m : ℕ)
    (B : Finset T) (support : T → Finset C)
    (hU : ∀ p ∈ B, support p ⊆ U)
    (hm : ∀ p ∈ B, (support p).card ≤ m) :
    (∑ A ∈ U.powersetCard m, (B.filter fun p => support p ⊆ A).card) =
      ∑ p ∈ B, Nat.choose (U.card - (support p).card) (m - (support p).card) := by
  rw [sum_restricted_completions]
  apply Finset.sum_congr rfl
  intro p hp
  exact card_completions U (support p) m (hU p hp) (hm p hp)
theorem sum_sq_restricted_choose (U : Finset C) (m : ℕ)
    (B : Finset T) (support : T → Finset C)
    (hU : ∀ p ∈ B.product B, support p.1 ∪ support p.2 ⊆ U)
    (hm : ∀ p ∈ B.product B, (support p.1 ∪ support p.2).card ≤ m) :
    (∑ A ∈ U.powersetCard m, (B.filter fun p => support p ⊆ A).card ^ 2) =
      ∑ p ∈ B.product B, Nat.choose (U.card - (support p.1 ∪ support p.2).card)
        (m - (support p.1 ∪ support p.2).card) := by
  classical
  calc
    _ = ∑ A ∈ U.powersetCard m,
      ((B.product B).filter fun p => support p.1 ∪ support p.2 ⊆ A).card := by
      apply Finset.sum_congr rfl
      intro A _
      have hEq : (B.filter fun p => support p ⊆ A).product (B.filter fun p => support p ⊆ A) =
          (B.product B).filter (fun p => support p.1 ∪ support p.2 ⊆ A) := by
        ext p
        simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
          Finset.union_subset_iff]
        tauto
      rw [← hEq, Finset.product_eq_sprod, Finset.card_product, pow_two]
    _ = _ := sum_restricted_choose U m (B.product B)
      (fun p => support p.1 ∪ support p.2) hU hm

end Completion

section Exchange
variable [Fintype C] [DecidableEq C] [DecidableEq S]
variable (L₁ L₂ L₃ : LatinStep S C) (s t : S)

def colors3 (p : C × C × C) : Finset C := {p.1,p.2.1,p.2.2}
def allBridges : Finset (C × C × C) :=
  Finset.univ.filter fun p => run3 L₁ L₂ L₃ s p = t
def restricted (A : Finset C) : Finset (C × C × C) :=
  (allBridges L₁ L₂ L₃ s t).filter fun p => colors3 p ⊆ A
def throughColor (x : C) : Finset (C × C × C) :=
  (allBridges L₁ L₂ L₃ s t).filter fun p => x ∈ colors3 p

def fixedFirst (x b : C) : C × C × C :=
  (x,b,(lastEquiv L₁ L₂ L₃ s x b).symm t)
def fixedMiddle (x a : C) : C × C × C :=
  (a,x,(lastEquiv L₁ L₂ L₃ s a x).symm t)
def fixedLast (x a : C) : C × C × C :=
  (a,(middleEquiv L₁ L₂ L₃ s a x).symm t,x)

theorem card_throughColor (x : C) :
    (throughColor L₁ L₂ L₃ s t x).card ≤ 3 * Fintype.card C := by
  let F := Finset.univ.image (fixedFirst L₁ L₂ L₃ s t x)
  let M := Finset.univ.image (fixedMiddle L₁ L₂ L₃ s t x)
  let L := Finset.univ.image (fixedLast L₁ L₂ L₃ s t x)
  have hsub : throughColor L₁ L₂ L₃ s t x ⊆ (F ∪ M) ∪ L := by
    intro p hp
    rcases p with ⟨a,b,c⟩
    have hp' := Finset.mem_filter.mp hp
    have h : run3 L₁ L₂ L₃ s (a,b,c) = t := (Finset.mem_filter.mp hp'.1).2
    have hx : x = a ∨ x = b ∨ x = c := by simpa [colors3] using hp'.2
    rcases hx with hx | hx | hx
    · subst a
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ?_)))
      refine Finset.mem_image.mpr ⟨b,Finset.mem_univ _,?_⟩
      change (x,b,(lastEquiv L₁ L₂ L₃ s x b).symm t) = (x,b,c)
      change lastEquiv L₁ L₂ L₃ s x b c = t at h
      rw [← h, Equiv.symm_apply_apply]
    · subst b
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
      refine Finset.mem_image.mpr ⟨a,Finset.mem_univ _,?_⟩
      change (a,x,(lastEquiv L₁ L₂ L₃ s a x).symm t) = (a,x,c)
      change lastEquiv L₁ L₂ L₃ s a x c = t at h
      rw [← h, Equiv.symm_apply_apply]
    · subst c
      refine Finset.mem_union.mpr (Or.inr ?_)
      refine Finset.mem_image.mpr ⟨a,Finset.mem_univ _,?_⟩
      change (a,(middleEquiv L₁ L₂ L₃ s a x).symm t,x) = (a,b,x)
      have he : middleEquiv L₁ L₂ L₃ s a x b = t := (middleEquiv_apply L₁ L₂ L₃ s a b x).trans h
      rw [← he, Equiv.symm_apply_apply]
  have hf : F.card ≤ Fintype.card C := by
    simpa [F] using (Finset.card_image_le (s := (Finset.univ : Finset C)) (f := fixedFirst L₁ L₂ L₃ s t x))
  have hm : M.card ≤ Fintype.card C := by
    simpa [M] using (Finset.card_image_le (s := (Finset.univ : Finset C)) (f := fixedMiddle L₁ L₂ L₃ s t x))
  have hl : L.card ≤ Fintype.card C := by
    simpa [L] using (Finset.card_image_le (s := (Finset.univ : Finset C)) (f := fixedLast L₁ L₂ L₃ s t x))
  have hu := Finset.card_union_le F M
  have hv := Finset.card_union_le (F ∪ M) L
  have hs := Finset.card_le_card hsub
  omega

theorem restricted_subset_union (A B : Finset C) (x : C)
    (hAB : A ⊆ insert x B) :
    restricted L₁ L₂ L₃ s t A ⊆ restricted L₁ L₂ L₃ s t B ∪ throughColor L₁ L₂ L₃ s t x := by
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  by_cases hx : x ∈ colors3 p
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp'.1,hx⟩))
  · apply Finset.mem_union.mpr
    left
    refine Finset.mem_filter.mpr ⟨hp'.1,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp (hAB (hp'.2 hy)) with he | hB
    · subst y
      exact (hx hy).elim
    · exact hB

theorem restricted_card_le (A B : Finset C) (x : C)
    (hAB : A ⊆ insert x B) :
    (restricted L₁ L₂ L₃ s t A).card ≤
      (restricted L₁ L₂ L₃ s t B).card + 3 * Fintype.card C := by
  have h₁ := Finset.card_le_card (restricted_subset_union L₁ L₂ L₃ s t A B x hAB)
  have h₂ := Finset.card_union_le (restricted L₁ L₂ L₃ s t B) (throughColor L₁ L₂ L₃ s t x)
  have h₃ := card_throughColor L₁ L₂ L₃ s t x
  omega

theorem exchange_card (A B : Finset C) (x y : C)
    (hAB : A ⊆ insert x B) (hBA : B ⊆ insert y A) :
    (restricted L₁ L₂ L₃ s t A).card ≤ (restricted L₁ L₂ L₃ s t B).card + 3 * Fintype.card C ∧
    (restricted L₁ L₂ L₃ s t B).card ≤ (restricted L₁ L₂ L₃ s t A).card + 3 * Fintype.card C :=
  ⟨restricted_card_le L₁ L₂ L₃ s t A B x hAB,
    restricted_card_le L₁ L₂ L₃ s t B A y hBA⟩
theorem card_allBridges : (allBridges L₁ L₂ L₃ s t).card = Fintype.card C ^ 2 := by
  unfold allBridges
  rw [← Fintype.card_subtype (fun p : C × C × C => run3 L₁ L₂ L₃ s p = t)]
  exact card_bridge L₁ L₂ L₃ s t

theorem card_colors3_le (p : C × C × C) : (colors3 p).card ≤ 3 := by
  unfold colors3
  exact Finset.card_le_three

theorem sum_restricted_card_choose (m : ℕ) (hm : 3 ≤ m) :
    (∑ A ∈ (Finset.univ : Finset C).powersetCard m,
      (restricted L₁ L₂ L₃ s t A).card) =
    ∑ p ∈ allBridges L₁ L₂ L₃ s t,
      Nat.choose (Fintype.card C - (colors3 p).card) (m - (colors3 p).card) := by
  have h := sum_restricted_choose (Finset.univ : Finset C) m
    (allBridges L₁ L₂ L₃ s t) colors3
    (fun _ _ => Finset.subset_univ _)
    (fun p _ => (card_colors3_le p).trans hm)
  simpa only [restricted, Finset.card_univ] using h

def overlapping (p : C × C × C) : Finset (C × C × C) :=
  (throughColor L₁ L₂ L₃ s t p.1 ∪ throughColor L₁ L₂ L₃ s t p.2.1) ∪
    throughColor L₁ L₂ L₃ s t p.2.2

theorem mem_overlapping (p q : C × C × C) :
    q ∈ overlapping L₁ L₂ L₃ s t p ↔
      q ∈ allBridges L₁ L₂ L₃ s t ∧ (colors3 p ∩ colors3 q).Nonempty := by
  unfold overlapping
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · have hq := Finset.mem_filter.mp h
        exact ⟨hq.1, ⟨p.1, Finset.mem_inter.mpr ⟨by simp [colors3],hq.2⟩⟩⟩
      · have hq := Finset.mem_filter.mp h
        exact ⟨hq.1, ⟨p.2.1, Finset.mem_inter.mpr ⟨by simp [colors3],hq.2⟩⟩⟩
    · have hq := Finset.mem_filter.mp h
      exact ⟨hq.1, ⟨p.2.2, Finset.mem_inter.mpr ⟨by simp [colors3],hq.2⟩⟩⟩
  · rintro ⟨hQ,⟨x,hx⟩⟩
    have hx' := Finset.mem_inter.mp hx
    have hp : x = p.1 ∨ x = p.2.1 ∨ x = p.2.2 := by simpa [colors3] using hx'.1
    rcases hp with h | h | h
    · subst x
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hQ,hx'.2⟩))))
    · subst x
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hQ,hx'.2⟩))))
    · subst x
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hQ,hx'.2⟩))

theorem card_overlapping (p : C × C × C) :
    (overlapping L₁ L₂ L₃ s t p).card ≤ 9 * Fintype.card C := by
  unfold overlapping
  have h₁ := card_throughColor L₁ L₂ L₃ s t p.1
  have h₂ := card_throughColor L₁ L₂ L₃ s t p.2.1
  have h₃ := card_throughColor L₁ L₂ L₃ s t p.2.2
  have h₄ := Finset.card_union_le (throughColor L₁ L₂ L₃ s t p.1)
    (throughColor L₁ L₂ L₃ s t p.2.1)
  have h₅ := Finset.card_union_le (throughColor L₁ L₂ L₃ s t p.1 ∪ throughColor L₁ L₂ L₃ s t p.2.1)
    (throughColor L₁ L₂ L₃ s t p.2.2)
  omega

theorem sum_card_overlapping :
    (∑ p ∈ allBridges L₁ L₂ L₃ s t, (overlapping L₁ L₂ L₃ s t p).card) ≤
      9 * Fintype.card C ^ 3 := by
  calc
    _ ≤ ∑ _p ∈ allBridges L₁ L₂ L₃ s t, 9 * Fintype.card C := by
      exact Finset.sum_le_sum (fun p _ => card_overlapping L₁ L₂ L₃ s t p)
    _ = 9 * Fintype.card C ^ 3 := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, card_allBridges]
      ring

end Exchange

#print axioms card_completions
#print axioms sum_restricted_choose
#print axioms sum_sq_restricted_choose
#print axioms card_throughColor
#print axioms exchange_card
#print axioms card_allBridges
#print axioms sum_restricted_card_choose
#print axioms sum_card_overlapping
end FiniteGroupBirthday.Latin
