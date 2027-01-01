import Mathlib

namespace FiniteGroupBirthday.Latin

structure LatinStep (S C : Type*) where
  row : S → C ≃ S
  col : C → S ≃ S
  col_eq_row : ∀ c s, col c s = row s c

variable {S C : Type*}

def run3 (L₁ L₂ L₃ : LatinStep S C) (s : S) (p : C × C × C) : S :=
  L₃.row (L₂.row (L₁.row s p.1) p.2.1) p.2.2

def firstEquiv (L₁ L₂ L₃ : LatinStep S C) (s : S) (b c : C) : C ≃ S :=
  ((L₁.row s).trans (L₂.col b)).trans (L₃.col c)

def middleEquiv (L₁ L₂ L₃ : LatinStep S C) (s : S) (a c : C) : C ≃ S :=
  (L₂.row (L₁.row s a)).trans (L₃.col c)

def lastEquiv (L₁ L₂ L₃ : LatinStep S C) (s : S) (a b : C) : C ≃ S :=
  L₃.row (L₂.row (L₁.row s a) b)

variable (L₁ L₂ L₃ : LatinStep S C) (s t : S)

@[simp] theorem firstEquiv_apply (a b c : C) :
    firstEquiv L₁ L₂ L₃ s b c a = run3 L₁ L₂ L₃ s (a,b,c) := by
  simp [firstEquiv, run3, LatinStep.col_eq_row]

@[simp] theorem middleEquiv_apply (a b c : C) :
    middleEquiv L₁ L₂ L₃ s a c b = run3 L₁ L₂ L₃ s (a,b,c) := by
  simp [middleEquiv, run3, LatinStep.col_eq_row]

@[simp] theorem lastEquiv_apply (a b c : C) :
    lastEquiv L₁ L₂ L₃ s a b c = run3 L₁ L₂ L₃ s (a,b,c) := rfl

theorem unique_first (b c : C) : ∃! a, run3 L₁ L₂ L₃ s (a,b,c) = t := by
  let e := firstEquiv L₁ L₂ L₃ s b c
  refine ⟨e.symm t, ?_, ?_⟩
  · exact (firstEquiv_apply L₁ L₂ L₃ s (e.symm t) b c).symm.trans
      (e.apply_symm_apply t)
  · intro a h
    apply e.injective
    calc
      e a = t := (firstEquiv_apply L₁ L₂ L₃ s a b c).trans h
      _ = e (e.symm t) := (e.apply_symm_apply t).symm

theorem unique_middle (a c : C) : ∃! b, run3 L₁ L₂ L₃ s (a,b,c) = t := by
  let e := middleEquiv L₁ L₂ L₃ s a c
  refine ⟨e.symm t, ?_, ?_⟩
  · exact (middleEquiv_apply L₁ L₂ L₃ s a (e.symm t) c).symm.trans
      (e.apply_symm_apply t)
  · intro b h
    apply e.injective
    calc
      e b = t := (middleEquiv_apply L₁ L₂ L₃ s a b c).trans h
      _ = e (e.symm t) := (e.apply_symm_apply t).symm

theorem unique_last (a b : C) : ∃! c, run3 L₁ L₂ L₃ s (a,b,c) = t := by
  let e := lastEquiv L₁ L₂ L₃ s a b
  refine ⟨e.symm t, ?_, ?_⟩
  · exact (lastEquiv_apply L₁ L₂ L₃ s a b (e.symm t)).symm.trans
      (e.apply_symm_apply t)
  · intro c h
    apply e.injective
    calc
      e c = t := (lastEquiv_apply L₁ L₂ L₃ s a b c).trans h
      _ = e (e.symm t) := (e.apply_symm_apply t).symm

abbrev Bridge := {p : C × C × C // run3 L₁ L₂ L₃ s p = t}

def pairEquiv : C × C ≃ Bridge L₁ L₂ L₃ s t where
  toFun p := ⟨(p.1, p.2, (lastEquiv L₁ L₂ L₃ s p.1 p.2).symm t), by
    change lastEquiv L₁ L₂ L₃ s p.1 p.2 _ = t
    exact Equiv.apply_symm_apply _ _⟩
  invFun p := (p.1.1, p.1.2.1)
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨a,b,c⟩, h⟩
    apply Subtype.ext
    change (a,b,(lastEquiv L₁ L₂ L₃ s a b).symm t) = (a,b,c)
    change lastEquiv L₁ L₂ L₃ s a b c = t at h
    rw [← h, Equiv.symm_apply_apply]

variable [Fintype C] [DecidableEq C] [DecidableEq S]

theorem card_bridge : Fintype.card (Bridge L₁ L₂ L₃ s t) = Fintype.card C ^ 2 := by
  rw [← Fintype.card_congr (pairEquiv L₁ L₂ L₃ s t), Fintype.card_prod, pow_two]

def repeat12 (a : C) : C × C × C :=
  (a,a,(lastEquiv L₁ L₂ L₃ s a a).symm t)
def repeat13 (a : C) : C × C × C :=
  (a,(middleEquiv L₁ L₂ L₃ s a a).symm t,a)
def repeat23 (b : C) : C × C × C :=
  ((firstEquiv L₁ L₂ L₃ s b b).symm t,b,b)

def duplicates : Finset (C × C × C) :=
  Finset.univ.filter (fun p : C × C × C =>
    run3 L₁ L₂ L₃ s p = t ∧ (p.1 = p.2.1 ∨ p.1 = p.2.2 ∨ p.2.1 = p.2.2))

theorem card_duplicates : (duplicates L₁ L₂ L₃ s t).card ≤ 3 * Fintype.card C := by
  let A : Finset (C × C × C) := Finset.univ.image (repeat12 L₁ L₂ L₃ s t)
  let B : Finset (C × C × C) := Finset.univ.image (repeat13 L₁ L₂ L₃ s t)
  let D : Finset (C × C × C) := Finset.univ.image (repeat23 L₁ L₂ L₃ s t)
  have hsub : duplicates L₁ L₂ L₃ s t ⊆ (A ∪ B) ∪ D := by
    intro p hp
    rcases p with ⟨a,b,c⟩
    have hp' := (Finset.mem_filter.mp hp).2
    change run3 L₁ L₂ L₃ s (a,b,c) = t ∧ (a = b ∨ a = c ∨ b = c) at hp'
    rcases hp' with ⟨h, h₁ | h₂ | h₃⟩
    · subst b
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_image.mpr
      refine ⟨a, Finset.mem_univ _, ?_⟩
      change (a,a,(lastEquiv L₁ L₂ L₃ s a a).symm t) = (a,a,c)
      change lastEquiv L₁ L₂ L₃ s a a c = t at h
      rw [← h, Equiv.symm_apply_apply]
    · subst c
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨a, Finset.mem_univ _, ?_⟩
      change (a,(middleEquiv L₁ L₂ L₃ s a a).symm t,a) = (a,b,a)
      have he : middleEquiv L₁ L₂ L₃ s a a b = t := by simpa only [middleEquiv_apply] using h
      rw [← he, Equiv.symm_apply_apply]
    · subst c
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨b, Finset.mem_univ _, ?_⟩
      change ((firstEquiv L₁ L₂ L₃ s b b).symm t,b,b) = (a,b,b)
      have he : firstEquiv L₁ L₂ L₃ s b b a = t := by simpa only [firstEquiv_apply] using h
      rw [← he, Equiv.symm_apply_apply]
  have ha : A.card ≤ Fintype.card C := by
    simpa [A] using (Finset.card_image_le (s := (Finset.univ : Finset C)) (f := repeat12 L₁ L₂ L₃ s t))
  have hb : B.card ≤ Fintype.card C := by
    simpa [B] using (Finset.card_image_le (s := (Finset.univ : Finset C)) (f := repeat13 L₁ L₂ L₃ s t))
  have hd : D.card ≤ Fintype.card C := by
    simpa [D] using (Finset.card_image_le (s := (Finset.univ : Finset C)) (f := repeat23 L₁ L₂ L₃ s t))
  have hu := Finset.card_union_le A B
  have hv := Finset.card_union_le (A ∪ B) D
  have hs := Finset.card_le_card hsub
  omega

#print axioms unique_first
#print axioms unique_middle
#print axioms unique_last
#print axioms card_bridge
#print axioms card_duplicates

end FiniteGroupBirthday.Latin
