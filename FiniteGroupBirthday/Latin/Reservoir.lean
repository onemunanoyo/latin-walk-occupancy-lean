import Mathlib

namespace FiniteGroupBirthday.Latin
open Finset
-- Enumerating equivalences needs decidable equality on the position type as well.
open scoped Classical

/-- All subsets of the same size have equally many permutation preimages
under the map which retains the values on a fixed set of positions. -/
theorem reservoir_fiber_card {I C : Type*} [Fintype I] [Fintype C]
    [DecidableEq C] (H : Finset I) (A B : Finset C) (h : A.card = B.card) :
    ((univ : Finset (I ≃ C)).filter (fun (e : I ≃ C) => H.image (fun i => e i) = A)).card =
    ((univ : Finset (I ≃ C)).filter (fun (e : I ≃ C) => H.image (fun i => e i) = B)).card := by
  classical
  let p : ↥A ≃ ↥B := Finset.equivOfCardEq h
  let τ : Equiv.Perm C := p.extendSubtype
  have hmap : A.image τ = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact p.extendSubtype_mem x hx
    · intro hy
      let x := p.symm ⟨y,hy⟩
      refine Finset.mem_image.mpr ⟨x.val,x.property,?_⟩
      change p.extendSubtype x.val = y
      rw [p.extendSubtype_apply_of_mem x.val x.property]
      change (p (p.symm ⟨y,hy⟩)).val = y
      simp
  let E : (I ≃ C) ≃ (I ≃ C) := {
    toFun := fun e => e.trans τ
    invFun := fun e => e.trans τ.symm
    left_inv := by intro e; ext i; simp
    right_inv := by intro e; ext i; simp }
  apply Finset.card_equiv E
  intro σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change H.image σ = A ↔ H.image (σ.trans τ) = B
  have heq : H.image (σ.trans τ) = (H.image σ).image τ := by
    rw [Finset.image_image]
    rfl
  rw [heq, ← hmap]
  exact (Finset.image_injective τ.injective).eq_iff.symm

#print axioms reservoir_fiber_card
end FiniteGroupBirthday.Latin
