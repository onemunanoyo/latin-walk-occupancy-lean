import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Group-free finite forced-count lemmas, reused from the owner's Lev formalization,
commit 95be8b3c9e0657bae997425ff62f5b99b035de10, Atoms.lean (only the group-free section). -/
namespace LevAtoms
open Finset
variable {I K G : Type*} [Fintype I] [Fintype K] [Fintype G]
  [DecidableEq I] [DecidableEq G]

/-- Move the pivots to any given injection into the hidden slots,
without disturbing the visible slots. -/
theorem move (H : Finset I) (p e : K ↪ ↥H) :
    ∃ σ : Equiv.Perm I, (∀ i, σ (p i) = (e i).val) ∧ (∀ x ∉ H, σ x = x) := by
  classical
  let f := p.toEquivRange.symm.trans e.toEquivRange
  let s := f.extendSubtype
  refine ⟨Equiv.Perm.ofSubtype (p := fun x => x ∈ H) s, ?_, ?_⟩
  · intro i
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ (p i).property]
    have h : s (p i) = e i := by
      change f.extendSubtype (p i) = e i
      rw [Equiv.extendSubtype_apply_of_mem f _ (Set.mem_range_self i)]
      change (e.toEquivRange (p.toEquivRange.symm (p.toEquivRange i))).val = e i
      rw [Equiv.symm_apply_apply]
      rfl
    exact congrArg Subtype.val h
  · intro x hx
    exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

/-- If visible slots determine the k pivot values on a family of orderings,
each ordering in the family encodes (|H|)_k distinct orderings, and all
these images are disjoint, even across different visible data. -/
theorem forced_bound (H : Finset I) (p : K ↪ ↥H) (good : Finset (I ≃ G))
    (force : ∀ a ∈ good, ∀ b ∈ good, (∀ x ∉ H, a x = b x) →
        ∀ i, a (p i) = b (p i)) :
    good.card * H.card.descFactorial (Fintype.card K) ≤ Fintype.card (I ≃ G) := by
  classical
  choose σ hp hfixed using move H p
  let encode : (↥good × (K ↪ ↥H)) → (I ≃ G) :=
    fun z => (σ z.2).symm.trans z.1.val
  have inj : Function.Injective encode := by
    rintro ⟨a,e⟩ ⟨b,f⟩ h
    change (σ e).symm.trans a.val = (σ f).symm.trans b.val at h
    have vis : ∀ x ∉ H, a.val x = b.val x := by
      intro x hx
      have he : (σ e).symm x = x := (Equiv.symm_apply_eq _).mpr (hfixed e x hx).symm
      have hf : (σ f).symm x = x := (Equiv.symm_apply_eq _).mpr (hfixed f x hx).symm
      simpa only [Equiv.trans_apply, he, hf] using DFunLike.congr_fun h x
    have piv := force _ a.property _ b.property vis
    have ef : e = f := by
      apply Function.Embedding.ext
      intro i
      apply Subtype.ext
      apply ((σ e).symm.trans a.val).injective
      calc
        _ = a.val (p i) := by rw [← hp e i, Equiv.trans_apply, Equiv.symm_apply_apply]
        _ = b.val (p i) := piv i
        _ = _ := by rw [h, ← hp f i, Equiv.trans_apply, Equiv.symm_apply_apply]
    subst f
    have ab : a = b := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using
        DFunLike.congr_fun h (σ e x)
    rw [ab]
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_embedding_eq] using
    Fintype.card_le_of_injective encode inj


#print axioms move
#print axioms forced_bound
end LevAtoms
