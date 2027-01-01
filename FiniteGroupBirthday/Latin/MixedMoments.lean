import FiniteGroupBirthday.Latin.Moments
import FiniteGroupBirthday.Latin.Statement

/-! Finite double counting of mixed binomial moments, for any finite number
of labels. Labels select UNORDERED sets of time indices, so there is no
factorial factor in the sum. The same time at two distinct sites contributes
zero, rather than being treated as an independent pair of hits. -/

namespace FiniteGroupBirthday.Latin.MixedMoments

open Finset
open scoped BigOperators

variable {Ω I T : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq T]

/-- An independently chosen unordered collection of the prescribed number
of time slots for each label. These collections may initially overlap. -/
abbrev Choices (times : Finset T) (a : I → ℕ) :=
  (i : I) → ↥(times.powersetCard (a i))

def accepts (hit : Ω → I → T → Prop) {times : Finset T} {a : I → ℕ}
    (ω : Ω) (u : Choices times a) : Prop :=
  ∀ i, ∀ t ∈ (u i).val, hit ω i t

noncomputable def event (hit : Ω → I → T → Prop) {times : Finset T}
    {a : I → ℕ} (u : Choices times a) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun ω => accepts hit ω u)

noncomputable def eventProb (hit : Ω → I → T → Prop) {times : Finset T}
    {a : I → ℕ} (u : Choices times a) : ℝ :=
  ((event hit u).card : ℝ) / (Fintype.card Ω : ℝ)

/-- For one outcome the accepted tuples are exactly the product of
the powersets of its actual hit times. -/
noncomputable def choicesEquiv (times : Finset T) (a : I → ℕ)
    (hit : Ω → I → T → Prop) (ω : Ω) :
    {u : Choices times a // accepts hit ω u} ≃
      ((i : I) → ↥((hitTimes times (fun x t => hit x i t) ω).powersetCard (a i))) := by
  classical
  refine
    { toFun := fun u i => ⟨(u.val i).val, ?_⟩
      invFun := fun v => ⟨fun i => ⟨(v i).val, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (u.val i).property
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, hcard⟩
    intro t ht
    exact Finset.mem_filter.mpr ⟨hsub ht, u.property i t ht⟩
  · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (v i).property
    apply Finset.mem_powersetCard.mpr
    exact ⟨fun t ht => (Finset.mem_filter.mp (hsub ht)).1, hcard⟩
  · intro i t ht
    exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (v i).property).1 ht)).2
  · intro u
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl
  · intro v
    funext i
    apply Subtype.ext
    rfl

/-- Sum over outcomes first, or over labelled tuples of time subsets
first. The sample space is finite and its outcomes are unweighted. -/
theorem count (times : Finset T) (a : I → ℕ) (hit : Ω → I → T → Prop) :
    (∑ ω : Ω, ∏ i : I, (hitTimes times (fun x t => hit x i t) ω).card.choose (a i)) =
    ∑ u : Choices times a, (event hit u).card := by
  classical
  calc
    _ = ∑ ω : Ω, ∑ u : Choices times a, (if accepts hit ω u then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro ω _
      calc
        _ = Fintype.card
              ((i : I) → ↥((hitTimes times (fun x t => hit x i t) ω).powersetCard (a i))) := by
          simp only [Fintype.card_pi, Fintype.card_coe, Finset.card_powersetCard]
        _ = Fintype.card {u : Choices times a // accepts hit ω u} :=
          (Fintype.card_congr (choicesEquiv times a hit ω)).symm
        _ = _ := by
          rw [Fintype.card_subtype, Finset.sum_boole]
          simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp [Finset.sum_boole, event]

/-- Uniform probability form of the exact identity. Nonemptiness is
required so that this arithmetic quotient really is a probability. -/
theorem uniform (times : Finset T) (a : I → ℕ) (hit : Ω → I → T → Prop) [Nonempty Ω] :
    (∑ ω : Ω, ∏ i : I,
      ((hitTimes times (fun x t => hit x i t) ω).card.choose (a i) : ℝ)) /
        (Fintype.card Ω : ℝ) =
    ∑ u : Choices times a, eventProb hit u := by
  classical
  have h : (∑ ω : Ω, ∏ i : I,
      ((hitTimes times (fun x t => hit x i t) ω).card.choose (a i) : ℝ)) =
      ∑ u : Choices times a, ((event hit u).card : ℝ) := by
    exact_mod_cast count times a hit
  rw [h, Finset.sum_div] <;> rfl

/-- Exact specialization to the manuscript's random walk. Slots 0,…,m−1
refer to visited states at POSITIVE times 1,…,m. -/
theorem schedule_uniform {n : ℕ} (L : Schedule n) (m : ℕ) (_hm : m ≤ n)
    (v : I ↪ Fin n) (a : I → ℕ) :
    (∑ π : Equiv.Perm (Fin n), ∏ i : I, ((visitCount L π m (v i)).choose (a i) : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
    ∑ u : Choices (Finset.range m) a,
      eventProb (fun π i t => stateAt L π (t+1) = v i) u := by
  classical
  have hcount (π : Equiv.Perm (Fin n)) (i : I) :
      (hitTimes (Finset.range m)
        (fun π' t => stateAt L π' (t+1) = v i) π).card = visitCount L π m (v i) := by
    unfold hitTimes visitCount
    exact congrArg Finset.card (by ext t <;> simp only [Finset.mem_filter])
  simpa only [hcount] using
    (uniform (Finset.range m) a
      (fun (π : Equiv.Perm (Fin n)) i t => stateAt L π (t+1) = v i))

/-- Overlapping slots for distinct site labels have zero contribution. -/
theorem schedule_zero_of_overlap {n m : ℕ} (L : Schedule n) (v : I ↪ Fin n)
    {a : I → ℕ} (u : Choices (Finset.range m) a) {i j : I} (hne : i ≠ j)
    {t : ℕ} (hi : t ∈ (u i).val) (hj : t ∈ (u j).val) :
    eventProb (fun π l k => stateAt L π (k+1) = v l) u = 0 := by
  classical
  let hit := fun (π : Equiv.Perm (Fin n)) (l : I) (k : ℕ) =>
    stateAt L π (k+1) = v l
  have hfalse (π : Equiv.Perm (Fin n)) : ¬ accepts hit π u := by
    intro h
    exact hne (v.injective ((h i t hi).symm.trans (h j t hj)))
  have he : event hit u = ∅ := by
    ext π
    simp [event, hfalse π]
  change ((event hit u).card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = 0
  rw [he]
  simp

#print axioms count
#print axioms schedule_uniform
#print axioms schedule_zero_of_overlap

end FiniteGroupBirthday.Latin.MixedMoments
