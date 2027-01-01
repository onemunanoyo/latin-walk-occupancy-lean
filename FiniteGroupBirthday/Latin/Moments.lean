import Mathlib

namespace FiniteGroupBirthday.Latin
open Finset
open scoped BigOperators
variable {Ω T : Type*} [Fintype Ω] [DecidableEq T]

noncomputable def hitTimes (times : Finset T) (hit : Ω → T → Prop) (ω : Ω) : Finset T := by
  classical
  exact times.filter (hit ω)

noncomputable def jointHits (hit : Ω → T → Prop) (U : Finset T) : Finset Ω := by
  classical
  exact univ.filter (fun ω => ∀ t ∈ U, hit ω t)

theorem binomial_moment_count (times : Finset T) (hit : Ω → T → Prop) (r : ℕ) :
    (∑ ω : Ω, (hitTimes times hit ω).card.choose r) =
    ∑ U ∈ times.powersetCard r, (jointHits hit U).card := by
  classical
  calc
    _ = ∑ ω : Ω, ∑ U ∈ times.powersetCard r, (if ∀ t ∈ U, hit ω t then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.sum_boole, ← Finset.card_powersetCard]
      apply congrArg Finset.card
      ext U
      simp only [hitTimes, Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      aesop
    _ = _ := by
      rw [Finset.sum_comm]
      -- The indicator sum is the cardinality of the joint-hit fiber, cast to ℕ.
      simp [Finset.sum_boole, jointHits]

#print axioms binomial_moment_count
end FiniteGroupBirthday.Latin
