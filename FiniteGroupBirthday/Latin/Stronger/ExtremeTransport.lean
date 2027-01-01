import FiniteGroupBirthday.Latin.GroupTransport
import FiniteGroupBirthday.Latin.Stronger.ExtremeMain

/-! # Maximum load with arbitrary finite labels and for finite groups

The order of the colors is a uniform element of `Fin n ≃ C`.
All load definitions below count the actual positive-time walk; the group
version counts ordered prefix products, including the terminal product.
The encoding is only used in proofs, not in the definitions of the events.
-/

namespace FiniteGroupBirthday.Latin.Stronger
namespace ExtremeTransport

open Contract Transport ConditionalReservoir
noncomputable section

private theorem sup_equiv_nat {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : A → ℕ) (g : B → ℕ) (h : ∀ a, f a = g (e a)) :
    Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro a _
    rw [h a]
    exact Finset.le_sup (Finset.mem_univ (e a))
  · apply Finset.sup_le_iff.mpr
    intro b _
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [← h a]
    exact Finset.le_sup (Finset.mem_univ a)

variable {n : ℕ} {S C : Type*}

/-- Maximum of the actual labeled visit counts over every labeled state. -/
def labeledMaximum [Fintype S] [DecidableEq S] (s₀ : S)
    (F : Fin n → LatinStep S C) (q : Fin n ≃ C) : ℕ :=
  Finset.univ.sup (rawCount s₀ (unpack F) q n)

theorem maximum_encode [Fintype S] [DecidableEq S]
    (es : Fin n ≃ S) (ec : Fin n ≃ C) (s₀ : S)
    (F : Fin n → LatinStep S C) (p : Equiv.Perm (Fin n)) :
    maximumLoad (encode es ec s₀ F) p = labeledMaximum s₀ F (p.trans ec) := by
  unfold maximumLoad labeledMaximum
  exact sup_equiv_nat es _ _ (count_encode es ec s₀ F p n)

/-- The cutoff is independent of both finite label types, all schedules,
all deterministic starts and all choices of enumerations. -/
theorem labeled_extreme :
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 2 < N ∧
      ∀ n ≥ N, ∀ (S C : Type*) [Fintype S] [DecidableEq S] [Fintype C],
      Fintype.card S = n → Fintype.card C = n →
      ∀ (s₀ : S) (F : Fin n → LatinStep S C),
        freq (fun q : Fin n ≃ C =>
          ε < |(labeledMaximum s₀ F q : ℝ) /
            (Real.log n / Real.log (Real.log n)) - 1|) ≤ δ := by
  intro ε hε δ hδ
  obtain ⟨N,hN,h⟩ := extremeClaim ε hε δ hδ
  refine ⟨N,hN,?_⟩
  intro n hn S C _ _ _ hs hc s₀ F
  classical
  let es : Fin n ≃ S := (Fintype.equivFinOfCardEq hs).symm
  let ec : Fin n ≃ C := (Fintype.equivFinOfCardEq hc).symm
  rw [← freq_equiv (orderingEquiv ec) (fun q : Fin n ≃ C =>
    ε < |(labeledMaximum s₀ F q : ℝ) /
      (Real.log n / Real.log (Real.log n)) - 1|)]
  change freq (fun p : Equiv.Perm (Fin n) =>
    ε < |(labeledMaximum s₀ F (p.trans ec) : ℝ) /
      (Real.log n / Real.log (Real.log n)) - 1|) ≤ δ
  simpa only [maximum_encode] using h n hn (encode es ec s₀ F)

section Groups

variable {G : Type*} [Group G] [DecidableEq G]

/-- A direct count from the original ordered partial products, not a
count defined by relabeling a canonical Latin schedule. -/
def groupLoad (q : Fin n ≃ G) (s : G) : ℕ :=
  ((Finset.range n).filter (fun t => FiniteGroupBirthday.prefixProduct q (t+1) = s)).card

def groupMaximum [Fintype G] (q : Fin n ≃ G) : ℕ :=
  Finset.univ.sup (groupLoad q)

theorem count_group (e : Fin n ≃ G) (p : Equiv.Perm (Fin n)) (v : Fin n) :
    visitCount (groupSchedule e) p n v = groupLoad (p.trans e) (e v) := by
  classical
  unfold visitCount groupLoad
  apply congrArg Finset.card
  apply Finset.ext
  intro t
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨ht,hv⟩
    refine ⟨ht,?_⟩
    rw [← stateAt_group e p (t+1) (by omega), hv]
  · rintro ⟨ht,hv⟩
    refine ⟨ht,e.injective ?_⟩
    rw [stateAt_group e p (t+1) (by omega), hv]

theorem maximum_group [Fintype G] (e : Fin n ≃ G) (p : Equiv.Perm (Fin n)) :
    maximumLoad (groupSchedule e) p = groupMaximum (p.trans e) := by
  unfold maximumLoad groupMaximum
  exact sup_equiv_nat e _ _ (count_group e p)

/-- Full-length maximum multiplicity among all nonempty ordered prefix
products of a uniform ordering of a finite group. No commutativity. -/
theorem group_extreme :
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 2 < N ∧
      ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
      N ≤ Fintype.card G →
      freq (fun q : Fin (Fintype.card G) ≃ G =>
        ε < |(groupMaximum q : ℝ) /
          (Real.log (Fintype.card G) / Real.log (Real.log (Fintype.card G))) - 1|) ≤ δ := by
  intro ε hε δ hδ
  obtain ⟨N,hN,h⟩ := extremeClaim ε hε δ hδ
  refine ⟨N,hN,?_⟩
  intro G _ _ _ hn
  classical
  let n := Fintype.card G
  let e : Fin n ≃ G := (Fintype.equivFin G).symm
  change freq (fun q : Fin n ≃ G => ε < |(groupMaximum q : ℝ) /
    (Real.log n / Real.log (Real.log n)) - 1|) ≤ δ
  rw [← freq_equiv (orderingEquiv e) (fun q : Fin n ≃ G =>
    ε < |(groupMaximum q : ℝ) /
      (Real.log n / Real.log (Real.log n)) - 1|)]
  change freq (fun p : Equiv.Perm (Fin n) =>
    ε < |(groupMaximum (p.trans e) : ℝ) /
      (Real.log n / Real.log (Real.log n)) - 1|) ≤ δ
  simpa only [maximum_group] using h n hn (groupSchedule e)

end Groups

#print axioms maximum_encode
#print axioms maximum_group
#print axioms labeled_extreme
#print axioms group_extreme

end
end ExtremeTransport
end FiniteGroupBirthday.Latin.Stronger
