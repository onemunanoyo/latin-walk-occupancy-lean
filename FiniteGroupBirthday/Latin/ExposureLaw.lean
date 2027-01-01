import FiniteGroupBirthday.Latin.ConditionalReservoir
import FiniteGroupBirthday.Latin.Reservoir
import FiniteGroupBirthday.Latin.BridgeError

/-! Exact finite exposure tower and uniform remaining-set marginal.
The exposure records the value at every visible position, not just its
unordered set of values. The tower is for arbitrary real-valued statistics
on complete orderings, with actual completion-space cardinality weights. -/

namespace FiniteGroupBirthday.Latin.ExposureLaw

open Finset
open scoped BigOperators
open FiniteGroupBirthday.Latin
open FiniteGroupBirthday.Latin.ConditionalReservoir
open FiniteGroupBirthday.Latin.BridgeStats

section FiniteFibers

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

private theorem card_mul_avg (s : Finset X) (f : X → ℝ) :
    (s.card : ℝ) * avg s f = ∑ x ∈ s, f x := by
  by_cases hn : s.Nonempty
  · have hh : (s.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hn).ne'
    unfold avg
    field_simp [hh] <;> ring
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he, avg]

/-- The finite tower, valid even if individual fibers are empty. -/
theorem weighted_tower (s : Finset X) (t : Finset Y) (p : X → Y)
    (hp : ∀ x ∈ s, p x ∈ t) (f : X → ℝ) :
    avg s f = (∑ y ∈ t, ((s.filter (fun x => p x = y)).card : ℝ) *
      avg (s.filter (fun x => p x = y)) f) / (s.card : ℝ) := by
  simp_rw [card_mul_avg]
  unfold avg
  rw [Finset.sum_fiberwise_of_maps_to hp f]

/-- Constant nonempty fibers give the unweighted uniform marginal, for
arbitrary real-valued statistics, rather than only predicates. -/
theorem uniform_fiber_average (s : Finset X) (t : Finset Y) (p : X → Y)
    (hp : ∀ x ∈ s, p x ∈ t) (hs : s.Nonempty)
    (d : ℕ) (hd : ∀ y ∈ t, (s.filter (fun x => p x = y)).card = d)
    (g : Y → ℝ) :
    avg s (fun x => g (p x)) = avg t g := by
  have ht : t.Nonempty := by
    obtain ⟨x,hx⟩ := hs
    exact ⟨p x,hp x hx⟩
  have he₀ (q : Y → ℝ) :
      (∑ x ∈ s, q (p x)) = (d : ℝ) * (∑ y ∈ t, q y) := by
    calc
      _ = ∑ y ∈ t, ∑ x ∈ s with p x = y, q y :=
        (Finset.sum_fiberwise_of_maps_to' hp q).symm
      _ = ∑ y ∈ t, (d : ℝ) * q y := by
        apply Finset.sum_congr rfl
        intro y hy
        simp [hd y hy, nsmul_eq_mul]
      _ = _ := by rw [Finset.mul_sum]
  have hcard : (s.card : ℝ) = (d : ℝ) * (t.card : ℝ) := by
    simpa using he₀ (fun _ => (1 : ℝ))
  have hsn : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have htn : (t.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ht).ne'
  have hdn : (d : ℝ) ≠ 0 := by
    intro h
    exact hsn (by rw [hcard,h,zero_mul])
  unfold avg
  rw [he₀ g,hcard]
  field_simp [hdn,htn] <;> ring

end FiniteFibers

section Exposure

variable {I C : Type*} [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

/-- Exact exposed assignments: absent at hidden positions, and the
actual color at every visible position. -/
def expose (H : Finset I) (σ : I ≃ C) : I → Option C :=
  fun i => if i ∈ H then none else some (σ i)

noncomputable def assignments (H : Finset I) : Finset (I → Option C) :=
  (univ : Finset (I ≃ C)).image (expose H)

noncomputable def fiber (H : Finset I) (a : I → Option C) : Finset (I ≃ C) :=
  (univ : Finset (I ≃ C)).filter (fun σ => expose H σ = a)

theorem mem_fiber_iff (H : Finset I) (σ τ : I ≃ C) :
    τ ∈ fiber H (expose H σ) ↔ ∀ i, i ∉ H → τ i = σ i := by
  classical
  simp only [fiber, mem_filter, mem_univ, true_and]
  constructor
  · intro he i hi
    have hh := congrFun he i
    simpa [expose,hi] using hh
  · intro he
    funext i
    by_cases hi : i ∈ H
    · simp [expose,hi]
    · simp [expose,hi,he i hi]

/-- The fibers of the concrete exposure map are exactly the completion
spaces of ConditionalReservoir. -/
def exposureFiberEquiv (H : Finset I) (σ : I ≃ C) :
    (↥(fiber H (expose H σ))) ≃ Completion (↑H : Set I) σ where
  toFun τ := ⟨τ.val,(mem_fiber_iff H σ τ.val).1 τ.property⟩
  invFun τ := ⟨τ.val,(mem_fiber_iff H σ τ.val).2 τ.property⟩
  left_inv τ := by cases τ; rfl
  right_inv τ := by cases τ; rfl

/-- Each possible exposure has the same number of full completions:
the factorial of the number of hidden positions. -/
theorem assignment_fiber_card (H : Finset I) (a : I → Option C)
    (ha : a ∈ assignments H) : (fiber H a).card = H.card.factorial := by
  classical
  have ha' := Finset.mem_image.mp (show a ∈ (univ : Finset (I ≃ C)).image (expose H) from ha)
  obtain ⟨σ,_,rfl⟩ := ha'
  have he := Nat.card_congr (exposureFiberEquiv H σ)
  have hc : Nat.card (↑H : Set I) = H.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [completion_card, hc] at he
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using he

/-- Exact tower under a full uniformly random ordering. Each term is
weighted by its actual number of possible full completions. -/
theorem exposure_tower (H : Finset I) (f : (I ≃ C) → ℝ) :
    avg (univ : Finset (I ≃ C)) f =
      (∑ a ∈ assignments H, ((fiber H a).card : ℝ) * avg (fiber H a) f) /
      (Fintype.card (I ≃ C) : ℝ) := by
  classical
  have hp : ∀ σ ∈ (univ : Finset (I ≃ C)), expose H σ ∈ assignments H :=
    fun σ hσ => Finset.mem_image_of_mem _ hσ
  simpa only [fiber, Finset.card_univ] using
    weighted_tower (univ : Finset (I ≃ C)) (assignments H) (expose H) hp f

/-- Remaining colors are a function of the exact exposed assignment. -/
noncomputable def remaining (a : I → Option C) : Finset C := by
  classical
  exact univ.filter (fun c => ∀ i, a i ≠ some c)

theorem remaining_expose (H : Finset I) (σ : I ≃ C) :
    remaining (expose H σ) = H.image σ := by
  classical
  ext c
  simp only [remaining,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · intro ha
    refine ⟨σ.symm c,?_,σ.apply_symm_apply c⟩
    by_contra hi
    exact ha (σ.symm c) (by simp [expose,hi])
  · rintro ⟨j,hj,rfl⟩ i
    by_cases hi : i ∈ H
    · simp [expose,hi]
    · intro hh
      have he : σ i = σ j := by simpa [expose,hi] using hh
      rw [σ.injective he] at hi
      exact hi hj

theorem remaining_card (H : Finset I) (a : I → Option C) (ha : a ∈ assignments H) :
    (remaining a).card = H.card := by
  classical
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp
    (show a ∈ (univ : Finset (I ≃ C)).image (expose H) from ha)
  rw [remaining_expose, Finset.card_image_of_injective _ σ.injective]

set_option maxHeartbeats 1000000 in
/-- The uniform full-permutation marginal of the hidden colors is the
uniform size-m subset, without conditioning on the exposed start. -/
theorem full_remaining_average (H : Finset I) (σ₀ : I ≃ C) (g : Finset C → ℝ) :
    avg (univ : Finset (I ≃ C)) (fun σ => g (H.image σ)) =
      avg (slice C H.card) g := by
  classical
  let p : (I ≃ C) → Finset C := fun σ => H.image σ
  let d : ℕ := ((univ : Finset (I ≃ C)).filter (fun σ => p σ = p σ₀)).card
  have hp : ∀ σ ∈ (univ : Finset (I ≃ C)), p σ ∈ slice C H.card := by
    intro σ _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_image_of_injective _ σ.injective⟩
  have hd : ∀ A ∈ slice C H.card,
      ((univ : Finset (I ≃ C)).filter (fun σ => p σ = A)).card = d := by
    intro A hA
    have hcard : A.card = (H.image σ₀).card :=
      (Finset.mem_powersetCard.mp hA).2.trans
        (Finset.card_image_of_injective _ σ₀.injective).symm
    -- The two enumerations of equivalences use different DecidableEq I
    -- instances. Compare the finite sets by membership, not by reduction.
    dsimp only [p, d]
    convert reservoir_fiber_card H A (H.image σ₀) hcard using 2 <;>
      ext σ <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact uniform_fiber_average (univ : Finset (I ≃ C)) (slice C H.card)
    p hp ⟨σ₀, mem_univ _⟩ d hd g

/-- Exact remaining-set marginal over *assignments*, not over permutations.
All assignments have m! full completions, so the weights cancel. -/
theorem exposed_remaining_average (H : Finset I) (σ₀ : I ≃ C) (g : Finset C → ℝ) :
    avg (assignments H) (fun a => g (remaining a)) =
      avg (slice C H.card) g := by
  classical
  have hp : ∀ σ ∈ (univ : Finset (I ≃ C)), expose H σ ∈ assignments H :=
    fun σ hσ => Finset.mem_image_of_mem _ hσ
  have he := uniform_fiber_average (univ : Finset (I ≃ C)) (assignments H)
    (expose H) hp ⟨σ₀,mem_univ _⟩ H.card.factorial
    (fun a ha => assignment_fiber_card H a ha) (fun a => g (remaining a))
  simp_rw [remaining_expose] at he
  rw [← he]
  exact full_remaining_average H σ₀ g

/-- The four-slot estimate over actual exposed assignments with arbitrary
exposure-dependent start. In particular, hmarg is now derived, not an input. -/
theorem four_slot_over_exposures {S : Type*} [Fintype S] [DecidableEq S]
    (H : Finset I) (σ₀ : I ≃ C)
    (L₀ L₁ L₂ L₃ : LatinStep S C) (t : S)
    (start : (I → Option C) → S) (h6 : 6 ≤ H.card) :
    avg (assignments H) (fun a =>
      |(∑ x ∈ (remaining a).map ((L₀.row (start a)).toEmbedding),
        count L₁ L₂ L₃ x t (remaining a)/(H.card:ℝ)^3)/(H.card:ℝ) -
        1/Fintype.card C|) ≤
    (Fintype.card S : ℝ) *
      ((3*(Fintype.card C : ℝ)*Real.sqrt (Fintype.card C) + 9*Fintype.card C)/
        (H.card:ℝ)^3) / H.card := by
  have hm : H.card ≤ Fintype.card C := by
    rw [← Finset.card_image_of_injective H σ₀.injective]
    exact Finset.card_le_univ _
  exact exposed_four_slot_error L₁ L₂ L₃ t (assignments H) L₀ remaining start
    H.card hm h6 (remaining_card H) (exposed_remaining_average H σ₀)

#print axioms exposureFiberEquiv
#print axioms exposure_tower
#print axioms exposed_remaining_average
#print axioms four_slot_over_exposures

end Exposure
end FiniteGroupBirthday.Latin.ExposureLaw
