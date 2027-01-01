import FiniteGroupBirthday.Latin.JointHitReduction
import FiniteGroupBirthday.Latin.PathFactorization

/-! Finite composition lemmas used in the long-gap joint-hit estimate.
These lemmas identify the iid bridge statistic with the exact cardinality
of the event, and average conditional probabilities over actual exposures.
There is no probability-space abstraction or assumed independence here. -/

namespace FiniteGroupBirthday.Latin.LongGapBridge

open Finset
open scoped BigOperators
open ConditionalReservoir BridgeStats ExposureLaw DuplicatePivots

noncomputable section
open Classical

section ExposureComposition

variable {I C : Type*} [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

/-- The exposure tower has equal weights because every actual exposure
has exactly |H|! full completions. -/
theorem uniform_exposure_avg (H : Finset I) (σ₀ : I ≃ C)
    (f : (I ≃ C) → ℝ) :
    avg (univ : Finset (I ≃ C)) f =
      avg (assignments (C := C) H) (fun a => avg (fiber H a) f) := by
  have ha : (assignments (C := C) H).Nonempty :=
    ⟨expose H σ₀, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hp : ∀ σ ∈ (univ : Finset (I ≃ C)), expose H σ ∈ assignments (C := C) H :=
    fun σ hσ => Finset.mem_image_of_mem _ hσ
  have hcard : (Fintype.card (I ≃ C) : ℝ) =
      (H.card.factorial : ℝ) * ((assignments (C := C) H).card : ℝ) := by
    calc
      _ = ∑ σ : I ≃ C, (1 : ℝ) := by simp
      _ = ∑ a ∈ assignments (C := C) H, ∑ σ ∈ (univ : Finset (I ≃ C)) with
          expose H σ = a, (1 : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to' hp (fun _ => (1 : ℝ))).symm
      _ = ∑ a ∈ assignments (C := C) H, (H.card.factorial : ℝ) := by
        apply Finset.sum_congr rfl
        intro a hm
        have hc := assignment_fiber_card H a hm
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, fiber] using
          congrArg (fun x : ℕ => (x : ℝ)) hc
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  rw [exposure_tower, hcard]
  have hs : (H.card.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos H.card).ne'
  have hd : ((assignments (C := C) H).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ha).ne'
  calc
    _ = (∑ a ∈ assignments (C := C) H, (H.card.factorial : ℝ) * avg (fiber H a) f) /
        ((H.card.factorial : ℝ) * ((assignments (C := C) H).card : ℝ)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro a hm
      rw [assignment_fiber_card H a hm]
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold avg
      field_simp [hs, hd]

/-- On each exposure the finite fiber indicator average is exactly the
event probability in the concrete completion space. -/
theorem fiber_freq (H : Finset I) (σ : I ≃ C) (Q : (I ≃ C) → Prop) :
    avg (fiber H (expose H σ)) (fun τ => if Q τ then 1 else 0) =
      freq (fun τ : Completion (↑H : Set I) σ => Q τ.val) := by
  let E := exposureFiberEquiv H σ
  rw [← freq_equiv E (fun τ : Completion (↑H : Set I) σ => Q τ.val)]
  rw [JointHitReduction.freq_eq_avg]
  unfold avg
  change (∑ τ ∈ fiber H (expose H σ), (if Q τ then 1 else 0 : ℝ)) /
      ((fiber H (expose H σ)).card : ℝ) =
    (∑ τ ∈ (fiber H (expose H σ)).attach, (if Q τ.val then 1 else 0 : ℝ)) /
      ((fiber H (expose H σ)).attach.card : ℝ)
  rw [Finset.sum_attach (fiber H (expose H σ))
    (fun τ : I ≃ C => if Q τ then (1:ℝ) else 0), Finset.card_attach]

/-- The available-color subtype equals the finite reservoir read from
the exposed assignment. -/
def availableRemainingEquiv (H : Finset I) (σ : I ≃ C) :
    available (↑H : Set I) σ ≃ ↥(remaining (expose H σ)) :=
  (Equiv.refl C).subtypeEquiv fun c => by
    change σ.symm c ∈ H ↔ c ∈ remaining (expose H σ)
    rw [remaining_expose, Finset.mem_image]
    constructor
    · intro hc
      exact ⟨σ.symm c, hc, σ.apply_symm_apply c⟩
    · rintro ⟨i, hi, he⟩
      simpa [← he] using hi

end ExposureComposition

section FourSlots

variable {S C : Type*} [Fintype C] [DecidableEq C]

private theorem mem_restricted_iff (T : Fin 4 → LatinStep S C)
    (s t : S) (A : Finset C) (p : C × C × C) :
    p ∈ restricted (T 1) (T 2) (T 3) s t A ↔
      run3 (T 1) (T 2) (T 3) s p = t ∧
      p.1 ∈ A ∧ p.2.1 ∈ A ∧ p.2.2 ∈ A := by
  rw [restricted, Finset.mem_filter, allBridges, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨h, hs (by simp [colors3]), hs (by simp [colors3]), hs (by simp [colors3])⟩
  · rintro ⟨h, h1, h2, h3⟩
    refine ⟨h, ?_⟩
    intro x hx
    simp only [colors3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h <;> subst x <;> assumption

/-- A successful four-color iid sample consists exactly of its first
color and a successful last-three-color bridge in the same reservoir. -/
private def fourEventEquiv (T : Fin 4 → LatinStep S C) (s t : S) (A : Finset C) :
    {f : Fin 4 → ↥A // run4 T s (fun i => (f i).val) = t} ≃
      Σ a : ↥A, ↥(restricted (T 1) (T 2) (T 3) ((T 0).row s a.val) t A) where
  toFun f := ⟨f.val 0, ⟨((f.val 1).val, (f.val 2).val, (f.val 3).val),
    (mem_restricted_iff T _ t A _).2
      ⟨by simpa only [run4, run3, LatinStep.col_eq_row] using f.property,
        (f.val 1).property, (f.val 2).property, (f.val 3).property⟩⟩⟩
  invFun z := by
    have h := (mem_restricted_iff T _ t A _).1 z.2.property
    refine ⟨![z.1, ⟨z.2.val.1,h.2.1⟩, ⟨z.2.val.2.1,h.2.2.1⟩,
      ⟨z.2.val.2.2,h.2.2.2⟩], ?_⟩
    simpa [run4, run3, LatinStep.col_eq_row] using h.1
  left_inv f := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv z := by
    rcases z with ⟨a, ⟨⟨b,c,d⟩, h⟩⟩
    rfl

/-- The bridge probability is the actual conditional iid count in
the four labeled slots, including samples with repeated colors. -/
theorem four_slot_freq_eq (T : Fin 4 → LatinStep S C) (s t : S)
    (A : Finset C) (hA : A.Nonempty) :
    freq (fun f : Fin 4 → ↥A => run4 T s (fun i => (f i).val) = t) =
      (∑ x ∈ A.map ((T 0).row s).toEmbedding,
        count (T 1) (T 2) (T 3) x t A / (A.card : ℝ)^3) / A.card := by
  have hn : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  unfold freq
  rw [Nat.card_congr (fourEventEquiv T s t A)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_sum]
  change (∑ a ∈ A.attach, count (T 1) (T 2) (T 3) ((T 0).row s a.val) t A) /
    (A.card : ℝ)^4 = _
  rw [Finset.sum_attach A
    (fun a : C => count (T 1) (T 2) (T 3) ((T 0).row s a) t A)]
  simp only [Finset.sum_map]
  rw [← Finset.sum_div]
  -- Successive division by M³ and M is exactly division by M⁴.
  rw [div_div, ← pow_succ]
  rfl

/-- Fixing the first three colors determines at most one final color.
An injection of successful samples into triples gives the pointwise
upper bound, without any distributional assumption on the start. -/
theorem four_slot_freq_le (T : Fin 4 → LatinStep S C) (s t : S)
    (A : Finset C) (hA : A.Nonempty) :
    freq (fun f : Fin 4 → ↥A => run4 T s (fun i => (f i).val) = t) ≤
      1 / (A.card : ℝ) := by
  let E := {f : Fin 4 → ↥A // run4 T s (fun i => (f i).val) = t}
  let proj (f : E) : ↥A × ↥A × ↥A := (f.val 0, f.val 1, f.val 2)
  have hinj : Function.Injective proj := by
    intro f g h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg (fun x : ↥A × ↥A × ↥A => x.2.1) h
    have h2 := congrArg (fun x : ↥A × ↥A × ↥A => x.2.2) h
    have hp : ∀ i : Fin 4, i ≠ 3 → (f.val i).val = (g.val i).val := by
      intro i hi
      fin_cases i
      · exact congrArg Subtype.val h0
      · exact congrArg Subtype.val h1
      · exact congrArg Subtype.val h2
      · exact False.elim (hi rfl)
    have h3 := unique_pivot T s 3 (fun i => (f.val i).val)
      (fun i => (g.val i).val) hp (f.property.trans g.property.symm)
    apply Subtype.ext
    funext i
    by_cases hi : i = 3
    · subst i
      exact Subtype.ext h3
    · exact Subtype.ext (hp i hi)
  have hc := Fintype.card_le_of_injective proj hinj
  have hreal : (Fintype.card E : ℝ) ≤ (A.card : ℝ)^3 := by
    simp only [Fintype.card_prod, Fintype.card_coe] at hc
    exact_mod_cast (show Fintype.card E ≤ A.card^3 by simpa [pow_succ, mul_assoc] using hc)
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  unfold freq
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Nat.cast_pow]
  change (Fintype.card E : ℝ) / (A.card : ℝ)^4 ≤ _
  calc
    _ ≤ (A.card : ℝ)^3 / (A.card : ℝ)^4 :=
      div_le_div_of_nonneg_right hreal (by positivity)
    _ = _ := by field_simp [ne_of_gt hn] <;> ring

end FourSlots

#print axioms uniform_exposure_avg
#print axioms fiber_freq
#print axioms four_slot_freq_eq
#print axioms four_slot_freq_le

end
end FiniteGroupBirthday.Latin.LongGapBridge
