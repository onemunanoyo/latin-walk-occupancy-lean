import FiniteGroupBirthday.Latin.LongGapBridge

/-! Long-gap joint hits: exact exposure + iid independent bridge events
+ rare joint duplicate bound + conditioning back to permutations. -/

namespace FiniteGroupBirthday.Latin.LongGapEstimate

open Finset
open scoped BigOperators
open BridgeStats ConditionalReservoir ExposureLaw JointHitReduction
open LongGapBridge PathFactorization DuplicatePivots

noncomputable section
open Classical

private theorem freq_nonneg {X : Type*} (Q : X → Prop) : 0 ≤ freq Q := by
  unfold freq
  positivity

private theorem freq_le_one {X : Type*} [Fintype X] [Nonempty X] (Q : X → Prop) :
    freq Q ≤ 1 := by
  rw [freq_eq_avg]
  calc
    _ ≤ avg (univ : Finset X) (fun _ => (1 : ℝ)) := by
      apply avg_mono
      intro x _
      by_cases h : Q x <;> simp [h]
    _ = 1 := avg_const _ Finset.univ_nonempty _

private def curryEquiv (B J A : Type*) : ((B × J) → A) ≃ (B → J → A) where
  toFun f := fun b j => f (b,j)
  invFun f := fun bj => f bj.1 bj.2
  left_inv f := by funext bj; cases bj; rfl
  right_inv f := rfl

set_option maxHeartbeats 1000000 in
/-- Independence is used only in the iid auxiliary experiment.
The original permutation experiment is not treated as independent. -/
theorem block_product {B A S C : Type*} [Fintype B] [Fintype A]
    (into : A → C) (T : B → Fin 4 → LatinStep S C) (s t : B → S) :
    freq (fun f : B × Fin 4 → A => ∀ b,
      run4 (T b) (s b) (fun j => into (f (b,j))) = t b) =
      ∏ b : B, freq (fun f : Fin 4 → A =>
        run4 (T b) (s b) (fun j => into (f j)) = t b) := by
  let E := curryEquiv B (Fin 4) A
  calc
    _ = freq (fun f : B → Fin 4 → A => ∀ b,
        run4 (T b) (s b) (fun j => into (f b j)) = t b) :=
      freq_equiv E (fun f => ∀ b, run4 (T b) (s b) (fun j => into (f b j)) = t b)
    _ = _ := freq_independent (B := B) (U := Fin 4 → A)
      (fun (b : B) (f : Fin 4 → A) => run4 (T b) (s b) (fun j => into (f j)) = t b)

private def transportDraws {K A B : Type*} (e : A ≃ B) :
    DistinctDraws K A ≃ DistinctDraws K B where
  toFun f := ⟨e ∘ f.val, e.injective.comp f.property⟩
  invFun f := ⟨e.symm ∘ f.val, e.symm.injective.comp f.property⟩
  left_inv f := by apply Subtype.ext; funext i; simp
  right_inv f := by apply Subtype.ext; funext i; simp

variable {n r : ℕ}

private theorem completion_freq_remaining (L : Schedule n)
    (P : SeparatedPlan n r) (u : ℕ → Fin n) (hu0 : u 0 = L.start)
    (σ : Equiv.Perm (Fin n)) :
    freq (fun τ : Completion (↑P.hidden : Set (Fin n)) σ =>
      ∀ i ≤ r, stateAt L τ.val (P.t i) = u i) =
    freq (fun f : DistinctDraws (Fin r × Fin 4) ↥(remaining (expose P.hidden σ)) =>
      ∀ i : Fin r, run4 (tables L P i)
        (gapStart L P u (expose P.hidden σ) i)
        (fun j => (f.val (i,j)).val) = u (i.val+1)) := by
  rw [completion_hits_eq_distinct_iid L P u hu0 σ]
  let E := transportDraws (K := Fin r × Fin 4) (availableRemainingEquiv P.hidden σ)
  rw [← freq_equiv E (fun f => ∀ i : Fin r, run4 (tables L P i)
    (gapStart L P u (expose P.hidden σ) i)
    (fun j => (f.val (i,j)).val) = u (i.val+1))]
  rfl

/-- Every separated tuple has the following explicit rare-scale error
bound. The denominator d is the exact iid distinctness probability and
is independent of the exposed assignment. This statement retains it
rather than hiding the conditioning in an asymptotic constant. -/
theorem jointHit_long (L : Schedule n) (P : SeparatedPlan n (r+1))
    (u : ℕ → Fin n) (hu0 : u 0 = L.start)
    (h6 : 6 ≤ P.hidden.card)
    (hD : (4*(r+1))^2 < P.hidden.card) :
    let M := P.hidden.card
    let d := freq (fun f : Fin (r+1) × Fin 4 → Fin M => Function.Injective f)
    0 < d ∧ 1-((4*(r+1):ℕ):ℝ)^2/M ≤ d ∧ d ≤ 1 ∧
      |freq (fun π : Equiv.Perm (Fin n) =>
          ∀ i ≤ r+1, stateAt L π (P.t i) = u i) - (1/(n:ℝ))^(r+1)| ≤
      ((1/(M:ℝ))^r * ((r+1:ℕ):ℝ) *
        ((n:ℝ) * ((3*(n:ℝ)*Real.sqrt n+9*n)/(M:ℝ)^3)/M) +
        ((4*(r+1):ℕ):ℝ)^2/(M:ℝ)^(r+2) +
        (1/(n:ℝ))^(r+1)*(1-d))/d := by
  dsimp only
  let H := P.hidden
  let M := H.card
  let K := Fin (r+1) × Fin 4
  let d := freq (fun f : K → Fin M => Function.Injective f)
  let c := (1/(n:ℝ))^(r+1)
  let e := (1/(M:ℝ))^r * ((r+1:ℕ):ℝ) *
    ((n:ℝ) * ((3*(n:ℝ)*Real.sqrt n+9*n)/(M:ℝ)^3)/M)
  let b := ((4*(r+1):ℕ):ℝ)^2/(M:ℝ)^(r+2)
  let D := assignments (C := Fin n) H
  let idx (i : ℕ) : Fin (r+1) := ⟨i % (r+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  let T (i : ℕ) := tables L P (idx i)
  let s (i : ℕ) (a : Fin n → Option (Fin n)) := gapStart L P u a (idx i)
  let t (i : ℕ) := u ((idx i).val+1)
  let p (a : Fin n → Option (Fin n)) (i : ℕ) :=
    freq (fun f : Fin 4 → ↥(remaining a) =>
      run4 (T i) (s i a) (fun j => (f j).val) = t i)
  let Succ (a : Fin n → Option (Fin n)) (f : K → ↥(remaining a)) :=
    ∀ i : Fin (r+1), run4 (tables L P i) (gapStart L P u a i)
      (fun j => (f (i,j)).val) = u (i.val+1)
  let prodP (a : Fin n → Option (Fin n)) := ∏ i ∈ range (r+1), p a i
  let bad (a : Fin n → Option (Fin n)) :=
    freq (fun f : K → ↥(remaining a) => Succ a f ∧ ¬Function.Injective f)
  let q (a : Fin n → Option (Fin n)) := (prodP a-bad a)/d
  have hM : 0 < M := by
    change 0 < P.hidden.card
    omega
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have hcardK : (Fintype.card K : ℝ) = ((4*(r+1):ℕ):ℝ) := by
    simp [K, Nat.mul_comm]
  have hdl : 1-((4*(r+1):ℕ):ℝ)^2/M ≤ d := by
    have hh := distinctness_lower (K := K) (A := Fin M)
    simpa only [hcardK, Fintype.card_fin] using hh
  have hDreal : ((4*(r+1):ℕ):ℝ)^2 < (M:ℝ) := by exact_mod_cast hD
  have hd : 0 < d := lt_of_lt_of_le
    (sub_pos.mpr ((div_lt_one hMR).2 hDreal)) hdl
  have hd1 : d ≤ 1 := freq_le_one _
  have hDN : D.Nonempty :=
    ⟨expose H (Equiv.refl _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hAn (a) (ha : a ∈ D) : (remaining a).Nonempty := by
    apply Finset.card_pos.mp
    rw [remaining_card H a ha]
    exact hM
  have hbridge a (ha : a ∈ D) i :
      p a i =
        (∑ x ∈ (remaining a).map (((T i 0).row (s i a)).toEmbedding),
          count (T i 1) (T i 2) (T i 3) x (t i) (remaining a)/(M:ℝ)^3)/M := by
    have hh := four_slot_freq_eq (T i) (s i a) (t i) (remaining a) (hAn a ha)
    -- The classical state equality used by the bridge proof equals the
    -- concrete Fin equality instance used by the scheduled count.
    have hdec : (fun x y : Fin n => Classical.propDecidable (x = y)) =
        (inferInstance : DecidableEq (Fin n)) := by
      funext x y
      exact Subsingleton.elim _ _
    rw [hdec] at hh
    simpa only [remaining_card H a ha] using hh
  have hp a (ha : a ∈ D) i : 0 ≤ p a i ∧ p a i ≤ 1/(M:ℝ) :=
    ⟨freq_nonneg _, by simpa only [remaining_card H a ha] using
      four_slot_freq_le (T i) (s i a) (t i) (remaining a) (hAn a ha)⟩
  have havg : |avg D prodP - c| ≤ e := by
    simpa only [Fintype.card_fin] using
      exposed_bridge_product H (Equiv.refl (Fin n)) T t s p r h6 hp hbridge
  have hprod a : freq (Succ a) = prodP a := by
    rw [show prodP a = ∏ i : Fin (r+1), p a i from Finset.prod_range _]
    unfold Succ
    rw [block_product (fun x : ↥(remaining a) => x.val)]
    apply Finset.prod_congr rfl
    intro i _
    have hi : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp only [p,T,s,t,hi]
  have hbad a (ha : a ∈ D) : bad a ≤ b := by
    letI : Nonempty ↥(remaining a) := ⟨(hAn a ha).choose,(hAn a ha).choose_spec⟩
    have hh := block_duplicate_union (B := Fin (r+1))
      (Function.Embedding.subtype (fun x : Fin n => x ∈ remaining a))
      (tables L P) (gapStart L P u a) (fun i => u (i.val+1))
    simpa only [bad, Succ, K, b, Fintype.card_coe, Fintype.card_prod,
      Fintype.card_fin, remaining_card H a ha, Nat.mul_comm, Nat.cast_mul,
      Nat.cast_ofNat, Nat.add_assoc] using hh
  have hbadAvg : avg D bad ≤ b := by
    rw [← avg_const D hDN b]
    exact avg_mono D bad (fun _ => b) hbad
  have hdEq a (ha : a ∈ D) :
      freq (fun f : K → ↥(remaining a) => Function.Injective f) = d := by
    apply distinctness_by_size
    simpa only [Fintype.card_coe, Fintype.card_fin] using
      (show (remaining a).card = M from remaining_card H a ha)
  have hcond a (ha : a ∈ D) :
      freq (fun f : DistinctDraws K ↥(remaining a) => Succ a f.val) = q a := by
    letI : Nonempty ↥(remaining a) := ⟨(hAn a ha).choose,(hAn a ha).choose_spec⟩
    have hPos : 0 < Nat.card (DistinctDraws K ↥(remaining a)) := by
      by_contra! hz
      have hzero : Nat.card (DistinctDraws K ↥(remaining a)) = 0 := by omega
      have hfalse : freq (fun f : K → ↥(remaining a) => Function.Injective f) = 0 := by
        unfold freq
        rw [show Nat.card {f : K → ↥(remaining a) // Function.Injective f} = 0 from hzero]
        simp
      rw [hdEq a ha] at hfalse
      exact hd.ne' hfalse
    have hh : 0 < Nat.card (K → ↥(remaining a)) := Nat.card_pos
    change freq (fun f : {f : K → ↥(remaining a) // Function.Injective f} =>
      Succ a f.val) = q a
    rw [freq_condition (Succ a) Function.Injective hh hPos, hdEq a ha]
    have hPart := freq_partition (Succ a) Function.Injective
    rw [hprod a] at hPart
    have hNum : freq (fun f => Succ a f ∧ Function.Injective f) = prodP a-bad a := by
      change prodP a = _ + bad a at hPart
      linarith
    rw [hNum]
  have hqAvg : freq (fun π : Equiv.Perm (Fin n) =>
      ∀ i ≤ r+1, stateAt L π (P.t i) = u i) = avg D q := by
    rw [freq_eq_avg, uniform_exposure_avg H (Equiv.refl (Fin n))]
    -- Expose the outer average only; each conditional fiber average
    -- remains intact for the exact completion-law rewrite below.
    change (∑ a ∈ D, avg (fiber H a) (fun π : Equiv.Perm (Fin n) =>
      if ∀ i ≤ r+1, stateAt L π (P.t i) = u i then (1:ℝ) else 0)) / (D.card:ℝ) =
        (∑ a ∈ D, q a) / (D.card:ℝ)
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp (show a ∈ assignments H from ha)
    calc
      _ = avg (fiber H (expose H σ)) (fun π : Equiv.Perm (Fin n) =>
          @ite ℝ (∀ i ≤ r+1, stateAt L π (P.t i) = u i)
            (Classical.propDecidable _) 1 0) := by
        apply congrArg (avg (fiber H (expose H σ)))
        funext π
        by_cases hh : ∀ i ≤ r+1, stateAt L π (P.t i) = u i <;> simp [hh]
      _ = freq (fun τ : Completion (↑H : Set (Fin n)) σ =>
          ∀ i ≤ r+1, stateAt L τ.val (P.t i) = u i) :=
        fiber_freq H σ (fun π => ∀ i ≤ r+1, stateAt L π (P.t i) = u i)
      _ = freq (fun f : DistinctDraws K ↥(remaining (expose H σ)) =>
          Succ (expose H σ) f.val) := completion_freq_remaining L P u hu0 σ
      _ = _ := hcond _ ha
  refine ⟨hd,hdl,hd1,?_⟩
  change |freq (fun π : Equiv.Perm (Fin n) =>
      ∀ i ≤ r+1, stateAt L π (P.t i) = u i) - c| ≤ (e+b+c*(1-d))/d
  rw [hqAvg]
  exact averaged_conditioning D hDN prodP bad q d c e b hd hd1 (by positivity)
    (fun _ => freq_nonneg _) (fun _ => rfl) havg hbadAvg

#print axioms block_product
#print axioms jointHit_long
end
end FiniteGroupBirthday.Latin.LongGapEstimate
