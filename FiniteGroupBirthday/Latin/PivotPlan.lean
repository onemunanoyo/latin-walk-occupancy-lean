import FiniteGroupBirthday.Latin.PathFactorization
import Mathlib.Data.Fintype.CardEmbedding
import FiniteGroupBirthday.Latin.LongGapBridge

/-! A one-pivot plan for arbitrary positive gaps, including short gaps.
The last physical step of each interval is hidden, together with the
unobserved suffix. Thus conditional on the exposed values, each prescribed
hit fixes exactly one candidate color (which may be unavailable or repeated).
The resulting event contains at most one distinct ordered pivot assignment. -/

namespace FiniteGroupBirthday.Latin.PivotPlan

open FiniteGroupBirthday.Latin
open FiniteGroupBirthday.Latin.ConditionalReservoir
open FiniteGroupBirthday.Latin.PathFactorization

structure Plan (n r : ℕ) where
  t : ℕ → ℕ
  zero : t 0 = 0
  last_le : t r ≤ n
  gap : ∀ i < r, t i + 1 ≤ t (i+1)

namespace Plan

variable {n r : ℕ} (P : Plan n r)

theorem mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ r) : P.t i ≤ P.t j := by
  induction j generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]
  | succ j ih =>
    by_cases h : i = j+1
    · rw [h]
    · have hh := P.gap j (by omega)
      exact (ih i (by omega) (by omega)).trans (by omega)

theorem bounded (i : ℕ) (hi : i ≤ r) : P.t i ≤ n :=
  (P.mono i r hi le_rfl).trans P.last_le

def offset (i : Fin r) : ℕ := P.t (i.val+1)-1

theorem offset_add (i : Fin r) : P.offset i + 1 = P.t (i.val+1) := by
  have h := P.gap i.val i.isLt
  unfold offset
  omega

theorem gap_le (i : Fin r) : P.t i.val ≤ P.offset i := by
  have h := P.gap i.val i.isLt
  unfold offset
  omega

theorem slot_lt (i : Fin r) : P.offset i < n := by
  have hi := i.isLt
  have h₁ := P.offset_add i
  have h₂ := P.bounded (i.val+1) (by omega)
  omega

def slot (i : Fin r) : Fin n := ⟨P.offset i, P.slot_lt i⟩

theorem slot_lt_end (i : Fin r) : (P.slot i).val < P.t (i.val+1) := by
  change P.offset i < _
  have h := P.offset_add i
  omega

theorem slot_lt_last (i : Fin r) : (P.slot i).val < P.t r :=
  (P.slot_lt_end i).trans_le (P.mono (i.val+1) r (by omega) le_rfl)

theorem slots_order (i j : Fin r) (h : i.val < j.val) :
    (P.slot i).val < (P.slot j).val := by
  have h₁ := P.slot_lt_end i
  have h₂ := P.mono (i.val+1) j.val (by omega) (by omega)
  have h₃ := P.gap_le j
  exact h₁.trans_le (h₂.trans h₃)

def slots : Fin r ↪ Fin n where
  toFun := P.slot
  inj' := by
    intro i j he
    have hv := congrArg Fin.val he
    change (P.slot i).val = (P.slot j).val at hv
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact (ne_of_lt (P.slots_order i j h)) hv
    · exact (ne_of_lt (P.slots_order j i h)) hv.symm

def suffixSlots : Fin (n-P.t r) ↪ Fin n where
  toFun j := ⟨P.t r+j.val, by have h := P.last_le; omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    apply Fin.ext
    change P.t r+i.val = P.t r+j.val at he
    omega

def pivotPositions : Finset (Fin n) := Finset.univ.map P.slots
def suffixPositions : Finset (Fin n) := Finset.univ.map P.suffixSlots
def hidden : Finset (Fin n) := P.pivotPositions ∪ P.suffixPositions

theorem slot_hidden (i : Fin r) : P.slot i ∈ P.hidden :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩))

theorem suffix_mem_iff (x : Fin n) :
    x ∈ P.suffixPositions ↔ P.t r ≤ x.val := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    have he := congrArg Fin.val hj
    change P.t r+j.val = x.val at he
    omega
  · intro h
    have hj : x.val-P.t r < n-P.t r := by omega
    exact Finset.mem_map.mpr ⟨⟨x.val-P.t r,hj⟩,Finset.mem_univ _,
      Fin.ext (by change P.t r+(x.val-P.t r)=x.val; omega)⟩

theorem hidden_card : P.hidden.card = r+(n-P.t r) := by
  have hd : Disjoint P.pivotPositions P.suffixPositions := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,he⟩ := Finset.mem_map.mp hx
    change P.slot i = x at he
    have hlt := P.slot_lt_last i
    rw [he] at hlt
    exact (not_le_of_gt hlt) ((P.suffix_mem_iff x).1 hy)
  unfold hidden
  rw [Finset.card_union_of_disjoint hd]
  simp [pivotPositions, suffixPositions]

def hiddenSlots : Fin r ↪ (↑P.hidden : Set (Fin n)) where
  toFun i := ⟨P.slot i, P.slot_hidden i⟩
  inj' := by
    intro i j h
    exact P.slots.injective (congrArg Subtype.val h)

/-- The gap preceding its final pivot contains no hidden slot. -/
theorem gap_visible (i : Fin r) (x : Fin n)
    (hx : P.t i.val ≤ x.val) (hy : x.val < P.offset i) : x ∉ P.hidden := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨j,_,he⟩ := Finset.mem_map.mp h
    change P.slot j = x at he
    by_cases hj : j.val < i.val
    · have h₁ := P.slot_lt_end j
      rw [he] at h₁
      have h₂ := P.mono (j.val+1) i.val (by omega) (by omega)
      omega
    · have h₁ := P.mono (i.val+1) (j.val+1) (by omega) (by omega)
      have h₂ := P.offset_add i
      have h₃ := P.offset_add j
      have h₄ := congrArg Fin.val he
      change P.offset j = x.val at h₄
      omega
  · have h₁ := (P.suffix_mem_iff x).1 h
    have h₂ := P.offset_add i
    have h₃ := P.mono (i.val+1) r (by omega) le_rfl
    omega

end Plan

variable {n r : ℕ}

def gapStart (L : Schedule n) (P : Plan n r) (u : ℕ → Fin n)
    (a : Fin n → Option (Fin n)) (i : Fin r) : Fin n :=
  segment L (fun x => (a x).getD L.start) (P.t i.val) (u i.val)
    (P.offset i-P.t i.val)

theorem gapStart_eq (L : Schedule n) (P : Plan n r) (u : ℕ → Fin n)
    (π : Equiv.Perm (Fin n)) (i : Fin r) :
    gapStart L P u (ExposureLaw.expose P.hidden π) i =
      segment L π (P.t i.val) (u i.val) (P.offset i-P.t i.val) := by
  unfold gapStart
  apply segment_congr
  intro j hj hk
  have h := P.gap_le i
  have hv := P.gap_visible i j hj (by omega)
  simp [ExposureLaw.expose,hv]

/-- Fixed exposed colors and the prescribed incoming state determine the
unique candidate pivot color via the inverse row of the last Latin table. -/
def required (L : Schedule n) (P : Plan n r) (u : ℕ → Fin n)
    (a : Fin n → Option (Fin n)) (i : Fin r) : Fin n :=
  ((L.step (P.slot i)).row (gapStart L P u a i)).symm (u (i.val+1))

theorem stateAt_pivot (L : Schedule n) (P : Plan n r) (u : ℕ → Fin n)
    (π : Equiv.Perm (Fin n)) (i : Fin r)
    (hu : stateAt L π (P.t i.val) = u i.val) :
    stateAt L π (P.t (i.val+1)) =
      (L.step (P.slot i)).row (gapStart L P u (ExposureLaw.expose P.hidden π) i)
        (π (P.slot i)) := by
  have he : P.t i.val + (P.offset i-P.t i.val) = P.offset i :=
    Nat.add_sub_of_le (P.gap_le i)
  have hgap : stateAt L π (P.offset i) =
      gapStart L P u (ExposureLaw.expose P.hidden π) i := by
    calc
      _ = stateAt L π (P.t i.val + (P.offset i-P.t i.val)) :=
        congrArg (stateAt L π) he.symm
      _ = segment L π (P.t i.val) (stateAt L π (P.t i.val))
          (P.offset i-P.t i.val) := segment_stateAt _ _ _ _
      _ = _ := by rw [hu, gapStart_eq]
  rw [← P.offset_add i, stateAt, dif_pos (P.slot_lt i), hgap] <;> rfl

theorem pivot_iff_required (L : Schedule n) (P : Plan n r) (u : ℕ → Fin n)
    (π : Equiv.Perm (Fin n)) (i : Fin r)
    (hu : stateAt L π (P.t i.val) = u i.val) :
    stateAt L π (P.t (i.val+1)) = u (i.val+1) ↔
      π (P.slot i) = required L P u (ExposureLaw.expose P.hidden π) i := by
  rw [stateAt_pivot L P u π i hu]
  unfold required
  constructor
  · intro h
    rw [← h, Equiv.symm_apply_apply]
  · intro h
    rw [h, Equiv.apply_symm_apply]

theorem hits_iff_pivots (L : Schedule n) (P : Plan n r)
    (u : ℕ → Fin n) (hu0 : u 0 = L.start) (π : Equiv.Perm (Fin n)) :
    (∀ i ≤ r, stateAt L π (P.t i) = u i) ↔
      ∀ i : Fin r, π (P.slot i) = required L P u (ExposureLaw.expose P.hidden π) i := by
  constructor
  · intro h i
    exact (pivot_iff_required L P u π i (h i.val (by omega))).1 (h (i.val+1) (by omega))
  · intro h j hj
    induction j with
    | zero => rw [P.zero, hu0] <;> rfl
    | succ j ih =>
      let i : Fin r := ⟨j,by omega⟩
      exact (pivot_iff_required L P u π i (ih (by omega))).2 (h i)

theorem completion_hits_eq_distinct_iid (L : Schedule n) (P : Plan n r)
    (u : ℕ → Fin n) (hu0 : u 0 = L.start) (σ : Equiv.Perm (Fin n)) :
    freq (fun τ : Completion (↑P.hidden : Set (Fin n)) σ =>
      ∀ i ≤ r, stateAt L τ.val (P.t i) = u i) =
    freq (fun f : DistinctDraws (Fin r) (available (↑P.hidden : Set (Fin n)) σ) =>
      ∀ i : Fin r, (f.val i).val =
        required L P u (ExposureLaw.expose P.hidden σ) i) := by
  classical
  let E : (Fin r ↪ available (↑P.hidden : Set (Fin n)) σ) → Prop :=
    fun f => ∀ i : Fin r, (f i).val =
      required L P u (ExposureLaw.expose P.hidden σ) i
  have he : (fun τ : Completion (↑P.hidden : Set (Fin n)) σ =>
      ∀ i ≤ r, stateAt L τ.val (P.t i) = u i) =
      (fun τ : Completion (↑P.hidden : Set (Fin n)) σ =>
        E (project P.hiddenSlots (restrictHidden (↑P.hidden : Set (Fin n)) σ τ))) := by
    funext τ
    apply propext
    have hExpose : ExposureLaw.expose P.hidden τ.val = ExposureLaw.expose P.hidden σ := by
      funext x
      by_cases hx : x ∈ P.hidden
      · simp [ExposureLaw.expose,hx]
      · simp [ExposureLaw.expose,hx,τ.property x hx]
    rw [hits_iff_pivots L P u hu0 τ.val, hExpose] <;> rfl
  rw [he, exposed_projection_eq_distinct_iid (↑P.hidden : Set (Fin n)) σ P.hiddenSlots E] <;> rfl

/-- At most one injection can realize the prescribed pivot colors. If
the colors are unavailable or not distinct the probability is zero. -/
theorem completion_hits_falling_bound (L : Schedule n) (P : Plan n r)
    (u : ℕ → Fin n) (hu0 : u 0 = L.start) (σ : Equiv.Perm (Fin n)) :
    freq (fun τ : Completion (↑P.hidden : Set (Fin n)) σ =>
      ∀ i ≤ r, stateAt L τ.val (P.t i) = u i) ≤
        1 / (((r+(n-P.t r)).descFactorial r : ℕ) : ℝ) := by
  classical
  rw [completion_hits_eq_distinct_iid L P u hu0 σ]
  let A := available (↑P.hidden : Set (Fin n)) σ
  let E := fun f : DistinctDraws (Fin r) A =>
    ∀ i : Fin r, (f.val i).val = required L P u (ExposureLaw.expose P.hidden σ) i
  have hnum : Nat.card {f // E f} ≤ 1 := by
    -- A successful draw is determined pointwise, so it injects into Unit.
    let forget : {f // E f} → Unit := fun _ => ()
    have hinj : Function.Injective forget := by
      intro f g _
      apply Subtype.ext
      apply Subtype.ext
      funext i
      apply Subtype.ext
      exact (f.property i).trans (g.property i).symm
    calc
      Nat.card {f // E f} ≤ Nat.card Unit := Nat.card_le_card_of_injective forget hinj
      _ = 1 := by simp [Nat.card_eq_fintype_card]
  let e : (↑P.hidden : Set (Fin n)) ≃ A :=
    σ.subtypeEquiv (fun i => by simp [A,available])
  have hA : Fintype.card A = P.hidden.card := by
    calc
      Fintype.card A = Nat.card A := Nat.card_eq_fintype_card.symm
      _ = Nat.card ↥P.hidden := Nat.card_congr e.symm
      _ = P.hidden.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hden : Nat.card (DistinctDraws (Fin r) A) =
      (r+(n-P.t r)).descFactorial r := by
    rw [Nat.card_congr (drawsEquivEmbedding (Fin r) A), Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq, Fintype.card_fin, hA, P.hidden_card]
  change (Nat.card {f // E f} : ℝ) / (Nat.card (DistinctDraws (Fin r) A) : ℝ) ≤ _
  rw [hden]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)

/-- Uniform over exposures and all positive observation gaps; the suffix
provides at least n-t_r+1 choices in every factor of the denominator. -/
theorem completion_hits_bound (L : Schedule n) (P : Plan n r)
    (u : ℕ → Fin n) (hu0 : u 0 = L.start) (σ : Equiv.Perm (Fin n)) :
    freq (fun τ : Completion (↑P.hidden : Set (Fin n)) σ =>
      ∀ i ≤ r, stateAt L τ.val (P.t i) = u i) ≤ 1 / ((n-P.t r+1 : ℕ):ℝ)^r := by
  have h := completion_hits_falling_bound L P u hu0 σ
  have hd := Nat.pow_sub_le_descFactorial (r+(n-P.t r)) r
  have he : r+(n-P.t r)+1-r = n-P.t r+1 := by omega
  rw [he] at hd
  have hreal : ((n-P.t r+1 : ℕ):ℝ)^r ≤
      (((r+(n-P.t r)).descFactorial r : ℕ):ℝ) := by exact_mod_cast hd
  have hp : 0 < ((n-P.t r+1 : ℕ):ℝ)^r := by positivity
  exact h.trans (one_div_le_one_div_of_le hp hreal)

/-- The conditional bound also holds under a uniformly random full ordering.
Every actual exposure has the same number of completions, so no
independence between the short intervals is used. -/
theorem hits_bound (L : Schedule n) (P : Plan n r)
    (u : ℕ → Fin n) (hu0 : u 0 = L.start) :
    freq (fun π : Equiv.Perm (Fin n) => ∀ i ≤ r, stateAt L π (P.t i) = u i) ≤
      1 / ((n-P.t r+1 : ℕ):ℝ)^r := by
  classical
  let Q := fun π : Equiv.Perm (Fin n) => ∀ i ≤ r, stateAt L π (P.t i) = u i
  let σ₀ : Equiv.Perm (Fin n) := Equiv.refl _
  have hA : (ExposureLaw.assignments P.hidden).Nonempty :=
    ⟨ExposureLaw.expose P.hidden σ₀, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  change freq Q ≤ _
  rw [@JointHitReduction.freq_eq_avg _ _ Q (fun π => Classical.propDecidable (Q π)),
    LongGapBridge.uniform_exposure_avg P.hidden σ₀]
  calc
    _ ≤ BridgeStats.avg (ExposureLaw.assignments P.hidden)
          (fun _ => 1 / ((n-P.t r+1 : ℕ):ℝ)^r) := by
      apply BridgeStats.avg_mono
      intro a ha
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp
        (show a ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).image
          (ExposureLaw.expose P.hidden) from ha)
      exact (LongGapBridge.fiber_freq P.hidden σ Q).le.trans
        (completion_hits_bound L P u hu0 σ)
    _ = _ := BridgeStats.avg_const _ hA _

/-- Scale for short-tuple contributions when all observations are at
times at most m. At fixed interior density m/n<1 this is bounded uniformly
for each fixed moment order r. -/
theorem hits_scaled_bound (L : Schedule n) (P : Plan n r)
    (u : ℕ → Fin n) (hu0 : u 0 = L.start) (m : ℕ) (hm : P.t r ≤ m) :
    (n:ℝ)^r * freq (fun π : Equiv.Perm (Fin n) =>
      ∀ i ≤ r, stateAt L π (P.t i) = u i) ≤
      ((n:ℝ)/((n-m+1:ℕ):ℝ))^r := by
  have hden : ((n-m+1:ℕ):ℝ) ≤ ((n-P.t r+1:ℕ):ℝ) := by
    exact_mod_cast (show n-m+1 ≤ n-P.t r+1 by omega)
  have hpow : ((n-m+1:ℕ):ℝ)^r ≤ ((n-P.t r+1:ℕ):ℝ)^r := by
    gcongr
  have hp : 0 < ((n-m+1:ℕ):ℝ)^r := by positivity
  have h := (hits_bound L P u hu0).trans (one_div_le_one_div_of_le hp hpow)
  calc
    _ ≤ (n:ℝ)^r * (1 / ((n-m+1:ℕ):ℝ)^r) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [div_pow]; ring

#print axioms hits_bound
#print axioms hits_scaled_bound

#print axioms Plan.hidden_card
#print axioms hits_iff_pivots
#print axioms completion_hits_eq_distinct_iid
#print axioms completion_hits_falling_bound
#print axioms completion_hits_bound

end FiniteGroupBirthday.Latin.PivotPlan
