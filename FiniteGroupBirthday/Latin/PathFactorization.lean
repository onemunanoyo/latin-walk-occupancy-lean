import FiniteGroupBirthday.Latin.Statement
import FiniteGroupBirthday.Latin.DuplicatePivots
import FiniteGroupBirthday.Latin.ExposureLaw

/-! Exact path-to-bridge factorization. A hidden position is either in a
four-slot bridge or strictly after the last observed positive time.
The latter positions are needed for the remaining-color reservoir even
though they never influence the observed event. -/

namespace FiniteGroupBirthday.Latin.PathFactorization

open FiniteGroupBirthday.Latin
open FiniteGroupBirthday.Latin.ConditionalReservoir

/-- Execute k transitions beginning at offset a, with the same totalization
as stateAt outside the permitted physical positions. -/
def segment {n : ℕ} (L : Schedule n) (c : Fin n → Fin n)
    (a : ℕ) (s : Fin n) : ℕ → Fin n
  | 0 => s
  | k+1 => if hk : a+k < n then
      (L.step ⟨a+k,hk⟩).row (segment L c a s k) (c ⟨a+k,hk⟩)
    else segment L c a s k

theorem segment_add {n : ℕ} (L : Schedule n) (c : Fin n → Fin n)
    (a k l : ℕ) (s : Fin n) :
    segment L c a s (k+l) =
      segment L c (a+k) (segment L c a s k) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have he : a+(k+l) = a+k+l := by omega
    -- Expose exactly one transition on each side, with the predecessor
    -- written as k+l so the induction hypothesis matches.
    change (if hk : a+(k+l) < n then
        (L.step ⟨a+(k+l),hk⟩).row (segment L c a s (k+l)) (c ⟨a+(k+l),hk⟩)
      else segment L c a s (k+l)) =
      (if hk : a+k+l < n then
        (L.step ⟨a+k+l,hk⟩).row (segment L c (a+k) (segment L c a s k) l)
          (c ⟨a+k+l,hk⟩)
      else segment L c (a+k) (segment L c a s k) l)
    simp only [ih, he]

theorem segment_zero {n : ℕ} (L : Schedule n) (π : Equiv.Perm (Fin n)) (k : ℕ) :
    segment L π 0 L.start k = stateAt L π k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [segment, stateAt, Nat.zero_add, ih]

theorem segment_stateAt {n : ℕ} (L : Schedule n) (π : Equiv.Perm (Fin n)) (a k : ℕ) :
    stateAt L π (a+k) = segment L π a (stateAt L π a) k := by
  rw [← segment_zero L π (a+k), segment_add, Nat.zero_add, segment_zero]

theorem segment_congr {n : ℕ} (L : Schedule n) (c d : Fin n → Fin n)
    (a k : ℕ) (s : Fin n)
    (h : ∀ j : Fin n, a ≤ j.val → j.val < a+k → c j = d j) :
    segment L c a s k = segment L d a s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hi := ih (fun j hj hja => h j hj (by omega))
    by_cases hk : a+k<n
    · have hc := h ⟨a+k,hk⟩ (by simp) (by simp)
      simp only [segment, dif_pos hk, hi, hc]
    · simp only [segment, dif_neg hk, hi]

/-- Actual observation times: time zero is the starting point, not an
observation; every positive gap is at least four. -/
structure SeparatedPlan (n r : ℕ) where
  t : ℕ → ℕ
  zero : t 0 = 0
  last_le : t r ≤ n
  gap : ∀ i < r, t i + 4 ≤ t (i+1)

namespace SeparatedPlan

variable {n r : ℕ} (P : SeparatedPlan n r)

theorem mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ r) : P.t i ≤ P.t j := by
  induction j generalizing i with
  | zero => have hi : i=0 := by omega
            rw [hi]
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h]
    · have h₁ : i≤j := by omega
      have h₂ : j<r := by omega
      have hh := P.gap j h₂
      exact (ih i h₁ (by omega)).trans (by omega)

theorem bounded (i : ℕ) (hi : i≤r) : P.t i ≤ n :=
  (P.mono i r hi le_rfl).trans P.last_le

def offset (i : Fin r) : ℕ := P.t (i.val+1)-4

theorem offset_add (i : Fin r) : P.offset i + 4 = P.t (i.val+1) := by
  have h := P.gap i.val i.isLt
  unfold offset
  omega

theorem gap_le (i : Fin r) : P.t i.val ≤ P.offset i := by
  have h := P.gap i.val i.isLt
  unfold offset
  omega

theorem slot_lt (i : Fin r) (j : Fin 4) : P.offset i + j.val < n := by
  have h₁ := P.offset_add i
  have hi := i.isLt
  have hj := j.isLt
  have h₂ := P.bounded (i.val+1) (by omega)
  omega

def slot (i : Fin r) (j : Fin 4) : Fin n :=
  ⟨P.offset i + j.val, P.slot_lt i j⟩

theorem slot_lt_end (i : Fin r) (j : Fin 4) : (P.slot i j).val < P.t (i.val+1) := by
  change P.offset i + j.val < P.t (i.val+1)
  have h := P.offset_add i
  have hj := j.isLt
  omega

theorem slot_lt_last (i : Fin r) (j : Fin 4) : (P.slot i j).val < P.t r :=
  (P.slot_lt_end i j).trans_le (P.mono (i.val+1) r (by omega) le_rfl)

theorem slots_order (i k : Fin r) (h : i.val < k.val) (j l : Fin 4) :
    (P.slot i j).val < (P.slot k l).val := by
  have h₁ := P.slot_lt_end i j
  have h₂ := P.mono (i.val+1) k.val (by omega) (by omega)
  have h₃ := P.gap_le k
  change _ < P.offset k + l.val
  omega

def slots : Fin r × Fin 4 ↪ Fin n where
  toFun b := P.slot b.1 b.2
  inj' := by
    intro x y he
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    change P.slot i j = P.slot k l at he
    have hv := congrArg Fin.val he
    have hik : i = k := by
      apply Fin.ext
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact (ne_of_lt (P.slots_order i k h j l)) hv
      · exact (ne_of_lt (P.slots_order k i h l j)) hv.symm
    subst k
    have hjl : j = l := by
      apply Fin.ext
      change P.offset i + j.val = P.offset i + l.val at hv
      omega
    subst l
    rfl

def suffixSlots : Fin (n-P.t r) ↪ Fin n where
  toFun j := ⟨P.t r+j.val, by have h := P.last_le; omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    apply Fin.ext
    change P.t r+i.val = P.t r+j.val at he
    omega

def blockPositions : Finset (Fin n) := Finset.univ.map P.slots
def suffixPositions : Finset (Fin n) := Finset.univ.map P.suffixSlots

/-- The complete hidden set, not just the sampled bridge positions. -/
def hidden : Finset (Fin n) := P.blockPositions ∪ P.suffixPositions

theorem slot_hidden (i : Fin r) (j : Fin 4) : P.slot i j ∈ P.hidden := by
  apply Finset.mem_union.mpr
  left
  exact Finset.mem_map.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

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

theorem suffix_hidden (x : Fin n) (h : P.t r ≤ x.val) : x ∈ P.hidden :=
  Finset.mem_union.mpr (Or.inr ((P.suffix_mem_iff x).2 h))

theorem hidden_card : P.hidden.card = 4*r+(n-P.t r) := by
  have hd : Disjoint P.blockPositions P.suffixPositions := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨i,j⟩,_,he⟩ := Finset.mem_map.mp hx
    change P.slot i j = x at he
    have hlt := P.slot_lt_last i j
    rw [he] at hlt
    exact (not_le_of_gt hlt) ((P.suffix_mem_iff x).1 hy)
  unfold hidden
  rw [Finset.card_union_of_disjoint hd]
  simp [blockPositions, suffixPositions, Fintype.card_prod, Nat.mul_comm]

def hiddenSlots : Fin r × Fin 4 ↪ (↑P.hidden : Set (Fin n)) where
  toFun b := ⟨P.slot b.1 b.2, P.slot_hidden b.1 b.2⟩
  inj' := by
    intro i j h
    exact P.slots.injective (congrArg Subtype.val h)

/-- The gap leading into bridge i lies entirely in the exposed positions. -/
theorem gap_visible (i : Fin r) (x : Fin n)
    (hx : P.t i.val ≤ x.val) (hy : x.val < P.offset i) :
    x ∉ P.hidden := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨⟨j,k⟩,_,he⟩ := Finset.mem_map.mp h
    change P.slot j k = x at he
    by_cases hj : j.val < i.val
    · have h₁ := P.slot_lt_end j k
      rw [he] at h₁
      have h₂ := P.mono (j.val+1) i.val (by omega) (by omega)
      omega
    · have h₁ := P.mono (i.val+1) (j.val+1) (by omega) (by omega)
      have h₂ := P.offset_add i
      have h₃ := P.offset_add j
      have h₄ := congrArg Fin.val he
      change P.offset j+k.val=x.val at h₄
      omega
  · have h₁ := (P.suffix_mem_iff x).1 h
    have h₂ := P.offset_add i
    have h₃ := P.mono (i.val+1) r (by omega) le_rfl
    omega

end SeparatedPlan

variable {n r : ℕ}

def tables (L : Schedule n) (P : SeparatedPlan n r) (i : Fin r) :
    Fin 4 → LatinStep (Fin n) (Fin n) :=
  fun j => L.step (P.slot i j)

def colors (π : Fin n → Fin n) (P : SeparatedPlan n r) (i : Fin r) :
    Fin 4 → Fin n := fun j => π (P.slot i j)

theorem segment_four (L : Schedule n) (π : Fin n → Fin n)
    (P : SeparatedPlan n r) (i : Fin r) (s : Fin n) :
    segment L π (P.offset i) s 4 =
      DuplicatePivots.run4 (tables L P i) s (colors π P i) := by
  have h0 : P.offset i+0<n := P.slot_lt i 0
  have h1 : P.offset i+1<n := P.slot_lt i 1
  have h2 : P.offset i+2<n := P.slot_lt i 2
  have h3 : P.offset i+3<n := P.slot_lt i 3
  have h0' : P.offset i<n := by simpa using h0
  simp [segment, DuplicatePivots.run4, tables, colors, SeparatedPlan.slot,
    LatinStep.col_eq_row, h0,h0',h1,h2,h3]

def gapStart (L : Schedule n) (P : SeparatedPlan n r) (u : ℕ → Fin n)
    (a : Fin n → Option (Fin n)) (i : Fin r) : Fin n :=
  segment L (fun x => (a x).getD L.start) (P.t i.val) (u i.val)
    (P.offset i-P.t i.val)

/-- Gap start is independent of all hidden colors; none of the fallback
default values are actually read in the gap. -/
theorem gapStart_eq (L : Schedule n) (P : SeparatedPlan n r) (u : ℕ → Fin n)
    (π : Equiv.Perm (Fin n)) (i : Fin r) :
    gapStart L P u (ExposureLaw.expose P.hidden π) i =
      segment L π (P.t i.val) (u i.val) (P.offset i-P.t i.val) := by
  unfold gapStart
  apply segment_congr
  intro j hj hk
  have h := P.gap_le i
  have hv := P.gap_visible i j hj (by omega)
  simp [ExposureLaw.expose,hv]

theorem stateAt_block (L : Schedule n) (P : SeparatedPlan n r) (u : ℕ → Fin n)
    (π : Equiv.Perm (Fin n)) (i : Fin r)
    (hu : stateAt L π (P.t i.val) = u i.val) :
    stateAt L π (P.t (i.val+1)) =
      DuplicatePivots.run4 (tables L P i)
        (gapStart L P u (ExposureLaw.expose P.hidden π) i) (colors π P i) := by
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
  calc
    _ = stateAt L π (P.offset i+4) := congrArg (stateAt L π) (P.offset_add i).symm
    _ = segment L π (P.offset i) (stateAt L π (P.offset i)) 4 :=
      segment_stateAt _ _ _ _
    _ = _ := by rw [hgap, segment_four]

theorem hits_iff_blocks (L : Schedule n) (P : SeparatedPlan n r)
    (u : ℕ → Fin n) (hu0 : u 0 = L.start) (π : Equiv.Perm (Fin n)) :
    (∀ i ≤ r, stateAt L π (P.t i) = u i) ↔
      ∀ i : Fin r, DuplicatePivots.run4 (tables L P i)
        (gapStart L P u (ExposureLaw.expose P.hidden π) i) (colors π P i) = u (i.val+1) := by
  constructor
  · intro h i
    rw [← stateAt_block L P u π i (h i.val (by omega))]
    exact h (i.val+1) (by omega)
  · intro h j hj
    induction j with
    | zero => rw [P.zero, hu0] <;> rfl
    | succ j ih =>
      let i : Fin r := ⟨j,by omega⟩
      exact (stateAt_block L P u π i (ih (by omega))).trans (h i)

/-- Identifies the actual prescribed-hit event on uniform completions
with the block event for uniformly distinct labelled hidden draws.
The suffix is retained in H but does not occur among the projected slots. -/
theorem completion_hits_eq_distinct_iid (L : Schedule n) (P : SeparatedPlan n r)
    (u : ℕ → Fin n) (hu0 : u 0 = L.start) (σ : Equiv.Perm (Fin n)) :
    freq (fun τ : Completion (↑P.hidden : Set (Fin n)) σ =>
      ∀ i ≤ r, stateAt L τ.val (P.t i) = u i) =
    freq (fun f : DistinctDraws (Fin r × Fin 4) (available (↑P.hidden : Set (Fin n)) σ) =>
      ∀ i : Fin r, DuplicatePivots.run4 (tables L P i)
        (gapStart L P u (ExposureLaw.expose P.hidden σ) i)
        (fun j => (f.val (i,j)).val) = u (i.val+1)) := by
  classical
  let E : (Fin r × Fin 4 ↪ available (↑P.hidden : Set (Fin n)) σ) → Prop :=
    fun f => ∀ i : Fin r, DuplicatePivots.run4 (tables L P i)
      (gapStart L P u (ExposureLaw.expose P.hidden σ) i)
      (fun j => (f (i,j)).val) = u (i.val+1)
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
    rw [hits_iff_blocks L P u hu0 τ.val, hExpose] <;> rfl
  rw [he, exposed_projection_eq_distinct_iid (↑P.hidden : Set (Fin n)) σ P.hiddenSlots E] <;> rfl

#print axioms segment_stateAt
#print axioms SeparatedPlan.hidden_card
#print axioms hits_iff_blocks
#print axioms completion_hits_eq_distinct_iid

end FiniteGroupBirthday.Latin.PathFactorization
