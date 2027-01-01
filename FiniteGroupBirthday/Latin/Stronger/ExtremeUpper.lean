import FiniteGroupBirthday.Latin.JointHitReduction
import FiniteGroupBirthday.Latin.Statement

/-! # Reversing a Latin walk

In the reversed walk the starting point is the *random* forward endpoint.
The counting argument takes a union over all deterministic reverse starts:
no conditional uniformity of the reversed ordering given its start is used.
-/

namespace FiniteGroupBirthday.Latin.ExtremeUpper

open ConditionalReservoir

variable {S C : Type*} {n : ℕ}

/-- The transition table acting backwards. Its columns are inverse columns;
    the inverse of its row at x maps s to the unique color sending s to x. -/
def backwardStep (T : LatinStep S C) : LatinStep S C where
  row x := {
    toFun := fun c => (T.col c).symm x
    invFun := fun s => (T.row s).symm x
    left_inv := by
      intro c
      apply (T.row ((T.col c).symm x)).injective
      rw [Equiv.apply_symm_apply, ← T.col_eq_row, Equiv.apply_symm_apply]
    right_inv := by
      intro s
      apply (T.col ((T.row s).symm x)).injective
      rw [Equiv.apply_symm_apply, T.col_eq_row, Equiv.apply_symm_apply] }
  col c := (T.col c).symm
  col_eq_row _ _ := rfl

def reflected (i : Fin n) : Fin n := ⟨n-1-i.val, by have := i.isLt; omega⟩

@[simp] theorem reflected_twice (i : Fin n) : reflected (reflected i) = i := by
  apply Fin.ext
  change n-1-(n-1-i.val) = i.val
  have := i.isLt
  omega

def reflectedPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := reflected
  invFun := reflected
  left_inv := reflected_twice
  right_inv := reflected_twice

/-- Starting point x is supplied separately from the color ordering. -/
def backwardSchedule (L : Schedule n) (x : Fin n) : Schedule n where
  start := x
  step i := backwardStep (L.step (reflected i))

def backwardOrder (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (reflectedPerm n).trans π

def backwardOrders (n : ℕ) : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun := backwardOrder
  invFun := backwardOrder
  left_inv := by
    intro π
    apply Equiv.ext
    intro i
    change π (reflected (reflected i)) = π i
    rw [reflected_twice]
  right_inv := by
    intro π
    apply Equiv.ext
    intro i
    change π (reflected (reflected i)) = π i
    rw [reflected_twice]

/-- Deterministic identity for each individual ordering, before taking
    probabilities. At reverse time k the forward time is n-k. -/
theorem state_backward (L : Schedule n) (π : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k ≤ n) :
    stateAt (backwardSchedule L (stateAt L π n)) (backwardOrder π) k =
      stateAt L π (n-k) := by
  induction k with
  | zero => simp [stateAt, backwardSchedule]
  | succ k ih =>
    have h : k < n := by omega
    let i : Fin n := ⟨k,h⟩
    let j := reflected i
    have hj : j.val = n-(k+1) := by change n-1-k = n-(k+1); omega
    have hj' : j.val+1 = n-k := by omega
    have hf : stateAt L π (n-k) =
        (L.step j).col (π j) (stateAt L π (n-(k+1))) := by
      calc
        _ = stateAt L π (j.val+1) := congrArg (stateAt L π) hj'.symm
        _ = (L.step j).row (stateAt L π j.val) (π j) := by
          rw [stateAt, dif_pos j.isLt]
        _ = _ := by rw [← (L.step j).col_eq_row, hj]
    rw [stateAt, dif_pos h]
    change ((L.step j).col (π j)).symm
      (stateAt (backwardSchedule L (stateAt L π n)) (backwardOrder π) k) = _
    rw [ih h.le, hf, Equiv.symm_apply_apply]

def mark (x v : Fin n) : ℕ := if x = v then 1 else 0

theorem visits_succ (L : Schedule n) (π : Equiv.Perm (Fin n)) (k : ℕ) (v : Fin n) :
    visitCount L π (k+1) v = visitCount L π k v + mark (stateAt L π (k+1)) v := by
  classical
  by_cases h : stateAt L π (k+1) = v <;>
    simp [visitCount, Finset.range_add_one, Finset.filter_insert, mark, h,
      Finset.mem_filter, Nat.add_comm]

/-- Exact endpoint correction, rather than an estimate that counts the
    terminal state twice or silently drops the first reversed position. -/
theorem split_count (L : Schedule n) (π : Equiv.Perm (Fin n)) (v : Fin n)
    (r : ℕ) (hr : r ≤ n) :
    visitCount L π n v + mark (stateAt L π (n-r)) v =
      visitCount L π (n-r) v +
        visitCount (backwardSchedule L (stateAt L π n)) (backwardOrder π) r v +
          mark (stateAt L π n) v := by
  induction r with
  | zero => simp [visitCount]
  | succ r ih =>
    have hr' : r < n := by omega
    have ih' := ih hr'.le
    let t := n-(r+1)
    have ht : t+1 = n-r := by dsimp [t]; omega
    have hforward := visits_succ L π t v
    rw [ht] at hforward
    have hreverse := visits_succ (backwardSchedule L (stateAt L π n)) (backwardOrder π) r v
    rw [state_backward L π (r+1) hr] at hreverse
    change visitCount L π n v + mark (stateAt L π t) v = _
    change visitCount (backwardSchedule L (stateAt L π n)) (backwardOrder π) (r+1) v =
      visitCount (backwardSchedule L (stateAt L π n)) (backwardOrder π) r v +
        mark (stateAt L π t) v at hreverse
    change _ = visitCount L π t v + _ + _
    omega

theorem split_bad_event (L : Schedule n) (π : Equiv.Perm (Fin n))
    (r b ℓ : ℕ) (hr : r ≤ n)
    (hbad : ∃ v, b+ℓ+1 < visitCount L π n v) :
    (∃ v, b < visitCount L π (n-r) v) ∨
      ∃ x v, ℓ < visitCount (backwardSchedule L x) (backwardOrder π) r v := by
  obtain ⟨v,hv⟩ := hbad
  by_cases hb : b < visitCount L π (n-r) v
  · exact Or.inl ⟨v,hb⟩
  · refine Or.inr ⟨stateAt L π n,v,?_⟩
    have he := split_count L π v r hr
    have hp : mark (stateAt L π n) v ≤ 1 := by
      unfold mark
      split <;> omega
    omega

/-- A finite unconditional union bound: one forward term per target and one
    reverse term per deterministic (start,target) pair. -/
theorem split_bad_frequency (L : Schedule n) (r b ℓ : ℕ) (hr : r ≤ n) :
    freq (fun π : Equiv.Perm (Fin n) => ∃ v, b+ℓ+1 < visitCount L π n v) ≤
      (∑ v : Fin n, freq (fun π : Equiv.Perm (Fin n) => b < visitCount L π (n-r) v)) +
      ∑ xv : Fin n × Fin n, freq (fun π : Equiv.Perm (Fin n) =>
        ℓ < visitCount (backwardSchedule L xv.1) π r xv.2) := by
  classical
  let Q : (Fin n ⊕ (Fin n × Fin n)) → Equiv.Perm (Fin n) → Prop
    | .inl v, π => b < visitCount L π (n-r) v
    | .inr (x,v), π => ℓ < visitCount (backwardSchedule L x) (backwardOrder π) r v
  have hu := JointHitReduction.freq_union_bound
    (fun π : Equiv.Perm (Fin n) => ∃ v, b+ℓ+1 < visitCount L π n v) Q (by
      intro π h
      rcases split_bad_event L π r b ℓ hr h with ⟨v,hv⟩ | ⟨x,v,hv⟩
      · exact ⟨.inl v,hv⟩
      · exact ⟨.inr (x,v),hv⟩)
  refine hu.trans_eq ?_
  rw [Fintype.sum_sum_type]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨x,v⟩ _
  exact freq_equiv (backwardOrders n) (fun π => ℓ < visitCount (backwardSchedule L x) π r v)

/-- This is the target, not a theorem proved by the finite reductions above. -/
def UpperClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 2 < N ∧
    ∀ n ≥ N, ∀ L : Schedule n,
      freq (fun π : Equiv.Perm (Fin n) => ∃ v : Fin n,
        (1+ε) * (Real.log n / Real.log (Real.log n)) < (visitCount L π n v : ℝ)) ≤ δ

#print axioms state_backward
#print axioms split_count
#print axioms split_bad_frequency

end FiniteGroupBirthday.Latin.ExtremeUpper
