import FiniteGroupBirthday.Latin.SeparatedTimes
import FiniteGroupBirthday.Latin.PathFactorization
import FiniteGroupBirthday.Latin.PivotPlan
import FiniteGroupBirthday.Latin.SiteMomentReduction
import Mathlib.Data.Finset.Sort

/-! Sort a numbered injective allocation without forgetting which target belongs
to which slot. Allocations are numbered by zero-based slots; observations are
at positive times (slot + 1), with the initial state at time zero. -/

namespace FiniteGroupBirthday.Latin.SortedObservation
open SeparatedTimes

noncomputable section

variable {r m n : ℕ}

def positions (e : Alloc r m) : Finset (Fin m) := Finset.univ.map e

theorem positions_card (e : Alloc r m) : (positions e).card = r := by
  simp [positions]

/-- The original slot labels, viewed as an enumeration of the image. -/
def originalEquiv (e : Alloc r m) : Fin r ≃ ↥(positions e) := by
  classical
  let f (i : Fin r) : ↥(positions e) :=
    ⟨e i, by unfold positions; exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j h
    exact e.injective (congrArg Subtype.val h)
  · intro x
    have hx : x.val ∈ Finset.univ.map e := x.property
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
    exact ⟨i, Subtype.ext hi⟩

/-- Increasing slots, and their corresponding permutation of original labels. -/
def sorted (e : Alloc r m) : Fin r ↪o Fin m :=
  (positions e).orderEmbOfFin (positions_card e)

def labelPerm (e : Alloc r m) : Fin r ≃ Fin r :=
  ((positions e).orderIsoOfFin (positions_card e)).toEquiv.trans (originalEquiv e).symm

theorem sorted_eq (e : Alloc r m) (i : Fin r) :
    sorted e i = e (labelPerm e i) := by
  have h := (originalEquiv e).apply_symm_apply
    ((positions e).orderIsoOfFin (positions_card e) i)
  exact (congrArg Subtype.val h).symm

def times (e : Alloc r m) : ℕ → ℕ
  | 0 => 0
  | i+1 => if h : i < r then (sorted e ⟨i,h⟩).val+1 else 0

def targets {S : Type*} (e : Alloc r m) (v : Fin r → S) (start : S) : ℕ → S
  | 0 => start
  | i+1 => if h : i < r then v (labelPerm e ⟨i,h⟩) else start

@[simp] theorem times_zero (e : Alloc r m) : times e 0 = 0 := rfl

@[simp] theorem times_succ (e : Alloc r m) (i : Fin r) :
    times e (i.val+1) = (sorted e i).val+1 := by
  simp [times, i.isLt]

@[simp] theorem targets_zero {S : Type*} (e : Alloc r m) (v : Fin r → S) (start : S) :
    targets e v start 0 = start := rfl

@[simp] theorem targets_succ {S : Type*} (e : Alloc r m) (v : Fin r → S)
    (start : S) (i : Fin r) :
    targets e v start (i.val+1) = v (labelPerm e i) := by
  simp [targets, i.isLt]

theorem times_bounded (e : Alloc r m) (j : ℕ) (hj : j ≤ r) : times e j ≤ m := by
  cases j with
  | zero => simp
  | succ j =>
    let i : Fin r := ⟨j, by omega⟩
    have h := (sorted e i).isLt
    change times e (i.val+1) ≤ m
    rw [times_succ]
    omega

theorem times_last_le (e : Alloc r m) (hmn : m ≤ n) : times e r ≤ n :=
  (times_bounded e r le_rfl).trans hmn

theorem times_gap_one (e : Alloc r m) (j : ℕ) (hj : j < r) :
    times e j + 1 ≤ times e (j+1) := by
  cases j with
  | zero =>
    let i : Fin r := ⟨0,hj⟩
    change times e 0 + 1 ≤ times e (i.val+1)
    rw [times_zero, times_succ]
    omega
  | succ j =>
    let i : Fin r := ⟨j,by omega⟩
    let k : Fin r := ⟨j+1,hj⟩
    have hik : i < k := by change j < j+1; omega
    have h := (sorted e).strictMono hik
    change (sorted e i).val < (sorted e k).val at h
    change times e (i.val+1) + 1 ≤ times e (k.val+1)
    rw [times_succ, times_succ]
    omega

theorem times_mono (e : Alloc r m) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ r) :
    times e i ≤ times e j := by
  induction j generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · have hl := ih i (by omega) (by omega)
      have hg := times_gap_one e j (by omega)
      omega

/-- No early slot and no nearby pair imply a length-four initial gap
and length-four consecutive gaps. -/
theorem times_gap_four (e : Alloc r m) (hLong : ¬ Short e) (j : ℕ) (hj : j < r) :
    times e j + 4 ≤ times e (j+1) := by
  cases j with
  | zero =>
    let i : Fin r := ⟨0,hj⟩
    have h : 3 ≤ (e (labelPerm e i)).val := by
      by_contra! hlt
      exact hLong (Or.inl ⟨labelPerm e i,hlt⟩)
    change times e 0 + 4 ≤ times e (i.val+1)
    rw [times_zero, times_succ, sorted_eq]
    omega
  | succ j =>
    let i : Fin r := ⟨j,by omega⟩
    let k : Fin r := ⟨j+1,hj⟩
    have hik : i < k := by change j < j+1; omega
    have hlt := (sorted e).strictMono hik
    change (sorted e i).val < (sorted e k).val at hlt
    rw [sorted_eq, sorted_eq] at hlt
    have h : (e (labelPerm e i)).val + 4 ≤ (e (labelPerm e k)).val := by
      by_contra! hnear
      exact hLong (Or.inr ⟨labelPerm e i,labelPerm e k,
        fun he => (ne_of_lt hik) ((labelPerm e).injective he), hlt.le, hnear⟩)
    change times e (i.val+1) + 4 ≤ times e (k.val+1)
    rw [times_succ, times_succ, sorted_eq, sorted_eq]
    omega

/-- The short-spacing test is exactly the negation of the initial and
consecutive length-four gap constraints. It includes the empty allocation. -/
theorem not_short_iff (e : Alloc r m) :
    (¬ Short e) ↔ ∀ j < r, times e j + 4 ≤ times e (j+1) := by
  constructor
  · exact times_gap_four e
  · intro hgap h
    rcases h with ⟨i,hi⟩ | ⟨i,j,hne,hle,hnear⟩
    · obtain ⟨k,rfl⟩ := (labelPerm e).surjective i
      rw [← sorted_eq e k] at hi
      have h₁ := hgap 0 (by have := k.isLt; omega)
      have h₂ := times_mono e 1 (k.val+1) (by omega) (by have := k.isLt; omega)
      have h₃ := times_succ e k
      -- Normalize the literal initial time before comparing the two gaps.
      change 4 ≤ times e 1 at h₁
      exact (by omega : False)
    · obtain ⟨k,rfl⟩ := (labelPerm e).surjective i
      obtain ⟨l,rfl⟩ := (labelPerm e).surjective j
      rw [← sorted_eq e k, ← sorted_eq e l] at hle hnear
      have hkl : k < l := by
        by_contra! h
        have hlk : l < k := lt_of_le_of_ne h (fun he => hne (congrArg (labelPerm e) he.symm))
        have hb := (sorted e).strictMono hlk
        change (sorted e l).val < (sorted e k).val at hb
        omega
      have hkl' : k.val < l.val := hkl
      have hstep := hgap (k.val+1) (by have := l.isLt; omega)
      have hmono := times_mono e (k.val+1+1) (l.val+1) (by omega) (by have := l.isLt; omega)
      have hk := times_succ e k
      have hl := times_succ e l
      omega

def separatedPlan (e : Alloc r m) (hmn : m ≤ n) (hLong : ¬ Short e) :
    PathFactorization.SeparatedPlan n r where
  t := times e
  zero := times_zero e
  last_le := times_last_le e hmn
  gap := times_gap_four e hLong

/-- Every injective allocation, including a short one, defines a valid
single-pivot plan. -/
def pivotPlan (e : Alloc r m) (hmn : m ≤ n) : PivotPlan.Plan n r where
  t := times e
  zero := times_zero e
  last_le := times_last_le e hmn
  gap := times_gap_one e

/-- Reindex the *targets* together with observation times. No independence or
distinctness of targets is required. At zero the initial state is prescribed. -/
theorem hits_iff {S : Type*} (e : Alloc r m) (v : Fin r → S)
    (state : ℕ → S) (start : S) (hstart : state 0 = start) :
    (∀ i : Fin r, state ((e i).val+1) = v i) ↔
    ∀ j ≤ r, state (times e j) = targets e v start j := by
  constructor
  · intro h j hj
    cases j with
    | zero => simpa only [times_zero, targets_zero] using hstart
    | succ j =>
      let i : Fin r := ⟨j, by omega⟩
      change state (times e (i.val+1)) = targets e v start (i.val+1)
      rw [times_succ, targets_succ, sorted_eq]
      exact h (labelPerm e i)
  · intro h i
    obtain ⟨k,rfl⟩ := (labelPerm e).surjective i
    have hk := h (k.val+1) (by have := k.isLt; omega)
    rwa [times_succ, targets_succ, sorted_eq] at hk

theorem schedule_hits_iff (L : Schedule n) (π : Equiv.Perm (Fin n))
    (e : Alloc r m) (v : Fin r → Fin n) :
    (∀ i : Fin r, stateAt L π ((e i).val+1) = v i) ↔
    ∀ j ≤ r, stateAt L π (times e j) = targets e v L.start j :=
  hits_iff e v (stateAt L π) L.start rfl

/-- Convert the actual labelled allocation event from the ordered moment
to the sorted-time event, keeping the targets attached to their slots. -/
theorem schedule_reindexed_hits_iff {I : Type*} [Fintype I] {a : I → ℕ}
    (L : Schedule n) (π : Equiv.Perm (Fin n)) (v : I → Fin n)
    (num : Fin r ≃ Slots a) (e : Alloc r m) :
    (∀ z : Slots a, stateAt L π (((SiteMomentReduction.reindex num e) z).val+1) = v z.1) ↔
    ∀ j ≤ r, stateAt L π (times e j) = targets e (fun i => v (num i).1) L.start j := by
  rw [← schedule_hits_iff L π e (fun i => v (num i).1)]
  constructor
  · intro h i
    simpa [SiteMomentReduction.reindex] using h (num i)
  · intro h z
    obtain ⟨i,rfl⟩ := num.surjective z
    simpa [SiteMomentReduction.reindex] using h i

#print axioms schedule_reindexed_hits_iff
#print axioms sorted_eq
#print axioms not_short_iff
#print axioms schedule_hits_iff

end
end FiniteGroupBirthday.Latin.SortedObservation
