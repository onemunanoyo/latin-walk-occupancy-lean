import FiniteGroupBirthday.Latin.MainTheorem

/-! # Deterministic time bins

Time index `t : Fin m` refers to positive visit `t.val + 1`. The assignment
of bins is fixed before sampling the permutation. No independence of visits,
bins or marked states is assumed. -/

open Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.FiniteBins
noncomputable section
open Classical SeparatedTimes SiteMomentReduction UniformMomentBridge

/-- The actual count at a site in one of the bins of the prefix. -/
def visits {n m d : ℕ} (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin m → Fin d) (s : Fin n) (j : Fin d) : ℕ :=
  hitCard (fun (q : Equiv.Perm (Fin n)) (i : Fin d) (t : Fin m) =>
    bin t = i ∧ stateAt L q (t.val + 1) = s) π j

/-- Proportion of the full n steps allocated to a bin, even on a prefix. -/
def rate {m d : ℕ} (n : ℕ) (bin : Fin m → Fin d) (j : Fin d) : ℝ :=
  ((univ.filter (fun t => bin t = j)).card : ℝ) / n

def cell {n m d : ℕ} (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin m → Fin d) (x : Fin d → ℕ) : ℝ :=
  Empirical.avg (fun s : Fin n => if visits L π bin s = x then 1 else 0)

def productMass {m d : ℕ} (n : ℕ) (bin : Fin m → Fin d) (x : Fin d → ℕ) : ℝ :=
  ∏ j, poissonMass (rate n bin j) (x j)

/-- Positive mass excess on the empirical support box [0,m]^d. -/
def binTV {n m d : ℕ} (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin m → Fin d) : ℝ :=
  ∑ x : Fin d → Fin (m+1), max
    (cell L π bin (fun j => (x j).val) - productMass n bin (fun j => (x j).val)) 0

/-- Main stronger contract. N may depend on d, ε, but not on the bin sizes,
the assignment, the schedule, or the starting state. This declaration is a
definition, not a proof of the contract. -/
def Claim : Prop :=
  ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
    ∀ n : ℕ, N ≤ n → ∀ (L : Schedule n) (bin : Fin n → Fin d),
      Empirical.avg (fun π => binTV L π bin) ≤ ε

section Expansion
variable {I : Type*} [Fintype I] {n m d R : ℕ}

/-- The deterministic incidence mask on numbered time assignments. -/
def Fits (bin : Fin m → Fin d) {a : I × Fin d → ℕ}
    (num : Fin R ≃ Slots a) (e : Alloc R m) : Prop :=
  ∀ k, bin (e k) = (num k).1.2

set_option maxHeartbeats 1000000 in
/-- The probability of a binned slot event is exactly the actual joint hit
probability on a compatible allocation and zero on an incompatible one. -/
theorem orderedProb_bin (L : Schedule n) (bin : Fin m → Fin d)
    (v : I ↪ Fin n) (a : I × Fin d → ℕ) (num : Fin R ≃ Slots a)
    (e : Alloc R m) :
    orderedProb (fun (π : Equiv.Perm (Fin n)) (i : I × Fin d) (t : Fin m) =>
        bin t = i.2 ∧ stateAt L π (t.val+1) = v i.1) (reindex num e) =
      if Fits bin num e then jointHitProb L e (fun k => v (num k).1.1) else 0 := by
  classical
  have hindex (k : Fin R) : reindex num e (num k) = e k := by
    simp [reindex]
  by_cases hf : Fits bin num e
  · rw [if_pos hf]
    unfold orderedProb jointHitProb
    apply congrArg (fun s : Finset (Equiv.Perm (Fin n)) =>
      (s.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ))
    apply Finset.ext
    intro π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h k
      have hk := (h (num k)).2
      rw [hindex] at hk
      exact hk
    · intro h z
      obtain ⟨k,rfl⟩ := num.surjective z
      rw [hindex]
      exact ⟨hf k, h k⟩
  · rw [if_neg hf]
    unfold orderedProb
    calc
      _ = ((∅ : Finset (Equiv.Perm (Fin n))).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        apply congrArg (fun s : Finset (Equiv.Perm (Fin n)) =>
          (s.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ))
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro π h
        apply hf
        intro k
        -- Rewrite membership using the decision instance of the actual event.
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        have hk := (h (num k)).1
        rw [hindex] at hk
        exact hk
      _ = 0 := by simp

/-- Exact mixed binomial moment for any number of distinct marked sites and
bins, including empty bins and arbitrary interleaved sets of times. -/
theorem binned_ordered_moment (L : Schedule n) (bin : Fin m → Fin d)
    (v : I ↪ Fin n) (a : I × Fin d → ℕ) (num : Fin R ≃ Slots a) :
    (∑ π : Equiv.Perm (Fin n), ∏ i : I × Fin d,
      ((visits L π bin (v i.1) i.2).choose (a i) : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
    (∑ e : Alloc R m, if Fits bin num e then
      jointHitProb L e (fun k => v (num k).1.1) else 0) /
        (∏ i : I × Fin d, ((a i).factorial : ℝ)) := by
  classical
  let hit := fun (π : Equiv.Perm (Fin n)) (i : I × Fin d) (t : Fin m) =>
    bin t = i.2 ∧ stateAt L π (t.val+1) = v i.1
  have exclusive : ∀ π i j t, hit π i t → hit π j t → i = j := by
    intro π i j t hi hj
    exact Prod.ext (v.injective (hi.2.symm.trans hj.2)) (hi.1.symm.trans hj.1)
  have heq := ordered_moment hit exclusive a
  have hrs := (reindex (m := m) num).sum_comp (orderedProb hit)
  rw [← hrs] at heq
  simpa only [hit, visits, orderedProb_bin] using heq

end Expansion
end
end FiniteGroupBirthday.Latin.Stronger.FiniteBins
