import FiniteGroupBirthday.Latin.Stronger.FiniteBinsMain
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # The finite-bin empirical and reference masses are probabilities

This module identifies the exact finite empirical support and normalizes
the entire product law on the countable vector space, not a truncation.
The number of positive times m may be zero; the empirical normalization
requires a positive number n of sites. -/

open Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.FiniteBins
noncomputable section
open Classical Empirical

/-- The full support box, embedded into the space of natural count vectors. -/
def supportBox (d m : ℕ) : Finset (Fin d → ℕ) :=
  (univ : Finset (Box d m)).map ⟨unbox, unbox_injective⟩

theorem mem_supportBox (d m : ℕ) (x : Fin d → ℕ) :
    x ∈ supportBox d m ↔ ∀ j, x j ≤ m := by
  classical
  unfold supportBox
  constructor
  · intro hx
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hx
    change unbox z = x at hz
    intro j
    rw [← hz]
    exact Nat.le_of_lt_succ (z j).isLt
  · intro hx
    refine Finset.mem_map.mpr ⟨fun j => ⟨x j, Nat.lt_succ_of_le (hx j)⟩, mem_univ _, ?_⟩
    rfl

variable {n m d : ℕ}

/-- The cell is exactly zero outside the finite support box. -/
theorem cell_zero_outsideBox (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin m → Fin d) (x : Fin d → ℕ) (hx : x ∉ supportBox d m) :
    cell L π bin x = 0 := by
  classical
  have h (s : Fin n) : visits L π bin s ≠ x := by
    intro he
    apply hx
    apply (mem_supportBox d m x).2
    intro j
    rw [← he]
    exact (visits_le_unbinned L π bin s j).trans (visitCount_le L π m s)
  simp [cell, avg, h]

/-- Each site contributes to exactly one box cell. The average is over
all n sites of the given permutation, with no exchangeability premise. -/
theorem cell_sum_supportBox (L : Schedule n) (π : Equiv.Perm (Fin n))
    (hn : 0 < n) (bin : Fin m → Fin d) :
    ∑ x ∈ supportBox d m, cell L π bin x = 1 := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have he (s : Fin n) (x : Box d m) :
      visits L π bin s = unbox x ↔ observed L π bin s = x := by
    change unbox (observed L π bin s) = unbox x ↔ _
    exact unbox_injective.eq_iff
  have hs (s : Fin n) :
      (∑ x : Box d m, if visits L π bin s = unbox x then (1:ℝ) else 0) = 1 := by
    simp only [he]
    simp
  calc
    _ = ∑ x : Box d m, cell L π bin (unbox x) := by
      unfold supportBox
      rw [Finset.sum_map] <;> rfl
    _ = avg (fun s : Fin n =>
        ∑ x : Box d m, if visits L π bin s = unbox x then (1:ℝ) else 0) := by
      rw [avg_finset_sum] <;> rfl
    _ = 1 := by simp only [hs, avg_const]

/-- Normalization holds on the whole infinite vector space. -/
theorem cell_hasSum (L : Schedule n) (π : Equiv.Perm (Fin n))
    (hn : 0 < n) (bin : Fin m → Fin d) :
    HasSum (cell L π bin) 1 := by
  classical
  rw [← cell_sum_supportBox L π hn bin]
  exact hasSum_sum_of_ne_finset_zero (fun x hx => cell_zero_outsideBox L π bin x hx)

/-- Finite products of normalized nonnegative count masses are normalized
over all vectors. The proof really sums over the countable product; it
does not assume the means of all coordinates are positive. -/
private theorem finite_product_hasSum_one (d : ℕ) (f : Fin d → ℕ → ℝ)
    (hpos : ∀ j k, 0 ≤ f j k) (h : ∀ j, HasSum (f j) 1) :
    HasSum (fun x : Fin d → ℕ => ∏ j, f j (x j)) 1 := by
  classical
  induction d with
  | zero =>
    let x : Fin 0 → ℕ := fun _ => 0
    have hs : HasSum (fun y : Fin 0 → ℕ => ∏ j, f j (y j)) (∏ j, f j (x j)) :=
      hasSum_single x (fun y hy => False.elim (hy (funext (fun j => Fin.elim0 j))))
    simpa using hs
  | succ d ih =>
    let g := fun y : Fin d → ℕ => ∏ j, f j.succ (y j)
    have hg : HasSum g 1 :=
      ih (fun j => f j.succ) (fun j k => hpos j.succ k) (fun j => h j.succ)
    have hgpos : 0 ≤ g := by
      intro y
      exact Finset.prod_nonneg (fun j _ => hpos j.succ (y j))
    have hp : HasSum (fun p : ℕ × (Fin d → ℕ) => f 0 p.1 * g p.2) 1 := by
      simpa only [mul_one] using (h 0).mul hg
        ((h 0).summable.mul_of_nonneg hg.summable (hpos 0) hgpos)
    let e : ℕ × (Fin d → ℕ) ≃ (Fin (d+1) → ℕ) :=
      Fin.consEquiv (fun _ => ℕ)
    have he : (fun x : Fin (d+1) → ℕ => ∏ j, f j (x j)) ∘ e =
        (fun p : ℕ × (Fin d → ℕ) => f 0 p.1 * g p.2) := by
      funext p
      simp [Function.comp_def, e, Fin.consEquiv, Fin.prod_univ_succ, g]
    rw [← he] at hp
    exact e.hasSum_iff.mp hp

/-- In particular the product of binwise Poisson masses is a probability,
including empty bins (mean zero) and empty tuples. -/
theorem productMass_hasSum (n : ℕ) (bin : Fin m → Fin d) :
    HasSum (productMass n bin) 1 := by
  exact finite_product_hasSum_one d (fun j => poissonMass (rate n bin j))
    (fun j k => poissonMass_nonneg _ (by unfold rate; positivity) k)
    (fun j => poissonMass_hasSum _ (by unfold rate; positivity))

#print axioms cell_hasSum
#print axioms productMass_hasSum
end
end FiniteGroupBirthday.Latin.Stronger.FiniteBins
