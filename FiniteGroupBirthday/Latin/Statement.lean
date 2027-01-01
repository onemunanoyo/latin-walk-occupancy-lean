import FiniteGroupBirthday.Latin.Bridge
import FiniteGroupBirthday.Latin.Grid

namespace FiniteGroupBirthday.Latin

/-- Canonical state/color sets of size n. General finite sets transport
through equivalences; all steps are fixed before sampling the ordering. -/
structure Schedule (n : ℕ) where
  start : Fin n
  step : Fin n → LatinStep (Fin n) (Fin n)

/-- State after k steps, constant beyond the last allowed step. -/
def stateAt {n : ℕ} (L : Schedule n) (π : Equiv.Perm (Fin n)) : ℕ → Fin n
  | 0 => L.start
  | k+1 => if h : k < n then
      (L.step ⟨k,h⟩).row (stateAt L π k) (π ⟨k,h⟩)
    else stateAt L π k

/-- Only positive times are included. -/
noncomputable def visitCount {n : ℕ} (L : Schedule n) (π : Equiv.Perm (Fin n))
    (m : ℕ) (s : Fin n) : ℕ := by
  classical
  exact ((Finset.range m).filter (fun k => stateAt L π (k+1) = s)).card

noncomputable def histogramMass {n : ℕ} (L : Schedule n) (π : Equiv.Perm (Fin n))
    (m j : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun s => visitCount L π m s = j)).card : ℝ) / n

noncomputable def poissonMass (a : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-a) * a^j / (j.factorial : ℝ)

/-- Finite sum of positive excesses. For normalized probability laws,
the empirical law is supported in [0,m], so this formula equals TV.
The equivalence and normalization remain proof obligations. -/
noncomputable def histogramTV {n : ℕ} (L : Schedule n) (π : Equiv.Perm (Fin n))
    (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m+1),
    max (histogramMass L π m j - poissonMass ((m:ℝ)/n) j) 0

noncomputable def uniformHistogramError {n : ℕ} (L : Schedule n) : ℝ := by
  classical
  exact (∑ π : Equiv.Perm (Fin n), gridMax n (histogramTV L π)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

/-- Exact canonical target proposition for the manuscript's Theorem 1.
This definition does not establish the proposition. -/
def UniformOccupancyClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
    ∀ n : ℕ, N ≤ n → ∀ L : Schedule n, uniformHistogramError L ≤ ε

/-- Group multiplication is a Latin transition without commutativity. -/
def ofGroup (G : Type*) [Group G] : LatinStep G G where
  row s := { toFun := fun c => s * c
             invFun := fun x => s⁻¹ * x
             left_inv := by intro c; simp [← mul_assoc]
             right_inv := by intro x; simp [← mul_assoc] }
  col c := { toFun := fun s => s * c
             invFun := fun x => x * c⁻¹
             left_inv := by intro s; simp [mul_assoc]
             right_inv := by intro x; simp [mul_assoc] }
  col_eq_row _ _ := rfl

end FiniteGroupBirthday.Latin
