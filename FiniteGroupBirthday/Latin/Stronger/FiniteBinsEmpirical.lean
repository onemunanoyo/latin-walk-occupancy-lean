import FiniteGroupBirthday.Latin.Stronger.FiniteBinsAtoms

/-! # Concentration of the actual empirical mass of one binned cell

The diagonal is at most 1/n; only distinct sites require a pair estimate.
No exchangeability of sites or independence at finite n is assumed. -/
open Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.FiniteBins
noncomputable section
open Classical Empirical

variable {n m d : ℕ}

def cellHit (L : Schedule n) (bin : Fin m → Fin d) (x : Fin d → ℕ)
    (π : Equiv.Perm (Fin n)) (s : Fin n) : ℝ :=
  if visits L π bin s = x then 1 else 0

def cellOne (L : Schedule n) (bin : Fin m → Fin d) (x : Fin d → ℕ)
    (s : Fin n) : ℝ := avg (fun π => cellHit L bin x π s)

def cellPair (L : Schedule n) (bin : Fin m → Fin d) (x : Fin d → ℕ)
    (s t : Fin n) : ℝ := avg (fun π => cellHit L bin x π s * cellHit L bin x π t)

theorem cell_eq_avg (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin m → Fin d) (x : Fin d → ℕ) :
    cell L π bin x = avg (cellHit L bin x π) := rfl

theorem cell_first (L : Schedule n) (bin : Fin m → Fin d) (x : Fin d → ℕ) :
    avg (fun π => cell L π bin x) = avg (cellOne L bin x) := by
  simp_rw [cell_eq_avg]
  exact avg_swap _

theorem cell_second (L : Schedule n) (bin : Fin m → Fin d) (x : Fin d → ℕ) :
    avg (fun π => (cell L π bin x)^2) =
      avg (fun s => avg (fun t => cellPair L bin x s t)) := by
  simp_rw [cell_eq_avg, pow_two, ← avg_product]
  rw [avg_swap]
  apply congrArg avg
  funext s
  exact avg_swap _

/-- All pairs, including the diagonal, with the correct 1/n² weight. -/
theorem cell_mse (L : Schedule n) (bin : Fin m → Fin d) (x : Fin d → ℕ) (p : ℝ) :
    avg (fun π => (cell L π bin x - p)^2) =
      avg (fun s => avg (fun t => cellPair L bin x s t)) -
      (2*p) * avg (cellOne L bin x) + p^2 := by
  have h : (fun π => (cell L π bin x - p)^2) =
    (fun π => (cell L π bin x)^2 - (2*p)*(cell L π bin x) + p^2) := by
    funext π; ring
  rw [h, avg_add, avg_sub, avg_mul_left, avg_const, cell_first, cell_second]

/-- Distinct-site pair errors do not constrain the diagonal. -/
theorem cell_mse_le (L : Schedule n) (hn : 0 < n) (bin : Fin m → Fin d) (x : Fin d → ℕ)
    (p a b : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∀ s, |cellOne L bin x s-p| ≤ a)
    (h2 : ∀ s t, s ≠ t → |cellPair L bin x s t - p^2| ≤ b) :
    avg (fun π => (cell L π bin x-p)^2) ≤ 1/(n:ℝ) + b + 2*p*a := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hm1 : p-a ≤ avg (cellOne L bin x) := by
    rw [← avg_const (A:=Fin n) (p-a)]
    exact avg_mono (fun s => by linarith [(abs_le.mp (h1 s)).1])
  have hdiag (s : Fin n) : cellPair L bin x s s ≤ 1 := by
    unfold cellPair
    rw [← avg_const (A:=Equiv.Perm (Fin n)) 1]
    apply avg_mono
    intro π
    unfold cellHit
    split_ifs <;> norm_num
  have hpairs (s t : Fin n) : cellPair L bin x s t ≤
      (if t=s then (1:ℝ) else 0) + (p^2+b) := by
    by_cases ht : t=s
    · subst t
      simp only [if_true]
      linarith [hdiag s, sq_nonneg p]
    · simp only [ht, if_false, zero_add]
      linarith [(abs_le.mp (h2 s t (Ne.symm ht))).2]
  have hm2 (s : Fin n) : avg (fun t => cellPair L bin x s t) ≤ 1/(n:ℝ) + (p^2+b) := by
    calc
      _ ≤ avg (fun t => (if t=s then (1:ℝ) else 0)+(p^2+b)) := avg_mono (hpairs s)
      _ = _ := by rw [avg_add, avg_const]; simp [avg]
  have hm2' := avg_mono hm2
  rw [avg_const] at hm2'
  rw [cell_mse]
  have hx := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 2*p by positivity)
  linarith

end
end FiniteGroupBirthday.Latin.Stronger.FiniteBins
