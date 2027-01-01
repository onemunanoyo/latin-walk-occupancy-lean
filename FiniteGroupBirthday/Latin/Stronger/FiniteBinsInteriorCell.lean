import FiniteGroupBirthday.Latin.Stronger.FiniteBinsInterior

/-! # One cell of the joint histogram in the interior

We identify the complete vector event, not just independent-looking
per-coordinate marginals. The two-site estimate concerns distinct sites
of the *same* permutation. -/
open Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.FiniteBins
noncomputable section
open Classical Empirical

variable {d : ℕ}

theorem atomInd_prod (u x : Fin d → ℕ) :
    (∏ j, atomInd (u j) (x j)) = if u=x then 1 else 0 := by
  classical
  by_cases he : u=x
  · simp [he,atomInd]
  · rw [if_neg he]
    have h : ∃ j, u j ≠ x j := by
      by_contra! h
      exact he (funext h)
    obtain ⟨j,hj⟩ := h
    exact Finset.prod_eq_zero (mem_univ j) (by simp [atomInd,hj])

theorem uniform_site_cells {K : ℕ} (hK : 0<K) (g : Fin K) (hg : 0<g.val)
    (x : Fin d → ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (L : Schedule n)
      (bin : Fin (interiorTime n K g) → Fin d),
      (∀ s, |cellOne L bin x s-productMass n bin x| ≤ δ) ∧
      (∀ s t, s ≠ t → |cellPair L bin x s t-(productMass n bin x)^2| ≤ δ) := by
  classical
  obtain ⟨N₁,h₁⟩ := uniform_marked_atom hK g hg (fun c : Fin 1 × Fin d => x c.2) hδ
  obtain ⟨N₂,h₂⟩ := uniform_marked_atom hK g hg (fun c : Fin 2 × Fin d => x c.2) hδ
  refine ⟨max N₁ N₂,fun n hn L bin => ⟨?_,?_⟩⟩
  · intro s
    let v : Fin 1 ↪ Fin n := ⟨fun _ => s,fun i j _ => Subsingleton.elim i j⟩
    have h := h₁ n (by omega) L bin v
    simpa [markedAtom,markedMass,Fintype.prod_prod_type,Fin.prod_univ_one,atomInd_prod,
      v,cellOne,cellHit,productMass] using h
  · intro s t hst
    let v : Fin 2 ↪ Fin n := ⟨![s,t],by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩
    have h := h₂ n (by omega) L bin v
    simpa [markedAtom,markedMass,Fintype.prod_prod_type,Fin.prod_univ_two,atomInd_prod,
      v,cellPair,cellHit,productMass,pow_two] using h

theorem productMass_le_one {n m : ℕ} (bin : Fin m → Fin d) (x : Fin d → ℕ) :
    productMass n bin x ≤ 1 := by
  apply Finset.prod_le_one
  · intro j _
    exact poissonMass_nonneg _ (by unfold rate; positivity) _
  · intro j _
    have hs := (poissonEvent_bounds (rate n bin j) (by unfold rate; positivity)
      ({x j}:Set ℕ)).2
    simpa [poissonEvent,Set.indicator] using hs

/-- Uniform control of one empirical multivariate cell, with the target
changing with n and the assignment. This form is useful for transferring
from an interior prefix to the endpoint. -/
theorem interior_cell_abs {K : ℕ} (hK : 0<K) (g : Fin K) (hg : 0<g.val)
    (x : Fin d → ℕ) {h : ℝ} (hh : 0<h) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (L : Schedule n)
      (bin : Fin (interiorTime n K g) → Fin d),
      avg (fun π => |cell L π bin x-productMass n bin x|) ≤ h := by
  let δ := h^2/4
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨N₁,h₁⟩ := uniform_site_cells hK g hg x hδ
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (1/δ)
  refine ⟨max N₀ N₁,fun n hn L bin => ?_⟩
  have hn₀ : (N₀:ℝ) ≤ n := by exact_mod_cast (show N₀ ≤ n by omega)
  have hn' : 0<(n:ℝ) := lt_of_lt_of_le (lt_trans (by positivity : 0<1/δ) h₀) hn₀
  have hni : 0<n := by exact_mod_cast hn'
  have hinv : 1/(n:ℝ) ≤ δ := by
    apply (div_le_iff₀ hn').2
    have hlt := (div_lt_iff₀ hδ).1 (h₀.trans_le hn₀)
    linarith
  let p := productMass n bin x
  obtain ⟨hs,ht⟩ := h₁ n (by omega) L bin
  have hp : 0 ≤ p := productMass_nonneg _ _ _
  have hp1 : p ≤ 1 := productMass_le_one bin x
  have he := cell_mse_le L hni bin x p δ δ hp hδ.le hδ.le hs ht
  apply avg_abs_le_of_square _ hh
  change avg (fun π => (cell L π bin x-p)^2) ≤ h^2
  have hmul := mul_le_mul_of_nonneg_right hp1 hδ.le
  have hd : 4*δ=h^2 := by dsimp [δ]; ring
  nlinarith

end
end FiniteGroupBirthday.Latin.Stronger.FiniteBins
