import FiniteGroupBirthday.Latin.Stronger.ExtremeLowerLimit
import FiniteGroupBirthday.Latin.Stronger.ExtremeUpperLimit

/-! # Uniform extreme-value law for Latin schedules

The upper and lower bounds concern the same actual uniform permutation
model and the full-time visit counts, including the terminal visit.
The supremum below is over every site in Fin n, including unvisited ones.
-/

open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger
open ConditionalReservoir Filter
noncomputable section

/-- Largest visit count over all sites at the end of the permutation. -/
def maximumLoad {n : ℕ} (L : Schedule n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  Finset.univ.sup (visitCount L σ n)

theorem visit_le_maximumLoad {n : ℕ} (L : Schedule n) (σ : Equiv.Perm (Fin n))
    (v : Fin n) : visitCount L σ n v ≤ maximumLoad L σ := by
  unfold maximumLoad
  exact Finset.le_sup (Finset.mem_univ v)

/-- In a nonempty site set the definition is an attained maximum,
not just an upper bound or a maximum over possible permutations. -/
theorem maximumLoad_attained {n : ℕ} (hn : 0<n) (L : Schedule n)
    (σ : Equiv.Perm (Fin n)) : ∃ v : Fin n, maximumLoad L σ = visitCount L σ n v := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin n)) Finset.univ_nonempty (visitCount L σ n)
  exact ⟨v, hv⟩

/-- Binary union bound, allowing overlap. -/
private theorem freq_cover {X : Type*} [Fintype X] (P U D : X → Prop)
    (h : ∀ x, P x → U x ∨ D x) :
    freq P ≤ freq U + freq D := by
  let Q : Bool → X → Prop := fun b x => if b then U x else D x
  have H : ∀ x, P x → ∃ b, Q b x := by
    intro x hx
    rcases h x hx with hU | hD
    · exact ⟨true, by simpa [Q] using hU⟩
    · exact ⟨false, by simpa [Q] using hD⟩
  calc
    _ ≤ ∑ b : Bool, freq (Q b) := JointHitReduction.freq_union_bound P Q H
    _ = _ := by rw [Fintype.sum_bool] <;> rfl

/-- Deterministic event inclusion at any positive real normalization.
Two strict one-sided tails suffice even at equality with a threshold. -/
private theorem maximum_bad_cover {n : ℕ} (hn : 0<n) (L : Schedule n)
    (a ε : ℝ) (ha : 0<a) (σ : Equiv.Perm (Fin n))
    (hbad : ε < |(maximumLoad L σ : ℝ)/a - 1|) :
    (∃ v : Fin n, (1+ε)*a < (visitCount L σ n v : ℝ)) ∨
    (∀ v : Fin n, (visitCount L σ n v : ℝ) < (1-ε)*a) := by
  by_cases hU : ∃ v : Fin n, (1+ε)*a < (visitCount L σ n v : ℝ)
  · exact Or.inl hU
  by_cases hD : ∀ v : Fin n, (visitCount L σ n v : ℝ) < (1-ε)*a
  · exact Or.inr hD
  push_neg at hU hD
  obtain ⟨v, hv⟩ := maximumLoad_attained hn L σ
  have hhigh : (maximumLoad L σ : ℝ)/a ≤ 1+ε := by
    apply (div_le_iff₀ ha).2
    rw [hv]
    exact hU v
  obtain ⟨w, hw⟩ := hD
  have hwm : (visitCount L σ n w : ℝ) ≤ (maximumLoad L σ : ℝ) := by
    exact_mod_cast visit_le_maximumLoad L σ w
  have hlow : 1-ε ≤ (maximumLoad L σ : ℝ)/a :=
    (le_div_iff₀ ha).2 (hw.trans hwm)
  have habs : |(maximumLoad L σ : ℝ)/a-1| ≤ ε :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact (not_lt_of_ge habs hbad).elim

/-- For any positive error tolerance and failure-probability budget,
one cutoff in n works for *every* deterministic Latin schedule. -/
def ExtremeClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 2 < N ∧
    ∀ n ≥ N, ∀ L : Schedule n,
      freq (fun σ : Equiv.Perm (Fin n) =>
        ε < |(maximumLoad L σ : ℝ) / (Real.log n / Real.log (Real.log n)) - 1|) ≤ δ

theorem extremeClaim : ExtremeClaim := by
  intro ε hε δ hδ
  obtain ⟨NU, hNU, hU⟩ := ExtremeUpper.upperClaim ε hε (δ/2) (by positivity)
  obtain ⟨ND, hND, hD⟩ := ExtremeLower.lowerClaim ε hε (δ/2) (by positivity)
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  obtain ⟨NT, hT⟩ := eventually_atTop.1 (ht.eventually_ge_atTop 1)
  obtain ⟨NY, hY⟩ := eventually_atTop.1 (hy.eventually_ge_atTop 1)
  refine ⟨max (max NU ND) (max NT NY), by omega, ?_⟩
  intro n hn L
  have hnU : NU≤n := by omega
  have hnD : ND≤n := by omega
  have hnT : NT≤n := by omega
  have hnY : NY≤n := by omega
  have hN : 0<n := by omega
  let a : ℝ := Real.log (n:ℝ) / Real.log (Real.log (n:ℝ))
  have ht1 : 1 ≤ Real.log (n:ℝ) := hT n hnT
  have hy1 : 1 ≤ Real.log (Real.log (n:ℝ)) := hY n hnY
  have ha : 0<a := by dsimp [a]; exact div_pos (by linarith) (by linarith)
  let P := fun σ : Equiv.Perm (Fin n) => ε < |(maximumLoad L σ : ℝ)/a-1|
  let U := fun σ : Equiv.Perm (Fin n) => ∃ v : Fin n, (1+ε)*a < (visitCount L σ n v : ℝ)
  let D := fun σ : Equiv.Perm (Fin n) => ∀ v : Fin n, (visitCount L σ n v : ℝ) < (1-ε)*a
  change freq P ≤ δ
  have hu : freq U ≤ δ/2 := hU n hnU L
  have hd : freq D ≤ δ/2 := hD n hnD L
  calc
    _ ≤ freq U + freq D := freq_cover P U D
      (fun σ hσ => maximum_bad_cover hN L a ε ha σ hσ)
    _ ≤ δ := by linarith

#print axioms maximumLoad_attained
#print axioms extremeClaim

end
end FiniteGroupBirthday.Latin.Stronger
