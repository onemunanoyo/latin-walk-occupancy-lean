import Mathlib

open scoped BigOperators
namespace FiniteGroupBirthday.Latin

noncomputable def gridMax (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (N+1))).sup' Finset.univ_nonempty (fun j => f j.val)

theorem grid_expectation {Ω I : Type*} [Fintype Ω] [Fintype I]
    (N : ℕ) (e : Ω → ℕ → ℝ) (g : I → ℕ) (w : Ω → ℝ) (a δ : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (he : ∀ ω m, 0 ≤ e ω m)
    (havg : ∀ i, ∑ ω, w ω * e ω (g i) ≤ a)
    (hc : ∀ m ≤ N, ∃ i, ∀ ω, e ω m ≤ δ + e ω (g i)) :
    ∑ ω, w ω * gridMax N (e ω) ≤ δ + (Fintype.card I : ℝ) * a := by
  classical
  have hp (ω : Ω) : gridMax N (e ω) ≤ δ + ∑ i, e ω (g i) := by
    unfold gridMax
    apply Finset.sup'_le
    intro j _
    have hjN : j.val ≤ N := Nat.le_of_lt_succ j.isLt
    obtain ⟨i, hi⟩ := hc j.val hjN
    have hs : e ω (g i) ≤ ∑ k, e ω (g k) :=
      Finset.single_le_sum (fun k _ => he ω (g k)) (Finset.mem_univ i)
    exact (hi ω).trans (add_le_add_right hs δ)
  calc
    _ ≤ ∑ ω, w ω * (δ + ∑ i, e ω (g i)) := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hp ω) (hw ω)
    _ = (∑ ω, w ω * δ) + ∑ ω, ∑ i, w ω * e ω (g i) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ = δ + ∑ i, ∑ ω, w ω * e ω (g i) := by
      rw [← Finset.sum_mul, hw1, one_mul, Finset.sum_comm]
    _ ≤ δ + ∑ i : I, a := by
      exact add_le_add_right (Finset.sum_le_sum (fun i _ => havg i)) δ
    _ = _ := by simp [nsmul_eq_mul]

def gridPoint (N K : ℕ) (j : Fin K) : ℕ := min N ((N/K+1)*j.val)

theorem grid_cover (N K m : ℕ) (hK : 0<K) (hm : m≤N) :
    ∃ j : Fin K, gridPoint N K j ≤ m ∧ m-gridPoint N K j < N/K+1 := by
  let s := N/K+1
  have hs : 0 < s := Nat.zero_lt_succ (N / K)
  have hNs : N < K*s := by
    calc
      N = K*(N/K) + N%K := (Nat.div_add_mod N K).symm
      _ < K*(N/K) + K := Nat.add_lt_add_left (Nat.mod_lt N hK) _
      _ = K*s := by simp [s, Nat.mul_add]
  have hj : m/s < K := (Nat.div_lt_iff_lt_mul hs).2 (lt_of_le_of_lt hm hNs)
  let j : Fin K := ⟨m/s,hj⟩
  have hdiv := Nat.div_add_mod m s
  have hmod := Nat.mod_lt m hs
  have hprod : s*(m/s) ≤ m := by omega
  have hg : gridPoint N K j = s*(m/s) := by
    change min N (s*(m/s)) = _
    exact min_eq_right (hprod.trans hm)
  refine ⟨j, ?_, ?_⟩
  · rw [hg]; exact hprod
  · change m-gridPoint N K j < s
    rw [hg]
    omega

#print axioms grid_expectation
#print axioms grid_cover
end FiniteGroupBirthday.Latin
