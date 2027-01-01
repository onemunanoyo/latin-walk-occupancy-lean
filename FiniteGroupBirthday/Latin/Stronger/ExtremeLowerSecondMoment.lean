import FiniteGroupBirthday.Latin.Stronger.ExtremeLowerMoments
import FiniteGroupBirthday.Latin.Empirical
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Finite second-moment test for a large load

The witness is a set of k visits to a single site. Distinct sites are
controlled by the mixed moment; the diagonal is reduced to ordinary
binomial moments of orders k and 2k, with only an exponential loss.
-/

open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.ExtremeLower
open Empirical
noncomputable section

/-- Uniform in x and k. Using just powers of x would lose an extra k!,
which is too expensive at the logarithmic threshold. -/
theorem choose_square_le (x k : ℕ) :
    (x.choose k)^2 ≤ 16^k * (x.choose k + x.choose (k+k)) := by
  by_cases h : x < 4*k
  · have hc : x.choose k ≤ 16^k := calc
      _ ≤ 2^x := Nat.choose_le_two_pow x k
      _ ≤ 2^(4*k) := Nat.pow_le_pow_right (by decide) h.le
      _ = 16^k := by rw [pow_mul]; norm_num
    calc
      _ = x.choose k * x.choose k := by rw [pow_two]
      _ ≤ 16^k * x.choose k := Nat.mul_le_mul_right _ hc
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · have hx : x ≤ 2*((x-k)+1-k) := by omega
    have hd : x.descFactorial k ≤ 2^k*(x-k).descFactorial k := calc
      _ ≤ x^k := Nat.descFactorial_le_pow x k
      _ ≤ (2*((x-k)+1-k))^k := Nat.pow_le_pow_left hx k
      _ = 2^k*((x-k)+1-k)^k := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial (x-k) k)
    have hf : k.factorial*x.choose k ≤ k.factorial*(2^k*(x-k).choose k) := calc
      _ = x.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose x k).symm
      _ ≤ _ := hd
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    have hc : x.choose k ≤ 2^k*(x-k).choose k := by
      by_contra! hh
      have := Nat.mul_lt_mul_of_pos_left hh (Nat.factorial_pos k)
      omega
    have hm : x.choose k*(x-k).choose k = x.choose (k+k)*(k+k).choose k := by
      simpa using (Nat.choose_mul (n:=x) (k:=k+k) (s:=k) (by omega)).symm
    have hw : 2^k * (k+k).choose k ≤ 16^k := calc
      _ ≤ 2^k * 2^(k+k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ = (8:ℕ)^k := by rw [pow_add, ← mul_assoc, ← mul_pow, ← mul_pow]; norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
    calc
      _ = x.choose k * x.choose k := by rw [pow_two]
      _ ≤ x.choose k * (2^k*(x-k).choose k) := Nat.mul_le_mul_left _ hc
      _ = 2^k*(x.choose k*(x-k).choose k) := by ring
      _ = 2^k*(x.choose (k+k)*(k+k).choose k) := by rw [hm]
      _ = (2^k*(k+k).choose k)*x.choose (k+k) := by ring
      _ ≤ 16^k*x.choose (k+k) := Nat.mul_le_mul_right _ hw
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

variable {n : ℕ}

def witnesses (L : Schedule n) (m k : ℕ) (π : Equiv.Perm (Fin n)) (s : Fin n) : ℝ :=
  ((visitCount L π m s).choose k : ℝ)

/-- Diagonals are not product moments of independent copies. -/
theorem diagonal_le (L : Schedule n) (m k : ℕ) (s : Fin n) :
    avg (fun π => (witnesses L m k π s)^2) ≤
      (16:ℝ)^k*(avg (fun π => witnesses L m k π s) +
                avg (fun π => witnesses L m (k+k) π s)) := by
  rw [← avg_add, ← avg_mul_left]
  apply avg_mono
  intro π
  unfold witnesses
  exact_mod_cast choose_square_le (visitCount L π m s) k

/-- A finite, normalized second-moment argument. The hypotheses are only
on moments, not on the event being bounded. They are stated explicitly:
d bounds one diagonal; b and a are absolute (not relative) errors. -/
theorem no_witness_of_moments (L : Schedule n) (hn : 0<n) (m k : ℕ)
    (p a b d : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (h1 : ∀ s, p-a ≤ avg (fun π => witnesses L m k π s))
    (h2 : ∀ s t, s ≠ t →
      avg (fun π => witnesses L m k π s * witnesses L m k π t) ≤ p^2+b)
    (hd : ∀ s, avg (fun π => (witnesses L m k π s)^2) ≤ d) :
    avg (fun π : Equiv.Perm (Fin n) =>
      if ∀ s, visitCount L π m s < k then (1:ℝ) else 0) * p^2 ≤
      d/(n:ℝ) + b + 2*p*a := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let X := witnesses L m k
  let Y : Equiv.Perm (Fin n) → ℝ := fun π => avg (X π)
  have hfirst : p-a ≤ avg Y := by
    change p-a ≤ avg (fun π => avg (X π))
    rw [avg_swap, ← avg_const (A:=Fin n) (p-a)]
    exact avg_mono h1
  have heq : avg (fun π => (Y π)^2) =
      avg (fun s => avg (fun t => avg (fun π => X π s * X π t))) := by
    dsimp only [Y]
    simp_rw [pow_two, ← avg_product]
    rw [avg_swap]
    apply congrArg avg
    funext s
    exact avg_swap _
  have hpairs (s t : Fin n) : avg (fun π => X π s * X π t) ≤
      (if t=s then d else 0) + (p^2+b) := by
    by_cases ht : t=s
    · subst t
      simpa only [if_true, ← pow_two] using
        ((hd s).trans (le_add_of_nonneg_right (add_nonneg (sq_nonneg p) hb)))
    · simpa only [ht, if_false, zero_add] using h2 s t (Ne.symm ht)
  have hrow (s : Fin n) : avg (fun t => avg (fun π => X π s * X π t))
      ≤ d/(n:ℝ) + (p^2+b) := by
    calc
      _ ≤ avg (fun t => (if t=s then d else 0)+(p^2+b)) := avg_mono (hpairs s)
      _ = _ := by rw [avg_add, avg_const]; simp [avg]
  have hsecond := avg_mono hrow
  rw [avg_const, ← heq] at hsecond
  have hpoint (π : Equiv.Perm (Fin n)) :
      (if ∀ s, visitCount L π m s < k then (1:ℝ) else 0)*p^2 ≤ (Y π-p)^2 := by
    by_cases h : ∀ s, visitCount L π m s < k
    · have hX : X π = fun _ => (0:ℝ) := by
        funext s
        simp [X, witnesses, Nat.choose_eq_zero_of_lt (h s)]
      have hY : Y π = 0 := by change avg (X π) = 0; rw [hX, avg_const]
      simp [h, hY]
    · simp [h, sq_nonneg]
  have hprob := avg_mono hpoint
  have expand : (fun π => (Y π-p)^2) =
      (fun π => (Y π)^2 - (2*p)*Y π + p^2) := by funext π; ring
  rw [avg_mul_right, expand, avg_add, avg_sub, avg_mul_left, avg_const] at hprob
  have hx := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2*p by positivity)
  linarith

#print axioms choose_square_le
#print axioms diagonal_le
#print axioms no_witness_of_moments
end
end FiniteGroupBirthday.Latin.Stronger.ExtremeLower
