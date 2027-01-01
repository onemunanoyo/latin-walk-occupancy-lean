import FiniteGroupBirthday.Latin.SortedObservation
import FiniteGroupBirthday.Latin.UniformMomentBridge
import FiniteGroupBirthday.Latin.LongGapAsymptotics

/-! Actual hit estimates for numbered allocations, uniform at each fixed
rational interior time. The targets are transported when times are sorted,
so repeated targets are allowed. -/

namespace FiniteGroupBirthday.Latin.ActualHitBounds

open SeparatedTimes SortedObservation UniformMomentBridge ConditionalReservoir
noncomputable section

/-- The direct joint probability and the sorted hit event use exactly the
same accepted permutations. -/
theorem jointHitProb_eq_sorted_freq {n m R : ℕ} (L : Schedule n)
    (e : Alloc R m) (v : Fin R → Fin n) :
    jointHitProb L e v = freq (fun π : Equiv.Perm (Fin n) =>
      ∀ j ≤ R, stateAt L π (times e j) = targets e v L.start j) := by
  classical
  have hpred :
      (fun π : Equiv.Perm (Fin n) => ∀ i : Fin R, stateAt L π ((e i).val+1) = v i) =
      (fun π : Equiv.Perm (Fin n) =>
        ∀ j ≤ R, stateAt L π (times e j) = targets e v L.start j) :=
    funext (fun π => propext (schedule_hits_iff L π e v))
  -- Transport the predicate through freq, whose definition does not take
  -- a decidability instance. Rewriting a filter predicate directly would
  -- also have to transport its dependent DecidablePred argument.
  rw [← congrArg (fun p : Equiv.Perm (Fin n) → Prop => freq p) hpred]
  unfold jointHitProb freq
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] <;> congr

/-- The unobserved suffix is at least n/K at a rational interior grid time.
The multiplication-only statement avoids rounding and division issues. -/
theorem interior_reserve {n K : ℕ} (hn : 0 < n) (g : Fin K) :
    n ≤ K*(n-interiorTime n K g) := by
  let m := interiorTime n K g
  have hm : m ≤ n := (interiorTime_lt hn g).le
  have hfloor : m*K ≤ n*g.val := Nat.div_mul_le_self _ _
  have hmesh : n*(g.val+1) ≤ n*K := Nat.mul_le_mul_left n (by have := g.isLt; omega)
  have hsum : m*K+n ≤ n*K := by
    calc
      _ ≤ n*g.val+n := Nat.add_le_add_right hfloor _
      _ = n*(g.val+1) := by ring
      _ ≤ _ := hmesh
  have heq : m*K+(n-m)*K = n*K := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hm]
  have h : n ≤ (n-m)*K := by omega
  change n ≤ K*(n-m)
  rwa [Nat.mul_comm K (n-m)]

theorem interior_ratio_bound {n K : ℕ} (hn : 0 < n) (g : Fin K) :
    (n:ℝ)/((n-interiorTime n K g+1:ℕ):ℝ) ≤ K := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((n-interiorTime n K g+1:ℕ):ℝ))).2
  have h : n ≤ K*(n-interiorTime n K g+1) :=
    (interior_reserve hn g).trans (Nat.mul_le_mul_left K (by omega))
  exact_mod_cast h

/-- The one-pivot estimate applies even when observations are adjacent or
early. This is a uniform scaled upper bound on the joint probability. -/
theorem scaled_upper {n m R : ℕ} (L : Schedule n) (hmn : m ≤ n)
    (e : Alloc R m) (v : Fin R → Fin n) :
    jointHitProb L e v * (n:ℝ)^R ≤ ((n:ℝ)/((n-m+1:ℕ):ℝ))^R := by
  rw [jointHitProb_eq_sorted_freq, mul_comm]
  exact PivotPlan.hits_scaled_bound L (pivotPlan e hmn) (targets e v L.start)
    (targets_zero e v L.start) m (times_bounded e R le_rfl)

/-- Establish the previously conditional all-tuple hypothesis, with the
constant K^(r+1) and no distributional assumption on the targets. -/
theorem allHitUpper : AllHitUpper := by
  intro K hK g hg r
  refine ⟨(K:ℝ)^(r+1), by positivity, 1, ?_⟩
  intro n hn L e v
  have hn' : 0 < n := by omega
  have hmn : interiorTime n K g ≤ n := (interiorTime_lt hn' g).le
  calc
    _ ≤ ((n:ℝ)/((n-interiorTime n K g+1:ℕ):ℝ))^(r+1) :=
      scaled_upper L hmn e v
    _ ≤ _ := by
      have h := interior_ratio_bound hn' g
      gcongr

/-- For long-separated tuples the hidden reservoir contains at least the
uniform fraction n/K, including the suffix not involved in the observations. -/
theorem separated_reserve {n K R : ℕ} (hn : 0 < n) (g : Fin K)
    (e : Alloc R (interiorTime n K g)) (hLong : ¬ Short e) :
    n ≤ K*(separatedPlan e (interiorTime_lt hn g).le hLong).hidden.card := by
  let P := separatedPlan e (interiorTime_lt hn g).le hLong
  change n ≤ K*P.hidden.card
  rw [P.hidden_card]
  have ht : P.t R ≤ interiorTime n K g := times_bounded e R le_rfl
  have hs : n-interiorTime n K g ≤ 4*R+(n-P.t R) := by omega
  exact (interior_reserve hn g).trans (Nat.mul_le_mul_left K hs)

/-- Establish the separated hit hypothesis by applying the explicit
conditional four-slot estimate to the actual sorted observations. -/
theorem separatedHitLaw : SeparatedHitLaw := by
  intro K hK g hg r η hη
  obtain ⟨N,hN⟩ := LongGapAsymptotics.uniform_long_scaled K hK r η hη
  refine ⟨max 1 N, ?_⟩
  intro n hn L e v hLong
  have hn' : 0 < n := by omega
  have hnN : N ≤ n := by omega
  let P := separatedPlan e (interiorTime_lt hn' g).le hLong
  have hM : n ≤ K*P.hidden.card := separated_reserve hn' g e hLong
  rw [jointHitProb_eq_sorted_freq]
  exact hN n hnN L P (targets e v L.start) (targets_zero e v L.start) hM

/-- The mixed-moment hypothesis now holds for the actual permutation process,
not for an assumed independent or asymptotic probability model. -/
theorem uniformMixedMoments : UniformMixedMoments :=
  uniformMixedMoments_of_hitLaw separatedHitLaw allHitUpper

#print axioms jointHitProb_eq_sorted_freq
#print axioms allHitUpper
#print axioms separatedHitLaw
#print axioms uniformMixedMoments

end
end FiniteGroupBirthday.Latin.ActualHitBounds
