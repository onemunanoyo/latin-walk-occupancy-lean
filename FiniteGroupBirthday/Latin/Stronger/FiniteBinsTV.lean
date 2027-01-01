import FiniteGroupBirthday.Latin.Stronger.FiniteBinsProbability

/-! # The binned distance is ordinary total variation on count vectors

The finite positive-excess formula from FiniteBins is not merely a
diagnostic on a selected list of cells. It equals the greatest absolute
event-mass difference over *all* subsets of the infinite count space.
The finite-excess proof below is the type-general version of the one
used by the univariate histogram in Latin/TV.lean. -/

open Finset Set
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.FiniteBins
noncomputable section
open Classical Empirical

private def finiteExcess {A : Type*} (f : A → ℝ) (s : Finset A) : ℝ :=
  ∑ i ∈ s, max (f i) 0

private theorem finiteExcess_greatest {A : Type*} (f : A → ℝ) (s : Finset A)
    (hf : Summable f) (hneg : ∀ i ∉ s, f i ≤ 0) :
    IsGreatest (Set.range fun B : Set A => ∑' i, B.indicator f i)
      (finiteExcess f s) := by
  classical
  let g : A → ℝ := fun i => if i ∈ s then max (f i) 0 else 0
  have hg : Summable g := summable_of_ne_finset_zero (s := s) (by
    intro i hi; simp [g, hi])
  have hgsum : ∑' i, g i = finiteExcess f s := by
    unfold finiteExcess
    rw [tsum_eq_sum (s := s) (by intro i hi; simp [g, hi])]
    apply Finset.sum_congr rfl
    intro i hi
    simp [g, hi]
  refine ⟨?_, ?_⟩
  · let B : Set A := {i | i ∈ s ∧ 0 < f i}
    refine ⟨B, ?_⟩
    have heq : B.indicator f = g := by
      funext i
      by_cases hs : i ∈ s
      · by_cases hp : 0 < f i
        · simp [B, g, Set.indicator, hs, hp, max_eq_left hp.le]
        · simp [B, g, Set.indicator, hs, hp, max_eq_right (le_of_not_gt hp)]
      · simp [B, g, Set.indicator, hs]
    change (∑' i, B.indicator f i) = finiteExcess f s
    rw [heq, hgsum]
  · rintro _ ⟨B, rfl⟩
    rw [← hgsum]
    apply (hf.indicator B).tsum_le_tsum _ hg
    intro i
    by_cases hs : i ∈ s
    · by_cases hB : i ∈ B <;> simp [g, Set.indicator, hs, hB]
    · by_cases hB : i ∈ B <;> simp [g, Set.indicator, hs, hB, hneg i hs]

private theorem finiteAbsExcess_greatest {A : Type*} (f : A → ℝ) (s : Finset A)
    (hf : Summable f) (hneg : ∀ i ∉ s, f i ≤ 0)
    (hzero : ∑' i, f i = 0) :
    IsGreatest (Set.range fun B : Set A => |∑' i, B.indicator f i|)
      (finiteExcess f s) := by
  classical
  obtain ⟨⟨B, hB⟩, hupper⟩ := finiteExcess_greatest f s hf hneg
  have hp : 0 ≤ finiteExcess f s := by
    unfold finiteExcess
    exact Finset.sum_nonneg (fun i _ => le_max_right _ _)
  refine ⟨⟨B, ?_⟩, ?_⟩
  · change (∑' i, B.indicator f i) = finiteExcess f s at hB
    change |∑' i, B.indicator f i| = finiteExcess f s
    rw [hB, abs_of_nonneg hp]
  · rintro _ ⟨C, rfl⟩
    have hcompl : Cᶜ.indicator f = fun i => f i - C.indicator f i := by
      funext i
      by_cases hi : i ∈ C <;> simp [Set.indicator, hi]
    have hsum : ∑' i, Cᶜ.indicator f i = -(∑' i, C.indicator f i) := by
      rw [hcompl, hf.tsum_sub (hf.indicator C), hzero, zero_sub]
    have ha := hupper (Set.mem_range_self C)
    have hc := hupper (Set.mem_range_self Cᶜ)
    rw [hsum] at hc
    rw [abs_le]
    exact ⟨by linarith, ha⟩

variable {n m d : ℕ}

/-- The ordinary event criterion includes arbitrary sets of count vectors.
The maximum is attained, and the absolute value also covers events whose
reference mass exceeds empirical mass. No restriction to the support
box is placed on the event. -/
theorem binTV_greatest (L : Schedule n) (π : Equiv.Perm (Fin n))
    (hn : 0 < n) (bin : Fin m → Fin d) :
    IsGreatest (Set.range fun B : Set (Fin d → ℕ) =>
      |(∑' x, B.indicator (cell L π bin) x) -
        (∑' x, B.indicator (productMass n bin) x)|) (binTV L π bin) := by
  classical
  let p := cell L π bin
  let q := productMass n bin
  let f := fun x : Fin d → ℕ => p x - q x
  let S := supportBox d m
  have hp : HasSum p 1 := cell_hasSum L π hn bin
  have hq : HasSum q 1 := productMass_hasSum n bin
  have hf : Summable f := hp.summable.sub hq.summable
  have hz : ∑' x, f x = 0 := by
    change (∑' x, (p x-q x)) = 0
    rw [hp.summable.tsum_sub hq.summable, hp.tsum_eq, hq.tsum_eq, sub_self]
  have hneg : ∀ x ∉ S, f x ≤ 0 := by
    intro x hx
    change cell L π bin x-productMass n bin x ≤ 0
    rw [cell_zero_outsideBox L π bin x hx]
    linarith [productMass_nonneg n bin x]
  have heq : (fun B : Set (Fin d → ℕ) => |∑' x, B.indicator f x|) =
      (fun B : Set (Fin d → ℕ) =>
        |(∑' x, B.indicator p x) - (∑' x, B.indicator q x)|) := by
    funext B
    have hi : B.indicator f = fun x => B.indicator p x - B.indicator q x := by
      funext x
      by_cases hx : x ∈ B <;> simp [Set.indicator, f, hx]
    rw [hi, (hp.summable.indicator B).tsum_sub (hq.summable.indicator B)]
  have hex : finiteExcess f S = binTV L π bin := by
    unfold finiteExcess S supportBox binTV
    rw [Finset.sum_map] <;> rfl
  have hg := finiteAbsExcess_greatest f S hf hneg hz
  rw [heq, hex] at hg
  exact hg

/-- Literal supremum form of the total-variation identity, for every
prefix assignment, including a zero-length prefix or empty tuple. -/
theorem binTV_eq_eventSup (L : Schedule n) (π : Equiv.Perm (Fin n))
    (hn : 0 < n) (bin : Fin m → Fin d) :
    binTV L π bin = sSup (Set.range fun B : Set (Fin d → ℕ) =>
      |(∑' x, B.indicator (cell L π bin) x) -
        (∑' x, B.indicator (productMass n bin) x)|) :=
  (binTV_greatest L π hn bin).csSup_eq.symm

/-- The proven uniform endpoint theorem, expressed directly in ordinary
event-supremum total variation instead of the positive-excess formula. -/
theorem empirical_eventSup_product_poisson :
    ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ (L : Schedule n) (bin : Fin n → Fin d),
        avg (fun π => sSup (Set.range fun B : Set (Fin d → ℕ) =>
          |(∑' x, B.indicator (cell L π bin) x) -
            (∑' x, B.indicator (productMass n bin) x)|)) ≤ ε := by
  intro d hd ε hε
  obtain ⟨N,hN,h⟩ := empirical_product_poisson d hd ε hε
  refine ⟨N,hN,fun n hn L bin => ?_⟩
  have hnpos : 0 < n := hN.trans_le hn
  have he (π : Equiv.Perm (Fin n)) :
      sSup (Set.range fun B : Set (Fin d → ℕ) =>
        |(∑' x, B.indicator (cell L π bin) x) -
          (∑' x, B.indicator (productMass n bin) x)|) = binTV L π bin :=
    (binTV_eq_eventSup L π hnpos bin).symm
  simp_rw [he]
  exact h n hn L bin

#print axioms binTV_greatest
#print axioms binTV_eq_eventSup
#print axioms empirical_eventSup_product_poisson
end
end FiniteGroupBirthday.Latin.Stronger.FiniteBins
