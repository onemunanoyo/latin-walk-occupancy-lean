import FiniteGroupBirthday.Latin.Poisson
import FiniteGroupBirthday.Latin.Histogram

namespace FiniteGroupBirthday.Latin
open Set
variable {n : ℕ}

noncomputable def positiveExcess (f : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  ∑ i ∈ s, max (f i) 0

theorem positiveExcess_greatest (f : ℕ → ℝ) (s : Finset ℕ)
    (hf : Summable f) (hneg : ∀ i ∉ s, f i ≤ 0) :
    IsGreatest (Set.range fun B : Set ℕ => ∑' i, B.indicator f i)
      (positiveExcess f s) := by
  classical
  let g : ℕ → ℝ := fun i => if i ∈ s then max (f i) 0 else 0
  have hg : Summable g := summable_of_ne_finset_zero (s := s) (by
    intro i hi; simp [g, hi])
  have hgsum : ∑' i, g i = positiveExcess f s := by
    unfold positiveExcess
    rw [tsum_eq_sum (s := s) (by intro i hi; simp [g, hi])]
    apply Finset.sum_congr rfl
    intro i hi
    simp [g, hi]
  refine ⟨?_, ?_⟩
  · let B : Set ℕ := {i | i ∈ s ∧ 0 < f i}
    refine ⟨B, ?_⟩
    have heq : B.indicator f = g := by
      funext i
      by_cases hs : i ∈ s
      · by_cases hp : 0 < f i
        · simp [B, g, Set.indicator, hs, hp, max_eq_left hp.le]
        · simp [B, g, Set.indicator, hs, hp, max_eq_right (le_of_not_gt hp)]
      · simp [B, g, Set.indicator, hs]
    change (∑' i, B.indicator f i) = positiveExcess f s
    rw [heq, hgsum]
  · rintro _ ⟨B, rfl⟩
    rw [← hgsum]
    apply (hf.indicator B).tsum_le_tsum _ hg
    intro i
    by_cases hs : i ∈ s
    · by_cases hB : i ∈ B <;> simp [g, Set.indicator, hs, hB]
    · by_cases hB : i ∈ B <;> simp [g, Set.indicator, hs, hB, hneg i hs]

theorem positiveExcess_abs_greatest (f : ℕ → ℝ) (s : Finset ℕ)
    (hf : Summable f) (hneg : ∀ i ∉ s, f i ≤ 0)
    (hzero : ∑' i, f i = 0) :
    IsGreatest (Set.range fun B : Set ℕ => |∑' i, B.indicator f i|)
      (positiveExcess f s) := by
  classical
  obtain ⟨⟨B, hB⟩, hupper⟩ := positiveExcess_greatest f s hf hneg
  have hp : 0 ≤ positiveExcess f s := by
    unfold positiveExcess
    exact Finset.sum_nonneg (fun i _ => le_max_right _ _)
  refine ⟨⟨B, ?_⟩, ?_⟩
  · change (∑' i, B.indicator f i) = positiveExcess f s at hB
    change |∑' i, B.indicator f i| = positiveExcess f s
    rw [hB, abs_of_nonneg hp]
  · rintro _ ⟨A, rfl⟩
    have hcompl : Aᶜ.indicator f = fun i => f i - A.indicator f i := by
      funext i
      by_cases hi : i ∈ A <;> simp [Set.indicator, hi]
    have hsum : ∑' i, Aᶜ.indicator f i = -(∑' i, A.indicator f i) := by
      rw [hcompl, hf.tsum_sub (hf.indicator A), hzero, zero_sub]
    have ha := hupper (Set.mem_range_self A)
    have hc := hupper (Set.mem_range_self Aᶜ)
    rw [hsum] at hc
    rw [abs_le]
    exact ⟨by linarith, ha⟩

theorem visitCount_le (L : Schedule n) (π : Equiv.Perm (Fin n)) (m : ℕ) (s : Fin n) :
    visitCount L π m s ≤ m := by
  classical
  unfold visitCount
  simpa using Finset.card_filter_le (Finset.range m) (fun k => stateAt L π (k+1)=s)

theorem histogramMass_nonneg (L : Schedule n) (π : Equiv.Perm (Fin n)) (m j : ℕ) :
    0 ≤ histogramMass L π m j := by unfold histogramMass; positivity

theorem histogramMass_zero_of_lt (L : Schedule n) (π : Equiv.Perm (Fin n))
    {m j : ℕ} (hj : m < j) : histogramMass L π m j = 0 := by
  classical
  unfold histogramMass
  have he : Finset.univ.filter (fun s : Fin n => visitCount L π m s = j) = ∅ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact ne_of_lt ((visitCount_le L π m s).trans_lt hj)
  simp [he]

theorem histogramMass_sum (L : Schedule n) (π : Equiv.Perm (Fin n)) (hn : 0 < n) (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), histogramMass L π m j = 1 := by
  classical
  unfold histogramMass
  rw [← Finset.sum_div]
  apply (div_eq_iff (by positivity : (n : ℝ) ≠ 0)).2
  rw [one_mul]
  calc
    _ = ∑ j ∈ Finset.range (m+1), ∑ s : Fin n,
        if visitCount L π m s = j then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ s : Fin n, ∑ j ∈ Finset.range (m+1),
        if visitCount L π m s = j then (1 : ℝ) else 0 := by rw [Finset.sum_comm]
    _ = ∑ s : Fin n, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro s _
      calc
        _ = (if visitCount L π m s = visitCount L π m s then (1 : ℝ) else 0) := by
          apply Finset.sum_eq_single (visitCount L π m s)
          · intro j _ hne
            simp [Ne.symm hne]
          · intro h
            exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (visitCount_le L π m s))))
        _ = _ := by simp
    _ = _ := by simp

theorem histogramMass_hasSum (L : Schedule n) (π : Equiv.Perm (Fin n))
    (hn : 0 < n) (m : ℕ) : HasSum (histogramMass L π m) 1 := by
  classical
  have hz : ∀ j ∉ Finset.range (m+1), histogramMass L π m j = 0 := by
    intro j hj
    apply histogramMass_zero_of_lt L π
    simp only [Finset.mem_range] at hj
    omega
  rw [← histogramMass_sum L π hn m]
  exact hasSum_sum_of_ne_finset_zero hz

theorem histogramTV_greatest (L : Schedule n) (π : Equiv.Perm (Fin n))
    (hn : 0 < n) (m : ℕ) :
    IsGreatest (Set.range fun B : Set ℕ =>
      |(∑' j, B.indicator (histogramMass L π m) j) -
        poissonEvent ((m:ℝ)/n) B|) (histogramTV L π m) := by
  classical
  let p := histogramMass L π m
  let q := poissonMass ((m:ℝ)/n)
  let f : ℕ → ℝ := fun j => p j - q j
  have ha : 0 ≤ (m : ℝ) / n := by positivity
  have hp : HasSum p 1 := histogramMass_hasSum L π hn m
  have hq : HasSum q 1 := poissonMass_hasSum _ ha
  have hf : Summable f := hp.summable.sub hq.summable
  have hz : ∑' j, f j = 0 := by
    change (∑' j : ℕ, (p j - q j)) = 0
    rw [hp.summable.tsum_sub hq.summable, hp.tsum_eq, hq.tsum_eq, sub_self]
  have hneg : ∀ j ∉ Finset.range (m+1), f j ≤ 0 := by
    intro j hj
    have hmj : m < j := by simp only [Finset.mem_range] at hj; omega
    change histogramMass L π m j - poissonMass ((m:ℝ)/n) j ≤ 0
    rw [histogramMass_zero_of_lt L π hmj]
    linarith [poissonMass_nonneg ((m:ℝ)/n) ha j]
  have heq : (fun B : Set ℕ => |∑' j, B.indicator f j|) =
      (fun B : Set ℕ => |(∑' j, B.indicator p j) - ∑' j, B.indicator q j|) := by
    funext B
    have hB : B.indicator f = fun j => B.indicator p j - B.indicator q j := by
      funext j
      by_cases hj : j ∈ B <;> simp [Set.indicator, f, hj]
    rw [hB, (hp.summable.indicator B).tsum_sub (hq.summable.indicator B)]
  change IsGreatest (Set.range fun B : Set ℕ =>
      |(∑' j, B.indicator p j) - ∑' j, B.indicator q j|)
    (positiveExcess f (Finset.range (m+1)))
  rw [← heq]
  exact positiveExcess_abs_greatest f (Finset.range (m+1)) hf hneg hz

theorem visitCount_succ_eq_bump (L : Schedule n) (π : Equiv.Perm (Fin n)) (m : ℕ) :
    visitCount L π (m+1) = Histogram.bump (visitCount L π m) (stateAt L π (m+1)) := by
  classical
  funext s
  unfold visitCount Histogram.bump
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : stateAt L π (m+1) = s
  · have hm : m ∉ (Finset.range m).filter (fun k => stateAt L π (k+1) = s) := by simp
    simp only [if_pos h, if_pos h.symm, Finset.card_insert_of_notMem hm]
  · have hh : s ≠ stateAt L π (m+1) := Ne.symm h
    simp [h, hh]

theorem greatest_abs_range_lipschitz {T : Type*} (f g : T → ℝ) (u v d : ℝ)
    (hu : IsGreatest (Set.range fun x => |f x|) u)
    (hv : IsGreatest (Set.range fun x => |g x|) v)
    (hd : ∀ x, |f x - g x| ≤ d) : |u-v| ≤ d := by
  have huv : u ≤ v+d := by
    obtain ⟨x,hx⟩ := hu.1
    calc
      u = |f x| := hx.symm
      _ = |g x + (f x-g x)| := by congr 1 <;> ring
      _ ≤ |g x| + |f x-g x| := abs_add_le _ _
      _ ≤ _ := add_le_add (hv.2 (Set.mem_range_self x)) (hd x)
  have hvu : v ≤ u+d := by
    obtain ⟨x,hx⟩ := hv.1
    calc
      v = |g x| := hx.symm
      _ = |f x + (g x-f x)| := by congr 1 <;> ring
      _ ≤ |f x| + |g x-f x| := abs_add_le _ _
      _ ≤ _ := add_le_add (hu.2 (Set.mem_range_self x)) (by rw [abs_sub_comm]; exact hd x)
  rw [abs_le]
  constructor <;> linarith

theorem histogramEvent_eq_normalizedMass (L : Schedule n) (π : Equiv.Perm (Fin n))
    (m : ℕ) (B : Set ℕ) :
    (∑' j, B.indicator (histogramMass L π m) j) =
      Histogram.normalizedMass (visitCount L π m) B := by
  classical
  have hz : ∀ j ∉ Finset.range (m+1), B.indicator (histogramMass L π m) j = 0 := by
    intro j hj
    have hmj : m < j := by simp only [Finset.mem_range] at hj; omega
    by_cases hB : j ∈ B <;> simp [Set.indicator, hB, histogramMass_zero_of_lt L π hmj]
  rw [tsum_eq_sum hz]
  unfold Histogram.normalizedMass Histogram.histMass
  simp only [Fintype.card_fin]
  calc
    _ = (∑ j ∈ Finset.range (m+1), ∑ s : Fin n,
        if visitCount L π m s = j ∧ j ∈ B then (1:ℝ) else 0) / n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ B
      · simp only [Set.indicator, hj, if_true, and_true]
        unfold histogramMass
        apply congrArg (fun x : ℝ => x / (n:ℝ))
        rw [← Finset.sum_filter]
        simp
      · simp [Set.indicator, hj]
    _ = (∑ s : Fin n, ∑ j ∈ Finset.range (m+1),
        if visitCount L π m s = j ∧ j ∈ B then (1:ℝ) else 0) / n := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply congrArg (fun x : ℝ => x / (n:ℝ))
      apply Finset.sum_congr rfl
      intro s _
      calc
        _ = (if visitCount L π m s = visitCount L π m s ∧ visitCount L π m s ∈ B
             then (1:ℝ) else 0) := by
          apply Finset.sum_eq_single (visitCount L π m s)
          · intro j _ hj
            simp [Ne.symm hj]
          · intro h
            exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (visitCount_le L π m s))))
        _ = _ := by simp

theorem histogramEvent_step (L : Schedule n) (π : Equiv.Perm (Fin n))
    (hn : 0 < n) (m : ℕ) (B : Set ℕ) :
    |(∑' j, B.indicator (histogramMass L π (m+1)) j) -
      ∑' j, B.indicator (histogramMass L π m) j| ≤ 1 / (n : ℝ) := by
  rw [histogramEvent_eq_normalizedMass, histogramEvent_eq_normalizedMass,
    visitCount_succ_eq_bump]
  unfold Histogram.normalizedMass
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card (Fin n) : ℝ))]
  simp only [Fintype.card_fin]
  exact div_le_div_of_nonneg_right (Histogram.histMass_bump_abs_le _ _ _) (by positivity)

theorem histogramTV_one_step (L : Schedule n) (π : Equiv.Perm (Fin n))
    (hn : 0 < n) (m : ℕ) :
    |histogramTV L π (m+1)-histogramTV L π m| ≤ 2/(n:ℝ) := by
  let f : Set ℕ → ℝ := fun B =>
    (∑' j, B.indicator (histogramMass L π (m+1)) j) - poissonEvent (((m+1:ℕ):ℝ)/n) B
  let g : Set ℕ → ℝ := fun B =>
    (∑' j, B.indicator (histogramMass L π m) j) - poissonEvent ((m:ℝ)/n) B
  apply greatest_abs_range_lipschitz f g _ _ _
    (histogramTV_greatest L π hn (m+1)) (histogramTV_greatest L π hn m)
  intro B
  have h := histogramEvent_step L π hn m B
  have hp := poissonEvent_abs_sub_le (((m+1:ℕ):ℝ)/n) ((m:ℝ)/n) (by positivity) (by positivity) B
  have hdiff : (((m+1:ℕ):ℝ)/n) - (m:ℝ)/n = 1/(n:ℝ) := by
    rw [Nat.cast_succ, add_div]
    ring
  rw [hdiff, abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ))] at hp
  unfold f g
  have heq : ((∑' j, B.indicator (histogramMass L π (m+1)) j) -
      poissonEvent (((m+1:ℕ):ℝ)/n) B) -
    ((∑' j, B.indicator (histogramMass L π m) j) -
      poissonEvent ((m:ℝ)/n) B) =
    ((∑' j, B.indicator (histogramMass L π (m+1)) j) -
      ∑' j, B.indicator (histogramMass L π m) j) -
    (poissonEvent (((m+1:ℕ):ℝ)/n) B - poissonEvent ((m:ℝ)/n) B) := by ring
  have habs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    calc
      |a - b| = |a + (-b)| := by rw [sub_eq_add_neg]
      _ ≤ |a| + |-b| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  rw [heq]
  calc
    _ ≤ 1 / (n : ℝ) + 1 / (n : ℝ) :=
      (habs _ _).trans (add_le_add h hp)
    _ = _ := by ring

#print axioms histogramEvent_eq_normalizedMass
#print axioms histogramTV_one_step
#print axioms positiveExcess_abs_greatest
#print axioms histogramMass_hasSum
#print axioms histogramTV_greatest
#print axioms visitCount_succ_eq_bump
#print axioms greatest_abs_range_lipschitz
end FiniteGroupBirthday.Latin
