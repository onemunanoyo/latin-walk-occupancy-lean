import FiniteGroupBirthday.Latin.Stronger.FiniteBinsInteriorCell

/-! # Removing a suffix changes only sites it actually visited

Both histograms use the same schedule and the same full permutation.
A deterministic suffix of length n-m can change at most n-m site vectors.
No estimate of the law near the terminal forced step is used. -/
open Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.FiniteBins
noncomputable section
open Classical Empirical SiteMomentReduction

variable {n m d : ℕ}

def prefixBin (hm : m≤n) (bin : Fin n → Fin d) : Fin m → Fin d :=
  fun t => bin ⟨t.val,t.isLt.trans_le hm⟩

def suffixSites (L : Schedule n) (π : Equiv.Perm (Fin n)) (m : ℕ) : Finset (Fin n) :=
  univ.image (fun k : Fin (n-m) => stateAt L π ((m+k.val)+1))

theorem suffixSites_card (L : Schedule n) (π : Equiv.Perm (Fin n)) (m : ℕ) :
    (suffixSites L π m).card ≤ n-m := by
  unfold suffixSites
  exact (Finset.card_image_le).trans_eq (by simp)

/-- Outside the actual suffix range, every bin count is unchanged. -/
theorem frozen_visits (hm : m≤n) (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin n → Fin d) (s : Fin n) (hs : s ∉ suffixSites L π m) :
    visits L π bin s = visits L π (prefixBin hm bin) s := by
  classical
  have early (t : Fin n) (ht : stateAt L π (t.val+1) = s) : t.val < m := by
    by_contra! hlate
    let k : Fin (n-m) := ⟨t.val-m,by have := t.isLt; omega⟩
    have hindex : m+k.val=t.val := by dsimp [k]; omega
    exact hs (Finset.mem_image.mpr ⟨k,mem_univ _,by simpa only [hindex] using ht⟩)
  funext j
  unfold visits hitCard
  let A := {t : Fin n // bin t=j ∧ stateAt L π (t.val+1)=s}
  let B := {t : Fin m // prefixBin hm bin t=j ∧ stateAt L π (t.val+1)=s}
  let e : A ≃ B :=
    { toFun := fun t => ⟨⟨t.val.val,early t.val t.property.2⟩,t.property⟩
      invFun := fun t => ⟨⟨t.val.val,t.val.isLt.trans_le hm⟩,t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- hitCard used a classical instance before introducing this predicate.
  letI fA : Fintype A :=
    @Subtype.fintype (Fin n) (fun t => bin t=j ∧ stateAt L π (t.val+1)=s)
      (fun t => Classical.propDecidable _) (Fin.fintype n)
  letI fB : Fintype B :=
    @Subtype.fintype (Fin m) (fun t => prefixBin hm bin t=j ∧ stateAt L π (t.val+1)=s)
      (fun t => Classical.propDecidable _) (Fin.fintype m)
  exact @Fintype.card_congr A B fA fB e

/-- A single empirical cell changes by at most the fraction of changed
sites. This is pathwise, not a statement about expected changes. -/
theorem cell_prefix_error (hm : m≤n) (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin n → Fin d) (x : Fin d → ℕ) :
    |cell L π bin x - cell L π (prefixBin hm bin) x| ≤ ((n-m:ℕ):ℝ)/n := by
  classical
  let S := suffixSites L π m
  let U := cellHit L bin x π
  let V := cellHit L (prefixBin hm bin) x π
  let B := fun s : Fin n => if s∈S then (1:ℝ) else 0
  have point (s : Fin n) : |U s-V s| ≤ B s := by
    by_cases hs : s ∈ S
    · dsimp [U,V,cellHit,B]
      simp only [hs,if_true]
      split_ifs <;> norm_num
    · have he := frozen_visits hm L π bin s hs
      simp [U,V,cellHit,he,B,hs]
  have hplus := avg_mono (fun s => (le_abs_self _).trans (point s))
  have hminus := avg_mono (fun s => (show V s-U s ≤ B s from
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact point s)))
  rw [avg_sub] at hplus hminus
  have hB : avg B ≤ ((n-m:ℕ):ℝ)/n := by
    unfold avg
    rw [Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa [B] using (show (S.card:ℝ) ≤ ((n-m:ℕ):ℝ) by exact_mod_cast suffixSites_card L π m)
  change |avg U-avg V| ≤ _
  exact abs_le.mpr ⟨by linarith, hplus.trans hB⟩

/-- A fixed-time bin rate changes by at most the length fraction of the
discarded suffix. The denominator remains n on both prefixes. -/
theorem rate_prefix_error (hm : m≤n) (bin : Fin n → Fin d) (j : Fin d) :
    |rate n bin j - rate n (prefixBin hm bin) j| ≤ ((n-m:ℕ):ℝ)/n := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  let F := fun t : Fin (m+k) => if bin t=j then (1:ℝ) else 0
  have hsplit : ((univ.filter (fun t => bin t=j)).card:ℝ) =
      ((univ.filter (fun t => prefixBin hm bin t=j)).card:ℝ) +
      ∑ t : Fin k, F (Fin.natAdd m t) := by
    calc
      _ = ∑ t, F t := by simp [F]
      _ = _ := by
        rw [Fin.sum_univ_add]
        have hprefix (t : Fin m) : F (Fin.castAdd k t) =
            if prefixBin hm bin t = j then (1:ℝ) else 0 := rfl
        simp_rw [hprefix]
        simp
  have hrem : (∑ t : Fin k, F (Fin.natAdd m t)) ≤ k := by
    calc
      _ ≤ ∑ _t : Fin k, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        dsimp [F]
        split_ifs <;> norm_num
      _ = _ := by simp
  have hpos : 0 ≤ ∑ t : Fin k, F (Fin.natAdd m t) := by
    apply Finset.sum_nonneg
    intro t _
    dsimp [F]
    split_ifs <;> norm_num
  unfold rate
  rw [← sub_div,hsplit,add_sub_cancel_left,abs_div,abs_of_nonneg hpos,
    abs_of_nonneg (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa using hrem

private theorem product_delta {A : Type*} (S : Finset A) (u v : A → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc 0 1) (hv : ∀ i, v i ∈ Set.Icc 0 1)
    {e : ℝ} (he : 0≤e) (hd : ∀ i, |u i-v i| ≤ e) :
    |(∏ i ∈ S, u i)-(∏ i ∈ S, v i)| ≤ (S.card:ℝ)*e := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let U := ∏ k ∈ S, u k
    let V := ∏ k ∈ S, v k
    have hV0 : 0≤V := Finset.prod_nonneg (fun j _ => (hv j).1)
    have hV1 : V≤1 := Finset.prod_le_one (fun j _ => (hv j).1) (fun j _ => (hv j).2)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_succ]
    change |u i*U - v i*V| ≤ _
    calc
      _ = |u i*(U-V) + (u i-v i)*V| := by congr 1 <;> ring
      _ ≤ |u i*(U-V)| + |(u i-v i)*V| := abs_add_le _ _
      _ = u i * |U-V| + |u i-v i| * V := by
        rw [abs_mul,abs_mul,abs_of_nonneg (hu i).1,abs_of_nonneg hV0]
      _ ≤ 1*((S.card:ℝ)*e) + e*1 :=
        add_le_add (mul_le_mul (hu i).2 ih (abs_nonneg _) zero_le_one)
          (mul_le_mul (hd i) hV1 hV0 he)
      _ = _ := by ring

theorem productMass_prefix_error (hm : m≤n) (bin : Fin n → Fin d) (x : Fin d → ℕ) :
    |productMass n bin x-productMass n (prefixBin hm bin) x| ≤
      (d:ℝ)*(((n-m:ℕ):ℝ)/n) := by
  have unit (a : ℝ) (ha : 0≤a) (j : ℕ) : poissonMass a j ∈ Set.Icc 0 1 := by
    have h := poissonEvent_bounds a ha ({j}:Set ℕ)
    simpa [Set.mem_Icc,poissonEvent,Set.indicator] using h
  have h := product_delta univ (fun j => poissonMass (rate n bin j) (x j))
    (fun j => poissonMass (rate n (prefixBin hm bin) j) (x j))
    (fun j => unit _ (by unfold rate; positivity) _)
    (fun j => unit _ (by unfold rate; positivity) _) (e:=((n-m:ℕ):ℝ)/n) (by positivity)
    (fun j => by
      have hp := poissonEvent_abs_sub_le (rate n bin j) (rate n (prefixBin hm bin) j)
        (by unfold rate; positivity) (by unfold rate; positivity) ({x j}:Set ℕ)
      exact (by simpa [poissonEvent,Set.indicator] using hp :
        |poissonMass (rate n bin j) (x j)-poissonMass (rate n (prefixBin hm bin) j) (x j)| ≤
          |rate n bin j-rate n (prefixBin hm bin) j|).trans (rate_prefix_error hm bin j))
  simpa [productMass] using h

end
end FiniteGroupBirthday.Latin.Stronger.FiniteBins
