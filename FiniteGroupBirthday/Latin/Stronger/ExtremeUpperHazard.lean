import FiniteGroupBirthday.Latin.Stronger.ExtremeUpper
import FiniteGroupBirthday.Latin.PathFactorization

/-! # Finite upper tails from sampling without replacement

Swapping the current position with a suffix position preserves the revealed
prefix. For a fixed ordering at most one of these swaps makes the next step
hit a prescribed state. Summation over this bijective action proves the sharp
one-step hazard upper bound with *any nonnegative prefix-measurable weight*.
Consequently the full generating function admits a multiplicative bound.
-/

namespace FiniteGroupBirthday.Latin.ExtremeUpper
open ConditionalReservoir
open scoped BigOperators

variable {n : ℕ}
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

def Agree (m : ℕ) (π τ : Order n) : Prop :=
  ∀ x : Fin n, x.val < m → π x = τ x

theorem state_congr_prefix (L : Schedule n) {π τ : Order n} (m : ℕ)
    (h : Agree m π τ) : stateAt L π m = stateAt L τ m := by
  rw [← PathFactorization.segment_zero L π m, ← PathFactorization.segment_zero L τ m]
  apply PathFactorization.segment_congr
  intro x _ hx
  exact h x (by simpa using hx)

theorem visits_congr_prefix (L : Schedule n) {π τ : Order n} (m : ℕ) (v : Fin n)
    (h : Agree m π τ) : visitCount L π m v = visitCount L τ m v := by
  classical
  unfold visitCount
  apply congrArg Finset.card
  ext j
  by_cases hj : j < m
  · have he := state_congr_prefix L (π := π) (τ := τ) (j+1)
                (fun x hx => h x (by omega))
    simp [Finset.mem_filter, hj, he]
  · simp [Finset.mem_filter, hj]

def laterSlot (i : Fin n) (j : Fin (n-i.val)) : Fin n :=
  ⟨i.val+j.val, by have := j.isLt; have := i.isLt; omega⟩

theorem later_inj (i : Fin n) : Function.Injective (laterSlot i) := by
  intro j k h
  have h' := congrArg Fin.val h
  change i.val+j.val = i.val+k.val at h'
  exact Fin.ext (by omega)

def swapOrders (i j : Fin n) : Equiv.Perm (Order n) where
  toFun π := (Equiv.swap i j).trans π
  invFun π := (Equiv.swap i j).trans π
  left_inv := by
    intro π
    apply Equiv.ext
    intro x
    change π (Equiv.swap i j (Equiv.swap i j x)) = π x
    rw [Equiv.swap_apply_self]
  right_inv := by
    intro π
    apply Equiv.ext
    intro x
    change π (Equiv.swap i j (Equiv.swap i j x)) = π x
    rw [Equiv.swap_apply_self]

theorem swap_agree (i : Fin n) (j : Fin (n-i.val)) (π : Order n) :
    Agree i.val (swapOrders i (laterSlot i j) π) π := by
  intro x hx
  change π (Equiv.swap i (laterSlot i j) x) = π x
  have hxi : x ≠ i := fun he => (ne_of_lt hx) (congrArg Fin.val he)
  have hxj : x ≠ laterSlot i j := by
    intro he
    have hf := congrArg Fin.val he
    change x.val = i.val+j.val at hf
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

theorem swapped_state (L : Schedule n) (i : Fin n) (j : Fin (n-i.val)) (π : Order n) :
    stateAt L (swapOrders i (laterSlot i j) π) (i.val+1) =
      (L.step i).row (stateAt L π i.val) (π (laterSlot i j)) := by
  have h := state_congr_prefix L i.val (swap_agree i j π)
  rw [stateAt, dif_pos i.isLt, h]
  change (L.step i).row (stateAt L π i.val)
    (π (Equiv.swap i (laterSlot i j) i)) = _
  rw [Equiv.swap_apply_left]

theorem weighted_next_hit (L : Schedule n) (i v : Fin n) (W : Order n → ℝ)
    (hW : ∀ π, 0 ≤ W π)
    (hpre : ∀ π τ, Agree i.val π τ → W π = W τ) :
    ((n-i.val : ℕ) : ℝ) *
      (∑ π : Order n, if stateAt L π (i.val+1) = v then W π else 0) ≤
      ∑ π : Order n, W π := by
  classical
  let f := fun π : Order n => if stateAt L π (i.val+1) = v then W π else 0
  have hpoint (π : Order n) :
      (∑ j : Fin (n-i.val), f (swapOrders i (laterSlot i j) π)) ≤ W π := by
    let H := fun j : Fin (n-i.val) => stateAt L (swapOrders i (laterSlot i j) π) (i.val+1) = v
    have hone {j k} (hj : H j) (hk : H k) : j = k := by
      apply later_inj i
      apply π.injective
      apply ((L.step i).row (stateAt L π i.val)).injective
      rw [← swapped_state L i j π, ← swapped_state L i k π]
      exact hj.trans hk.symm
    by_cases he : ∃ j, H j
    · obtain ⟨j,hj⟩ := he
      rw [Finset.sum_eq_single j]
      · have hw := hpre _ _ (swap_agree i j π)
        simp [f, show stateAt L (swapOrders i (laterSlot i j) π) (i.val+1) = v from hj, hw]
      · intro k _ hkj
        have hk : ¬ H k := fun h => hkj (hone h hj)
        exact if_neg hk
      · simp
    · have hz (j : Fin (n-i.val)) : f (swapOrders i (laterSlot i j) π) = 0 :=
        if_neg (fun h => he ⟨j,h⟩)
      simpa [hz] using hW π
  calc
    _ = ∑ _j : Fin (n-i.val), ∑ π : Order n, f π := by simp [f, nsmul_eq_mul]
    _ = ∑ j : Fin (n-i.val), ∑ π : Order n, f (swapOrders i (laterSlot i j) π) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (Equiv.sum_comp (swapOrders i (laterSlot i j)) f).symm
    _ = ∑ π : Order n, ∑ j : Fin (n-i.val), f (swapOrders i (laterSlot i j) π) :=
          Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun π _ => hpoint π)

/-- Unnormalized generating function; using sums here avoids carrying
    the constant number of permutations through each one-step inequality. -/
noncomputable def gen (L : Schedule n) (v : Fin n) (q : ℝ) (m : ℕ) : ℝ :=
  ∑ π : Order n, q^(visitCount L π m v)

theorem gen_step (L : Schedule n) (v : Fin n) (q : ℝ) (hq : 1 ≤ q)
    (i : Fin n) :
    gen L v q (i.val+1) ≤ gen L v q i.val * (1 + (q-1)/((n-i.val : ℕ):ℝ)) := by
  classical
  let W := fun π : Order n => q^(visitCount L π i.val v)
  let B := ∑ π : Order n, if stateAt L π (i.val+1) = v then W π else 0
  have hq0 : 0 ≤ q := by linarith
  have hB := weighted_next_hit L i v W (fun π => pow_nonneg hq0 _)
    (fun π τ h => congrArg (fun j : ℕ => q^j) (visits_congr_prefix L i.val v h))
  change ((n-i.val : ℕ):ℝ) * B ≤ gen L v q i.val at hB
  have hd : 0 < ((n-i.val : ℕ):ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt i.isLt)
  have hB' : B ≤ gen L v q i.val / ((n-i.val : ℕ):ℝ) :=
    (le_div_iff₀ hd).2 (by simpa [mul_comm] using hB)
  have hgen : gen L v q (i.val+1) = gen L v q i.val + (q-1)*B := by
    unfold gen B
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro π _
    rw [visits_succ]
    by_cases h : stateAt L π (i.val+1) = v
    · simp [mark,h,W,pow_succ] <;> ring
    · simp [mark,h,W]
  rw [hgen]
  calc
    _ ≤ gen L v q i.val + (q-1)*(gen L v q i.val / ((n-i.val : ℕ):ℝ)) :=
          add_le_add (le_refl (gen L v q i.val))
            (mul_le_mul_of_nonneg_left hB' (sub_nonneg.mpr hq))
    _ = _ := by ring

noncomputable def genBound (n m : ℕ) (q : ℝ) : ℝ :=
  ∏ t ∈ Finset.range m, (1 + (q-1)/((n-t : ℕ):ℝ))

theorem gen_le (L : Schedule n) (v : Fin n) (q : ℝ) (hq : 1 ≤ q)
    (m : ℕ) (hm : m ≤ n) :
    gen L v q m ≤ (Fintype.card (Order n) : ℝ) * genBound n m q := by
  induction m with
  | zero => simp [gen,genBound,visitCount]
  | succ m ih =>
    have hmn : m < n := by omega
    have hpos : 0 ≤ 1 + (q-1)/((n-m : ℕ):ℝ) :=
      add_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity))
    have hs := gen_step L v q hq ⟨m,hmn⟩
    calc
      _ ≤ _ := hs
      _ ≤ ((Fintype.card (Order n) : ℝ) * genBound n m q) *
           (1 + (q-1)/((n-m : ℕ):ℝ)) := mul_le_mul_of_nonneg_right (ih hmn.le) hpos
      _ = _ := by simp only [genBound, Finset.prod_range_succ]; ring

/-- A uniform, finite Chernoff bound for any deterministic start or target.
    Multiplying by q^k avoids any issue with dividing by a power. -/
theorem site_tail_le (L : Schedule n) (v : Fin n) (q : ℝ) (hq : 1 ≤ q)
    (m k : ℕ) (hm : m ≤ n) :
    freq (fun π : Order n => k ≤ visitCount L π m v) * q^k ≤ genBound n m q := by
  classical
  let P := fun π : Order n => k ≤ visitCount L π m v
  have hcard : 0 < (Fintype.card (Order n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Order n))
  have hq0 : 0 ≤ q := by linarith
  have hsum : (∑ π : Order n, (if P π then (1:ℝ) else 0)*q^k) ≤ gen L v q m := by
    unfold gen
    apply Finset.sum_le_sum
    intro π _
    by_cases h : P π
    · rw [if_pos h, one_mul]
      exact pow_le_pow_right₀ hq h
    · rw [if_neg h, zero_mul]
      exact pow_nonneg hq0 _
  have hg := gen_le L v q hq m hm
  change freq P * q^k ≤ _
  rw [JointHitReduction.freq_eq_avg]
  unfold BridgeStats.avg
  rw [Finset.card_univ, div_mul_eq_mul_div, Finset.sum_mul]
  exact (div_le_iff₀ hcard).2 (by simpa [mul_comm] using hsum.trans hg)

/-- Non-asymptotic two-cut estimate on the *actual* permutation walk.
The rigorous worst case for the reverse start costs n² rather than n. -/
theorem maximum_tail_le (L : Schedule n) (r b ℓ : ℕ) (hr : r ≤ n)
    (q u : ℝ) (hq : 1 ≤ q) (hu : 1 ≤ u) :
    freq (fun π : Order n => ∃ v, b+ℓ+1 < visitCount L π n v) ≤
      (n:ℝ) * (genBound n (n-r) q / q^(b+1)) +
      (n:ℝ)^2 * (genBound n r u / u^(ℓ+1)) := by
  have one (K : Schedule n) (v : Fin n) (z : ℝ) (hz : 1 ≤ z)
      (m k : ℕ) (hm : m ≤ n) :
      freq (fun π : Order n => k < visitCount K π m v) ≤ genBound n m z / z^(k+1) :=
    (le_div_iff₀ (pow_pos (by linarith : 0 < z) _)).2
      (site_tail_le K v z hz m (k+1) hm)
  refine (split_bad_frequency L r b ℓ hr).trans ?_
  apply add_le_add
  · calc
      _ ≤ ∑ _v : Fin n, genBound n (n-r) q / q^(b+1) :=
        Finset.sum_le_sum (fun v _ => one L v q hq (n-r) b (Nat.sub_le _ _))
      _ = _ := by simp [nsmul_eq_mul]
  · calc
      _ ≤ ∑ _xv : (Fin n × Fin n), genBound n r u / u^(ℓ+1) :=
        Finset.sum_le_sum (fun xv _ => one (backwardSchedule L xv.1) xv.2 u hu r ℓ hr)
      _ = _ := by simp [Fintype.card_prod, nsmul_eq_mul, pow_two]

#print axioms weighted_next_hit
#print axioms site_tail_le
#print axioms maximum_tail_le

end FiniteGroupBirthday.Latin.ExtremeUpper
