import Mathlib
import FiniteGroupBirthday.Latin.BonferroniKernel

open Filter Topology Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Exact
noncomputable section

theorem chooseShift (x j a : ℕ) :
    (x.choose j : ℝ) * ((x-j).choose a : ℝ) =
      (x.choose (j+a) : ℝ) * ((j+a).choose j : ℝ) := by
  have h := Nat.choose_mul (n:=x) (k:=j+a) (s:=j) (by omega)
  have hs : j+a-j = a := by omega
  rw [hs] at h
  exact_mod_cast h.symm

theorem twoCoeff (x y j k r : ℕ) :
    (x.choose j : ℝ) * (y.choose k : ℝ) * (((x-j)+(y-k)).choose r : ℝ) =
      ∑ p ∈ antidiagonal r,
        ((j+p.1).choose j : ℝ) * ((k+p.2).choose k : ℝ) *
        ((x.choose (j+p.1) : ℝ) * (y.choose (k+p.2) : ℝ)) := by
  rw [Nat.add_choose_eq]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  calc
    _ = ((x.choose j : ℝ) * ((x-j).choose p.1 : ℝ)) *
        ((y.choose k : ℝ) * ((y-k).choose p.2 : ℝ)) := by ring
    _ = _ := by rw [chooseShift, chooseShift]; ring

theorem exactIndicator (x y j k : ℕ) :
    (x.choose j : ℝ) * (y.choose k : ℝ) *
      (if (x-j)+(y-k)=0 then 1 else 0 : ℝ) =
      (if x=j ∧ y=k then 1 else 0 : ℝ) := by
  by_cases hx : x < j
  · have hn : ¬ (x=j ∧ y=k) := by omega
    simp [Nat.choose_eq_zero_of_lt hx, hn]
  by_cases hy : y < k
  · have hn : ¬ (x=j ∧ y=k) := by omega
    simp [Nat.choose_eq_zero_of_lt hy, hn]
  by_cases h : x=j ∧ y=k
  · obtain ⟨rfl,rfl⟩ := h
    simp
  · have hne : (x-j)+(y-k) ≠ 0 := by omega
    rw [if_neg hne, if_neg h, mul_zero]

variable {Ω : Type*} [Fintype Ω]

def mixed (w : Ω → ℝ) (X Y : Ω → ℕ) (a b : ℕ) : ℝ :=
  ∑ ω, w ω * ((X ω).choose a : ℝ) * ((Y ω).choose b : ℝ)

def coeff (w : Ω → ℝ) (X Y : Ω → ℕ) (j k r : ℕ) : ℝ :=
  ∑ ω, w ω * ∑ p ∈ antidiagonal r,
    ((j+p.1).choose j : ℝ) * ((k+p.2).choose k : ℝ) *
    (((X ω).choose (j+p.1) : ℝ) * ((Y ω).choose (k+p.2) : ℝ))

def exactPMF (w : Ω → ℝ) (X Y : Ω → ℕ) (j k : ℕ) : ℝ :=
  ∑ ω, w ω * (if X ω=j ∧ Y ω=k then 1 else 0 : ℝ)

def shiftW (w : Ω → ℝ) (X Y : Ω → ℕ) (j k : ℕ) (ω : Ω) : ℝ :=
  w ω * ((X ω).choose j : ℝ) * ((Y ω).choose k : ℝ)

def surplus (X Y : Ω → ℕ) (j k : ℕ) (ω : Ω) : ℕ :=
  (X ω-j)+(Y ω-k)

theorem coeff_expand (w : Ω → ℝ) (X Y : Ω → ℕ) (j k r : ℕ) :
    coeff w X Y j k r = ∑ p ∈ antidiagonal r,
      ((j+p.1).choose j : ℝ) * ((k+p.2).choose k : ℝ) *
      mixed w X Y (j+p.1) (k+p.2) := by
  unfold coeff mixed
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  ring

theorem shiftedMoment (w : Ω → ℝ) (X Y : Ω → ℕ) (j k r : ℕ) :
    LevLimit.moment (shiftW w X Y j k) (surplus X Y j k) r = coeff w X Y j k r := by
  unfold LevLimit.moment shiftW surplus coeff
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  calc
    _ = w ω * (((X ω).choose j : ℝ) * ((Y ω).choose k : ℝ) *
       (((X ω-j)+(Y ω-k)).choose r : ℝ)) := by ring
    _ = _ := by rw [twoCoeff]

theorem shiftedAbsence (w : Ω → ℝ) (X Y : Ω → ℕ) (j k : ℕ) :
    LevLimit.absence (shiftW w X Y j k) (surplus X Y j k) = exactPMF w X Y j k := by
  unfold LevLimit.absence shiftW surplus exactPMF
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  calc
    _ = w ω * (((X ω).choose j : ℝ) * ((Y ω).choose k : ℝ) *
        (if (X ω-j)+(Y ω-k)=0 then 1 else 0 : ℝ)) := by ring
    _ = _ := by rw [exactIndicator]

theorem exactPMF_remainder (w : Ω → ℝ) (X Y : Ω → ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (j k K : ℕ) :
    |(∑ r ∈ range (K+1), (-1:ℝ)^r * coeff w X Y j k r) - exactPMF w X Y j k|
      ≤ coeff w X Y j k (K+1) := by
  have hp : ∀ ω, 0 ≤ shiftW w X Y j k ω := by
    intro ω
    unfold shiftW
    exact mul_nonneg (mul_nonneg (hw ω) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  simpa only [shiftedMoment, shiftedAbsence] using
    LevLimit.integrated (shiftW w X Y j k) (surplus X Y j k) hp K

theorem weighted_exp_limit {ι : Type*} {l : Filter ι}
    (M : ι → ℕ → ℝ) (p : ι → ℝ) (C a : ℝ)
    (hM : ∀ k : ℕ, Tendsto (fun i => M i k) l (𝓝 (C * (a^k/(k.factorial:ℝ)))))
    (hB : ∀ K i, |(∑ k ∈ range (K+1), (-1:ℝ)^k * M i k) - p i| ≤ M i (K+1)) :
    Tendsto p l (𝓝 (C * Real.exp (-a))) := by
  let S := fun j : ℕ => C * ∑ k ∈ range j, (-a)^k/(k.factorial:ℝ)
  let R := fun j : ℕ => C * (a^j/(j.factorial:ℝ))
  have hs : Tendsto S atTop (𝓝 (C * Real.exp (-a))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-a : ℝ)).tendsto_sum_nat.const_mul C
  have hr : Tendsto R atTop (𝓝 0) := by
    simpa [R] using (NormedSpace.expSeries_div_summable a).tendsto_atTop_zero.const_mul C
  have ht (j : ℕ) : Tendsto (fun i => ∑ k ∈ range j, (-1:ℝ)^k * M i k) l (𝓝 (S j)) := by
    unfold S
    rw [Finset.mul_sum]
    refine tendsto_finset_sum _ (fun k _ => ?_)
    have hpow : (-a)^k = (-1:ℝ)^k * a^k := by rw [← mul_pow]; ring
    rw [hpow]
    convert (hM k).const_mul ((-1:ℝ)^k) using 1 <;> ring
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨j, hj, h⟩ := ((eventually_ge_atTop 1).and
      ((hs.sub hr).eventually (lt_mem_nhds (show b < C * Real.exp (-a) - 0 by simpa using hb)))).exists
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    filter_upwards [((ht (K+1)).sub (hM (K+1))).eventually (lt_mem_nhds h)] with i hi
    exact lt_of_lt_of_le hi (by linarith [(abs_le.mp (hB K i)).2])
  · intro b hb
    obtain ⟨j, hj, h⟩ := ((eventually_ge_atTop 1).and
      ((hs.add hr).eventually (gt_mem_nhds (show C * Real.exp (-a) + 0 < b by simpa using hb)))).exists
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    filter_upwards [((ht (K+1)).add (hM (K+1))).eventually (gt_mem_nhds h)] with i hi
    exact lt_of_le_of_lt (by linarith [(abs_le.mp (hB K i)).1]) hi

#print axioms exactPMF_remainder
#print axioms weighted_exp_limit
end
end FiniteGroupBirthday.Latin.Exact
