import FiniteGroupBirthday.Latin.Stronger.FiniteBinsCounting

/-! # Turning finite-vector binomial moments into joint atom probabilities

The finite weights may change with the underlying sample space and need not
be normalized. A weighted one-variable Bonferroni argument lets us replace
one binomial factor by an exact-count indicator while all other factors are
still nonnegative. Iterating avoids a multivariate inversion formula. -/

open Filter Topology Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.FiniteBins
noncomputable section
open Classical

def atomInd (x j : ℕ) : ℝ := if x = j then 1 else 0

private theorem atomInd_nonneg (x j : ℕ) : 0 ≤ atomInd x j := by
  unfold atomInd
  split_ifs <;> norm_num

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- One coordinate may be observed under a *subprobability* or any other
nonnegative finite weighting; the limiting mass C can be zero. -/
theorem weighted_atom_limit (w : (i : ι) → Ω i → ℝ)
    (X : (i : ι) → Ω i → ℕ) (hw : ∀ i ω, 0 ≤ w i ω)
    (C mean : ℝ)
    (h : ∀ k, Tendsto (fun i => LevLimit.moment (w i) (X i) k) l
      (𝓝 (C * MomentLimit.powerWeight mean k))) (j : ℕ) :
    Tendsto (fun i => ∑ ω, w i ω * atomInd (X i ω) j) l
      (𝓝 (C * poissonMass mean j)) := by
  let W := fun i (ω : Ω i) => w i ω * ((X i ω).choose j : ℝ)
  let Y := fun i (ω : Ω i) => X i ω - j
  have hw' : ∀ i ω, 0 ≤ W i ω := fun i ω => mul_nonneg (hw i ω) (Nat.cast_nonneg _)
  have hm (i : ι) (k : ℕ) :
      LevLimit.moment (W i) (Y i) k =
      ((j+k).choose j:ℝ) * LevLimit.moment (w i) (X i) (j+k) := by
    unfold LevLimit.moment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    dsimp [W,Y]
    rw [mul_assoc, Exact.chooseShift]
    ring
  have hobs (i : ι) : LevLimit.absence (W i) (Y i) =
      ∑ ω, w i ω * atomInd (X i ω) j := by
    unfold LevLimit.absence
    apply Finset.sum_congr rfl
    intro ω _
    dsimp [W,Y,atomInd]
    rcases lt_trichotomy (X i ω) j with hl | he | hg
    · simp [Nat.choose_eq_zero_of_lt hl, ne_of_lt hl]
    · simp [he]
    · have hne : X i ω - j ≠ 0 := by omega
      simp [hne, ne_of_gt hg]
  have hlim (k : ℕ) : Tendsto (fun i => LevLimit.moment (W i) (Y i) k) l
        (𝓝 ((C*MomentLimit.powerWeight mean j)*(mean^k/(k.factorial:ℝ)))) := by
    simp only [hm]
    have he : ((j+k).choose j:ℝ) * (C * MomentLimit.powerWeight mean (j+k)) =
        (C*MomentLimit.powerWeight mean j)*(mean^k/(k.factorial:ℝ)) := by
      rw [mul_left_comm, MomentLimit.shift_weight]
      unfold MomentLimit.powerWeight
      ring
    rw [← he]
    exact (h (j+k)).const_mul _
  have hh := Exact.weighted_exp_limit (fun i k => LevLimit.moment (W i) (Y i) k)
    (fun i => LevLimit.absence (W i) (Y i)) (C*MomentLimit.powerWeight mean j) mean
    hlim (fun K i => LevLimit.integrated (W i) (Y i) (hw' i) K)
  have hv : (C * MomentLimit.powerWeight mean j)*Real.exp (-mean) =
      C*poissonMass mean j := by
    unfold MomentLimit.powerWeight poissonMass
    ring
  simpa only [hobs,hv] using hh

private theorem prod_updated {B : Type*} [DecidableEq B]
    {s : Finset B} {b : B} (hb : b ∉ s) (f : B → ℕ → ℝ)
    (a : B → ℕ) (k : ℕ) :
    (∏ i ∈ insert b s, f i (Function.update a b k i)) =
       f b k * ∏ i ∈ s, f i (a i) := by
  rw [Finset.prod_insert hb,Function.update_self]
  apply congrArg (fun z : ℝ => f b k * z)
  apply Finset.prod_congr rfl
  intro i hi
  have hne : i ≠ b := fun h => hb (h ▸ hi)
  rw [Function.update_of_ne hne]

/-- Factorial moments determine joint atoms in any fixed finite number
of coordinates, including coordinates with limiting mean zero. Atoms of
all coordinates in s are tested jointly; there is no independence assumption
at finite i. -/
theorem vector_atom_limit {B : Type*} (s : Finset B)
    (X : (i : ι) → Ω i → B → ℕ) (μ : B → ℝ)
    (w : (i : ι) → Ω i → ℝ) (hw : ∀ i ω, 0 ≤ w i ω) (C : ℝ)
    (h : ∀ a : B → ℕ,
      Tendsto (fun i => ∑ ω, w i ω * ∏ b ∈ s, ((X i ω b).choose (a b) : ℝ)) l
        (𝓝 (C * ∏ b ∈ s, MomentLimit.powerWeight (μ b) (a b)))) (j : B → ℕ) :
    Tendsto (fun i => ∑ ω, w i ω * ∏ b ∈ s, atomInd (X i ω b) (j b)) l
      (𝓝 (C * ∏ b ∈ s, poissonMass (μ b) (j b))) := by
  classical
  induction s using Finset.induction_on generalizing w C with
  | empty => simpa only [Finset.prod_empty,mul_one] using h j
  | @insert b s hb ih =>
    let V := fun i (ω : Ω i) => w i ω * atomInd (X i ω b) (j b)
    have hV : ∀ i ω, 0 ≤ V i ω := fun i ω =>
      mul_nonneg (hw i ω) (atomInd_nonneg _ _)
    have hS (a : B → ℕ) :
        Tendsto (fun i => ∑ ω, V i ω * ∏ c ∈ s, ((X i ω c).choose (a c):ℝ)) l
          (𝓝 ((C*poissonMass (μ b) (j b)) * ∏ c ∈ s, MomentLimit.powerWeight (μ c) (a c))) := by
      let U := fun i (ω : Ω i) => w i ω * ∏ c ∈ s, ((X i ω c).choose (a c):ℝ)
      let D := C * ∏ c ∈ s, MomentLimit.powerWeight (μ c) (a c)
      have hU : ∀ i ω, 0 ≤ U i ω := fun i ω =>
        mul_nonneg (hw i ω) (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
      have hk (k : ℕ) :
          Tendsto (fun i => LevLimit.moment (U i) (fun ω => X i ω b) k) l
            (𝓝 (D * MomentLimit.powerWeight (μ b) k)) := by
        have h' := h (Function.update a b k)
        have hp (i : ι) (ω : Ω i) :
            (∏ c ∈ insert b s, ((X i ω c).choose (Function.update a b k c):ℝ)) =
              ((X i ω b).choose k:ℝ) * ∏ c ∈ s, ((X i ω c).choose (a c):ℝ) :=
          prod_updated hb (fun c r => ((X i ω c).choose r:ℝ)) a k
        simpa only [LevLimit.moment,U,D,hp,prod_updated hb,
          mul_assoc,mul_left_comm,mul_comm] using h'
      have ho := weighted_atom_limit U (fun i ω => X i ω b) hU D (μ b) hk (j b)
      simpa only [U,V,D,mul_assoc,mul_left_comm,mul_comm] using ho
    have finalStep := ih V hV (C*poissonMass (μ b) (j b)) hS
    simpa only [Finset.prod_insert hb,V,mul_assoc,mul_left_comm,mul_comm] using finalStep

end
end FiniteGroupBirthday.Latin.Stronger.FiniteBins
