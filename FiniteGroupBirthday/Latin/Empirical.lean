import FiniteGroupBirthday.Latin.TV

/-! Finite empirical reduction. Expectations below range over every full permutation.
The bounds accept the one- and two-site error estimates explicitly; they do
not assert any unproved Poisson approximation. -/
noncomputable section
open scoped BigOperators
open Finset
namespace FiniteGroupBirthday.Latin.Empirical

def avg {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card A : ℝ)

theorem avg_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    avg (fun _ : A => c) = c := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card A))
  unfold avg
  rw [div_eq_iff hc]
  simp [nsmul_eq_mul, mul_comm]

theorem avg_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem avg_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_mul_left {A : Type*} [Fintype A] (c : ℝ) (f : A → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

theorem avg_mul_right {A : Type*} [Fintype A] (f : A → ℝ) (c : ℝ) :
    avg (fun x => f x * c) = avg f * c := by
  calc
    _ = avg (fun x => c * f x) := congrArg avg (funext (fun x => mul_comm (f x) c))
    _ = c * avg f := avg_mul_left _ _
    _ = _ := mul_comm _ _

theorem avg_swap {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  simp_rw [← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

theorem avg_finset_sum {A B : Type*} [Fintype A] (s : Finset B) (f : A → B → ℝ) :
    avg (fun a => ∑ b ∈ s, f a b) = ∑ b ∈ s, avg (fun a => f a b) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

theorem avg_product {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    avg (fun a => avg (fun b => f a * g b)) = avg f * avg g := by
  simp_rw [avg_mul_left]
  exact avg_mul_right _ _

/-- Second moment around a specified number; positivity is enforced explicitly. -/
theorem avg_abs_le_of_square {A : Type*} [Fintype A] [Nonempty A] (x : A → ℝ)
    {h : ℝ} (hh : 0 < h) (hm : avg (fun i => (x i)^2) ≤ h^2) :
    avg (fun i => |x i|) ≤ h := by
  have hb := avg_mono (f := fun i => (2*h)*|x i|)
    (g := fun i => (x i)^2 + h^2) (by
      intro i
      nlinarith [sq_nonneg (|x i| - h), sq_abs (x i)])
  rw [avg_mul_left, avg_add, avg_const] at hb
  nlinarith

variable {n : ℕ}
def hit (L : Schedule n) (m j : ℕ) (π : Equiv.Perm (Fin n)) (s : Fin n) : ℝ :=
  if visitCount L π m s = j then 1 else 0

def one (L : Schedule n) (m j : ℕ) (s : Fin n) : ℝ :=
  avg (fun π => hit L m j π s)

def two (L : Schedule n) (m j : ℕ) (s t : Fin n) : ℝ :=
  avg (fun π => hit L m j π s * hit L m j π t)

theorem histogram_eq_avg (L : Schedule n) (m j : ℕ) (π : Equiv.Perm (Fin n)) :
    histogramMass L π m j = avg (hit L m j π) := by
  classical
  unfold histogramMass avg hit
  rw [Fintype.card_fin, ← Finset.sum_filter]
  simp

theorem histogram_first (L : Schedule n) (m j : ℕ) :
    avg (fun π => histogramMass L π m j) = avg (one L m j) := by
  simp_rw [histogram_eq_avg]
  exact avg_swap _

theorem histogram_second (L : Schedule n) (m j : ℕ) :
    avg (fun π => (histogramMass L π m j)^2) =
      avg (fun s => avg (fun t => two L m j s t)) := by
  simp_rw [histogram_eq_avg, pow_two, ← avg_product]
  rw [avg_swap]
  apply congrArg avg
  funext s
  exact avg_swap _

/-- All pairs, including the diagonal, with the correct 1/n² weight. -/
theorem histogram_mse (L : Schedule n) (m j : ℕ) (p : ℝ) :
    avg (fun π => (histogramMass L π m j - p)^2) =
      avg (fun s => avg (fun t => two L m j s t)) -
      (2*p) * avg (one L m j) + p^2 := by
  have h : (fun π => (histogramMass L π m j - p)^2) =
    (fun π => (histogramMass L π m j)^2 - (2*p)*(histogramMass L π m j) + p^2) := by
    funext π; ring
  rw [h, avg_add, avg_sub, avg_mul_left, avg_const, histogram_first, histogram_second]

/-- Distinct-site pair errors do not constrain the diagonal. -/
theorem histogram_mse_le (L : Schedule n) (hn : 0 < n) (m j : ℕ)
    (p a b : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∀ s, |one L m j s-p| ≤ a)
    (h2 : ∀ s t, s ≠ t → |two L m j s t - p^2| ≤ b) :
    avg (fun π => (histogramMass L π m j-p)^2) ≤ 1/(n:ℝ) + b + 2*p*a := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hm1 : p-a ≤ avg (one L m j) := by
    rw [← avg_const (A:=Fin n) (p-a)]
    exact avg_mono (fun s => by linarith [(abs_le.mp (h1 s)).1])
  have hdiag (s : Fin n) : two L m j s s ≤ 1 := by
    unfold two
    rw [← avg_const (A:=Equiv.Perm (Fin n)) 1]
    apply avg_mono
    intro π
    unfold hit
    split_ifs <;> norm_num
  have hpairs (s t : Fin n) : two L m j s t ≤
      (if t=s then (1:ℝ) else 0) + (p^2+b) := by
    by_cases ht : t=s
    · subst t
      simp only [if_true]
      linarith [hdiag s, sq_nonneg p]
    · simp only [ht, if_false, zero_add]
      linarith [(abs_le.mp (h2 s t (Ne.symm ht))).2]
  have hm2 (s : Fin n) : avg (fun t => two L m j s t) ≤ 1/(n:ℝ) + (p^2+b) := by
    calc
      _ ≤ avg (fun t => (if t=s then (1:ℝ) else 0)+(p^2+b)) := avg_mono (hpairs s)
      _ = _ := by rw [avg_add, avg_const]; simp [avg]
  have hm2' := avg_mono hm2
  rw [avg_const] at hm2'
  rw [histogram_mse]
  have hx := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 2*p by positivity)
  linarith

theorem visit_total (L : Schedule n) (π : Equiv.Perm (Fin n)) (m : ℕ) :
    Histogram.total (visitCount L π m) = (m:ℝ) := by
  induction m with
  | zero => simp [Histogram.total, visitCount]
  | succ m ih => rw [visitCount_succ_eq_bump, Histogram.total_bump, ih, Nat.cast_succ]

/-- The finite tail of the empirical mass never exceeds m/(n(J+1)).
The Poisson tail need not be bounded separately when TV is expressed as
the excess of empirical mass over Poisson mass. -/
theorem histogram_tail (L : Schedule n) (π : Equiv.Perm (Fin n)) (hn : 0<n) (m J : ℕ) :
    (∑ j ∈ Finset.range (m+1), if J<j then histogramMass L π m j else 0)
      ≤ (m:ℝ)/((n:ℝ)*((J:ℝ)+1)) := by
  classical
  let B : Set ℕ := {k | J<k}
  have hz : ∀ j ∉ Finset.range (m+1), B.indicator (histogramMass L π m) j = 0 := by
    intro j hj
    have h : m < j := by simp only [Finset.mem_range] at hj; omega
    by_cases hb : j ∈ B <;> simp [Set.indicator, hb, histogramMass_zero_of_lt L π h]
  have he := histogramEvent_eq_normalizedMass L π m B
  rw [tsum_eq_sum hz] at he
  have ht := Histogram.histMass_tail_bound (visitCount L π m) J
  change ((J:ℝ)+1) * Histogram.histMass (visitCount L π m) B ≤
    Histogram.total (visitCount L π m) at ht
  rw [visit_total] at ht
  have hsum : (∑ j ∈ Finset.range (m+1), if J < j then histogramMass L π m j else 0) =
      ∑ j ∈ Finset.range (m+1), B.indicator (histogramMass L π m) j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : J < j <;> simp [B, Set.indicator, hj]
  rw [hsum, he]
  unfold Histogram.normalizedMass
  rw [Fintype.card_fin]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [div_le_div_iff₀ hn' (by positivity : 0 < (n:ℝ)*((J:ℝ)+1))]
  calc
    _ = (((J : ℝ) + 1) * Histogram.histMass (visitCount L π m) B) * (n : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht hn'.le

theorem histogramTV_truncate (L : Schedule n) (π : Equiv.Perm (Fin n))
    (hn : 0<n) (m J : ℕ) :
    histogramTV L π m ≤
      (∑ j ∈ Finset.range (J+1), |histogramMass L π m j - poissonMass ((m:ℝ)/n) j|) +
      (m:ℝ)/((n:ℝ)*((J:ℝ)+1)) := by
  classical
  let d : ℕ → ℝ := fun j => histogramMass L π m j - poissonMass ((m:ℝ)/n) j
  have hpoint (j : ℕ) : max (d j) 0 ≤
      (if j≤J then |d j| else 0) + (if J<j then histogramMass L π m j else 0) := by
    by_cases hj : j≤J
    · simp only [hj, not_lt_of_ge hj, if_false, if_true, add_zero]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · have hj' : J<j := lt_of_not_ge hj
      simp only [hj, hj', if_false, if_true, zero_add]
      apply max_le
      · dsimp [d]
        linarith [poissonMass_nonneg ((m:ℝ)/n) (by positivity) j]
      · exact histogramMass_nonneg L π m j
  have hhead : (∑ j ∈ Finset.range (m+1), if j≤J then |d j| else 0) ≤
      ∑ j ∈ Finset.range (J+1), |d j| := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
    · intro j _ _; exact abs_nonneg _
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), ((if j≤J then |d j| else 0) +
          (if J<j then histogramMass L π m j else 0)) :=
      Finset.sum_le_sum (fun j _ => hpoint j)
    _ = (∑ j ∈ Finset.range (m+1), if j≤J then |d j| else 0) +
        (∑ j ∈ Finset.range (m+1), if J<j then histogramMass L π m j else 0) :=
      Finset.sum_add_distrib
    _ ≤ _ := add_le_add hhead (histogram_tail L π hn m J)

theorem avgTV_le_of_cell_mse (L : Schedule n) (hn : 0<n) (m J : ℕ) (h : ℝ)
    (hh : 0<h) (hmse : ∀ j ≤ J, avg (fun π =>
      (histogramMass L π m j - poissonMass ((m:ℝ)/n) j)^2) ≤ h^2) :
    avg (fun π => histogramTV L π m) ≤ ((J:ℝ)+1)*h + (m:ℝ)/((n:ℝ)*((J:ℝ)+1)) := by
  have hx := avg_mono (fun π => histogramTV_truncate L π hn m J)
  rw [avg_add, avg_const, avg_finset_sum] at hx
  have hb : (∑ j ∈ Finset.range (J+1), avg (fun π =>
        |histogramMass L π m j - poissonMass ((m:ℝ)/n) j|)) ≤
        ∑ _j ∈ Finset.range (J+1), h := by
    apply Finset.sum_le_sum
    intro j hj
    exact avg_abs_le_of_square _ hh (hmse j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  calc
    _ ≤ _ := hx
    _ ≤ _ := add_le_add_left hb _
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_add]

#print axioms histogram_mse
#print axioms histogram_mse_le
#print axioms avgTV_le_of_cell_mse
end FiniteGroupBirthday.Latin.Empirical
end
