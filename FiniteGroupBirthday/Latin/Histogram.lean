import Mathlib

namespace FiniteGroupBirthday.Latin.Histogram

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def histMass (u : S → ℕ) (B : Set ℕ) : ℝ := by
  classical
  exact ∑ x : S, if u x ∈ B then 1 else 0

def bump (u : S → ℕ) (a : S) : S → ℕ :=
  fun x => if x = a then u x + 1 else u x

theorem histMass_bump_abs_le (u : S → ℕ) (a : S) (B : Set ℕ) :
    |histMass (bump u a) B - histMass u B| ≤ 1 := by
  classical
  have h : histMass (bump u a) B - histMass u B =
      (if u a + 1 ∈ B then (1 : ℝ) else 0) -
        (if u a ∈ B then (1 : ℝ) else 0) := by
    unfold histMass
    rw [← Finset.sum_sub_distrib]
    calc
      _ = (if bump u a a ∈ B then (1 : ℝ) else 0) -
          (if u a ∈ B then (1 : ℝ) else 0) := by
        apply Finset.sum_eq_single a
        · intro b _ hba
          simp [bump, hba]
        · simp
      _ = _ := by simp [bump]
  rw [h]
  split_ifs <;> norm_num

theorem histMass_foldl_abs_le (xs : List S) (u : S → ℕ) (B : Set ℕ) :
    |histMass (xs.foldl bump u) B - histMass u B| ≤ (xs.length : ℝ) := by
  induction xs generalizing u with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.cast_succ]
    calc
      _ = |(histMass (xs.foldl bump (bump u a)) B - histMass (bump u a) B) +
          (histMass (bump u a) B - histMass u B)| := by congr 1 <;> ring
      _ ≤ |histMass (xs.foldl bump (bump u a)) B - histMass (bump u a) B| +
          |histMass (bump u a) B - histMass u B| := abs_add_le _ _
      _ ≤ (xs.length : ℝ) + 1 :=
        add_le_add (ih (bump u a)) (histMass_bump_abs_le u a B)

noncomputable def occupied (u : S → ℕ) : ℝ :=
  histMass u ({0}ᶜ : Set ℕ)

theorem histMass_zero_add_occupied (u : S → ℕ) :
    histMass u ({0} : Set ℕ) + occupied u = (Fintype.card S : ℝ) := by
  classical
  unfold occupied histMass
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ x : S, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : u x = 0 <;> simp [hx]
    _ = _ := by simp

theorem histMass_tail_bound (u : S → ℕ) (J : ℕ) :
    ((J : ℝ) + 1) * histMass u {j | J < j} ≤ ∑ x : S, (u x : ℝ) := by
  classical
  unfold histMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : J < u x
  · simp only [Set.mem_setOf_eq, h, if_true, mul_one]
    exact_mod_cast (show J + 1 ≤ u x by omega)
  · simp only [Set.mem_setOf_eq, h, if_false, mul_zero]
    positivity

noncomputable def total (u : S → ℕ) : ℝ := ∑ x : S, (u x : ℝ)

theorem total_bump (u : S → ℕ) (a : S) :
    total (bump u a) = total u + 1 := by
  classical
  have h : total (bump u a) - total u = 1 := by
    unfold total
    rw [← Finset.sum_sub_distrib]
    calc
      _ = (bump u a a : ℝ) - (u a : ℝ) := by
        apply Finset.sum_eq_single a
        · intro b _ hba
          simp [bump, hba]
        · simp
      _ = _ := by simp [bump, Nat.cast_add]
  linarith

theorem total_foldl (xs : List S) (u : S → ℕ) :
    total (xs.foldl bump u) = total u + (xs.length : ℝ) := by
  induction xs generalizing u with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.cast_succ]
    rw [ih, total_bump]
    ring

noncomputable def normalizedMass (u : S → ℕ) (B : Set ℕ) : ℝ :=
  histMass u B / (Fintype.card S : ℝ)

theorem normalizedMass_foldl_abs_le [Nonempty S]
    (xs : List S) (u : S → ℕ) (B : Set ℕ) :
    |normalizedMass (xs.foldl bump u) B - normalizedMass u B| ≤
      (xs.length : ℝ) / (Fintype.card S : ℝ) := by
  unfold normalizedMass
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card S : ℝ))]
  exact div_le_div_of_nonneg_right (histMass_foldl_abs_le xs u B) (by positivity)

theorem normalizedMass_append_abs_le [Nonempty S]
    (xs ys : List S) (u : S → ℕ) (B : Set ℕ) :
    |normalizedMass ((xs ++ ys).foldl bump u) B -
      normalizedMass (xs.foldl bump u) B| ≤
      (ys.length : ℝ) / (Fintype.card S : ℝ) := by
  rw [List.foldl_append]
  exact normalizedMass_foldl_abs_le ys (xs.foldl bump u) B

theorem bump_ne_zero_iff (u : S → ℕ) (a b : S) :
    bump u b a ≠ 0 ↔ u a ≠ 0 ∨ a = b := by
  by_cases h : a = b <;> simp [bump, h]

theorem foldl_bump_ne_zero_iff (xs : List S) (u : S → ℕ) (a : S) :
    xs.foldl bump u a ≠ 0 ↔ u a ≠ 0 ∨ a ∈ xs := by
  induction xs generalizing u with
  | nil => simp
  | cons b xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih, bump_ne_zero_iff]
    tauto

theorem occupied_from_zero (xs : List S) :
    occupied (xs.foldl bump (fun _ => 0)) = (xs.toFinset.card : ℝ) := by
  classical
  unfold occupied histMass
  calc
    _ = ∑ x : S, if x ∈ xs.toFinset then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      have h : xs.foldl bump (fun _ : S => 0) x ≠ 0 ↔ x ∈ xs.toFinset := by
        simpa using (foldl_bump_ne_zero_iff xs (fun _ : S => 0) x)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, h]
    _ = _ := by
      rw [← Finset.sum_filter]
      have h : Finset.univ.filter (fun x : S => x ∈ xs.toFinset) = xs.toFinset := by
        ext x
        simp
      rw [h]
      simp

#print axioms histMass_bump_abs_le
#print axioms histMass_foldl_abs_le
#print axioms histMass_zero_add_occupied
#print axioms histMass_tail_bound
#print axioms total_bump
#print axioms total_foldl
#print axioms normalizedMass_append_abs_le
#print axioms occupied_from_zero

end FiniteGroupBirthday.Latin.Histogram
