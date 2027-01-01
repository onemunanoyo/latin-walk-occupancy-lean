import FiniteGroupBirthday.Latin.Stronger.FiniteBinsEmpirical

/-! # Uniform joint tail for arbitrary deterministic bins

Outside the coordinate box [0,J]^d at least one coordinate exceeds J.
Its count is bounded by the unbinned count at the same site. Thus one
Markov bound suffices for the whole box, independently of its dimension. -/
open Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.FiniteBins
noncomputable section
open Classical Empirical SiteMomentReduction

variable {n m d : ℕ}

/-- Forget the bin label, without changing the positive-time convention. -/
theorem visits_le_unbinned (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin m → Fin d) (s : Fin n) (j : Fin d) :
    visits L π bin s j ≤ visitCount L π m s := by
  classical
  have hcount := hitCard_schedule (m:=m) L (Function.Embedding.refl (Fin n)) π s
  change hitCard (fun (q : Equiv.Perm (Fin n)) (i : Fin n) (t : Fin m) =>
    stateAt L q (t.val+1) = i) π s = visitCount L π m s at hcount
  rw [← hcount]
  unfold visits hitCard
  let A := {t : Fin m // bin t = j ∧ stateAt L π (t.val+1) = s}
  let B := {t : Fin m // stateAt L π (t.val+1) = s}
  let f : A → B := fun t => ⟨t.val,t.property.2⟩
  have hf : Function.Injective f := by
    intro a b h
    have hv : (f a).val = (f b).val := congrArg (fun t : B => t.val) h
    exact Subtype.ext hv
  -- Match the decision instances built into hitCard before specialization.
  letI fA : Fintype A :=
    @Subtype.fintype (Fin m) (fun t => bin t = j ∧ stateAt L π (t.val+1) = s)
      (fun t => Classical.propDecidable _) (Fin.fintype m)
  letI fB : Fintype B :=
    @Subtype.fintype (Fin m) (fun t => stateAt L π (t.val+1) = s)
      (fun t => Classical.propDecidable _) (Fin.fintype m)
  exact @Fintype.card_le_of_injective A B fA fB f hf

abbrev Box (d m : ℕ) := Fin d → Fin (m+1)

def unbox (x : Box d m) : Fin d → ℕ := fun j => (x j).val

theorem unbox_injective : Function.Injective (unbox (d:=d) (m:=m)) := by
  intro a b h
  funext j
  exact Fin.ext (congrFun h j)

/-- The finite vector occupied by a site. Its coordinates never exceed m. -/
def observed (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin m → Fin d) (s : Fin n) : Box d m := fun j =>
  ⟨visits L π bin s j, Nat.lt_succ_of_le ((visits_le_unbinned L π bin s j).trans
    (visitCount_le L π m s))⟩

private theorem observed_eq_iff (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin m → Fin d) (s : Fin n) (x : Box d m) :
    visits L π bin s = unbox x ↔ observed L π bin s = x := by
  change unbox (observed L π bin s) = unbox x ↔ _
  exact unbox_injective.eq_iff

theorem productMass_nonneg (n : ℕ) (bin : Fin m → Fin d) (x : Fin d → ℕ) :
    0 ≤ productMass n bin x := by
  apply Finset.prod_nonneg
  intro j _
  exact poissonMass_nonneg _ (by unfold rate; positivity) _

theorem cell_nonneg (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin m → Fin d) (x : Fin d → ℕ) :
    0 ≤ cell L π bin x := by
  unfold cell avg
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Nat.cast_nonneg _)

/-- Sum of the empirical mass on the complement of a finite coordinate
box, for each individual permutation, without a probabilistic premise. -/
theorem cell_tail (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin m → Fin d) (J : ℕ) :
    (∑ x ∈ univ.filter (fun x : Box d m => ¬ ∀ j, (x j).val ≤ J),
        cell L π bin (unbox x)) ≤ (m:ℝ)/(n:ℝ)/((J:ℝ)+1) := by
  classical
  let T := univ.filter (fun x : Box d m => ¬ ∀ j, (x j).val ≤ J)
  let V := fun s : Fin n => observed L π bin s
  have slot (s : Fin n) :
      (∑ x ∈ T, if visits L π bin s = unbox x then (1:ℝ) else 0) =
        if V s ∈ T then (1:ℝ) else 0 := by
    simp only [observed_eq_iff]
    simp [V]
  have point (s : Fin n) : (if V s ∈ T then (1:ℝ) else 0) ≤
        (visitCount L π m s:ℝ)/((J:ℝ)+1) := by
    split_ifs with hs
    · obtain ⟨j,hj⟩ : ∃ j, J < ((V s) j).val := by
        have h := (Finset.mem_filter.mp hs).2
        push_neg at h
        exact h
      have hle := visits_le_unbinned L π bin s j
      change J < visits L π bin s j at hj
      have hc : J+1 ≤ visitCount L π m s := by omega
      apply (le_div_iff₀ (by positivity)).2
      simpa using (show ((J+1:ℕ):ℝ) ≤ visitCount L π m s by exact_mod_cast hc)
    · positivity
  have hh := avg_mono (fun s => (slot s).le.trans (point s))
  change (∑ x ∈ T, avg (fun s => if visits L π bin s = unbox x then (1:ℝ) else 0)) ≤ _
  rw [← avg_finset_sum]
  refine hh.trans_eq ?_
  unfold avg
  rw [← Finset.sum_div,Fintype.card_fin]
  have ht := visit_total L π m
  change (∑ s, (visitCount L π m s:ℝ)) = (m:ℝ) at ht
  rw [ht]
  ring

/-- Deterministic positive-excess reduction to a finite set of head cells. -/
theorem binTV_truncate (L : Schedule n) (π : Equiv.Perm (Fin n))
    (bin : Fin m → Fin d) (J : ℕ) :
    binTV L π bin ≤
      (∑ x ∈ univ.filter (fun x : Box d m => ∀ j, (x j).val ≤ J),
        |cell L π bin (unbox x)-productMass n bin (unbox x)|) +
        (m:ℝ)/(n:ℝ)/((J:ℝ)+1) := by
  classical
  let H := fun x : Box d m => ∀ j, (x j).val ≤ J
  let P := fun x : Box d m => cell L π bin (unbox x)
  let Q := fun x : Box d m => productMass n bin (unbox x)
  let E := fun x : Box d m => max (P x-Q x) 0
  have hhead (x : Box d m) : E x ≤ |P x-Q x| :=
    max_le (le_abs_self _) (abs_nonneg _)
  have htail (x : Box d m) : E x ≤ P x :=
    max_le (sub_le_self _ (productMass_nonneg _ _ _)) (cell_nonneg _ _ _ _)
  change ∑ x, E x ≤ (∑ x ∈ univ.filter H, |P x-Q x|)+_
  calc
    _ = (∑ x ∈ univ.filter H, E x)+(∑ x ∈ univ.filter (fun x => ¬ H x), E x) :=
      by
        simp only [Finset.sum_filter]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : H x <;> simp [hx]
    _ ≤ (∑ x ∈ univ.filter H, |P x-Q x|)+(∑ x ∈ univ.filter (fun x => ¬ H x), P x) :=
      add_le_add (Finset.sum_le_sum (fun x _ => hhead x)) (Finset.sum_le_sum (fun x _ => htail x))
    _ ≤ _ := add_le_add le_rfl (cell_tail L π bin J)

/-- There are at most (J+1)^d cells to control, also when m<J. -/
theorem head_card_le (d m J : ℕ) :
    (univ.filter (fun x : Box d m => ∀ j, (x j).val ≤ J)).card ≤ (J+1)^d := by
  classical
  let S := univ.filter (fun x : Box d m => ∀ j, (x j).val ≤ J)
  let f : ↥S → Box d J := fun x j =>
    ⟨(x.val j).val, Nat.lt_succ_of_le ((mem_filter.mp x.property).2 j)⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext j
    have hv : (f x j).val = (f y j).val :=
      congrArg (fun u : Fin (J+1) => u.val) (congrFun h j)
    exact Fin.ext hv
  have h := Fintype.card_le_of_injective f hf
  simpa only [Box, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, S] using h

/-- Full empirical TV is controlled by one-site and two-site tests only
through the finite head-cell mean square errors; the remainder is pathwise. -/
theorem avg_binTV_le_of_cell_mse (L : Schedule n)
    (bin : Fin m → Fin d) (J : ℕ) {h : ℝ} (hh : 0<h)
    (hmse : ∀ x : Fin d → ℕ, (∀ j, x j ≤ J) →
      avg (fun π => (cell L π bin x - productMass n bin x)^2) ≤ h^2) :
    avg (fun π => binTV L π bin) ≤
      (((J+1)^d:ℕ):ℝ)*h + (m:ℝ)/(n:ℝ)/((J:ℝ)+1) := by
  classical
  let S := univ.filter (fun x : Box d m => ∀ j, (x j).val ≤ J)
  have hcut := avg_mono (fun π => binTV_truncate L π bin J)
  rw [avg_add,avg_const,avg_finset_sum] at hcut
  apply hcut.trans
  apply add_le_add_left
  calc
    _ ≤ ∑ _x ∈ S, h := by
      apply Finset.sum_le_sum
      intro x hx
      exact avg_abs_le_of_square _ hh (hmse (unbox x) (mem_filter.mp hx).2)
    _ = (S.card:ℝ)*h := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast head_card_le d m J) hh.le

end
end FiniteGroupBirthday.Latin.Stronger.FiniteBins
