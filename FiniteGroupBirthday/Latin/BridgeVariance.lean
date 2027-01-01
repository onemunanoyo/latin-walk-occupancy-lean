import FiniteGroupBirthday.Latin.Restricted
import FiniteGroupBirthday.Latin.Covariance
import FiniteGroupBirthday.Latin.Smoothing

/-! Concrete first and second moments for the uniform fixed-size reservoir.
The restriction `6 ≤ m` ensures that even a union of two triple supports
has at most m colors. This covers the linear-size reservoirs eventually. -/
namespace FiniteGroupBirthday.Latin.BridgeStats
open FiniteGroupBirthday.Latin
open Finset
open scoped BigOperators

variable {S C : Type*} [Fintype C] [DecidableEq C] [DecidableEq S]

noncomputable def avg {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  (∑ i ∈ s, f i) / (s.card : ℝ)

def slice (C : Type*) [Fintype C] (m : ℕ) : Finset (Finset C) :=
  (univ : Finset C).powersetCard m

theorem slice_card (m : ℕ) : (slice C m).card = (Fintype.card C).choose m := by
  simp [slice, Finset.card_powersetCard]

theorem incl_bounds (m n k : ℕ) (hm : m ≤ n) (hk : k ≤ m) :
    0 ≤ inclRatio m n k ∧ inclRatio m n k ≤ 1 := by
  rw [inclRatio_choose m n k hm hk]
  have hD : (0:ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (hk.trans hm)
  constructor
  · positivity
  · apply (div_le_one hD).2
    exact_mod_cast Nat.choose_le_choose k hm

noncomputable def count (L₁ L₂ L₃ : LatinStep S C) (s t : S) (A : Finset C) : ℝ :=
  ((restricted L₁ L₂ L₃ s t A).card : ℝ)

variable (L₁ L₂ L₃ : LatinStep S C) (s t : S)

theorem first_moment (m : ℕ) (hm : m ≤ Fintype.card C) (h3 : 3 ≤ m) :
    avg (slice C m) (count L₁ L₂ L₃ s t) =
      ∑ p ∈ allBridges L₁ L₂ L₃ s t, inclRatio m (Fintype.card C) (colors3 p).card := by
  classical
  unfold avg count
  rw [slice_card]
  change (∑ A ∈ (univ : Finset C).powersetCard m,
    ((restricted L₁ L₂ L₃ s t A).card : ℝ)) / _ = _
  have he := sum_restricted_card_choose L₁ L₂ L₃ s t m h3
  have he' : (∑ A ∈ (univ : Finset C).powersetCard m,
      ((restricted L₁ L₂ L₃ s t A).card : ℝ)) =
    ∑ p ∈ allBridges L₁ L₂ L₃ s t,
      (Nat.choose (Fintype.card C - (colors3 p).card) (m-(colors3 p).card) : ℝ) := by
    exact_mod_cast he
  rw [he', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  have hk := (card_colors3_le p).trans h3
  rw [choose_ratio m (Fintype.card C) _ hm hk, inclRatio_choose m (Fintype.card C) _ hm hk]

theorem second_moment (m : ℕ) (hm : m ≤ Fintype.card C) (h6 : 6 ≤ m) :
    avg (slice C m) (fun A => (count L₁ L₂ L₃ s t A)^2) =
      ∑ p ∈ allBridges L₁ L₂ L₃ s t, ∑ q ∈ allBridges L₁ L₂ L₃ s t,
        inclRatio m (Fintype.card C) (colors3 p ∪ colors3 q).card := by
  classical
  let B := allBridges L₁ L₂ L₃ s t
  have hk (p q : C × C × C) : (colors3 p ∪ colors3 q).card ≤ m := by
    have h := Finset.card_union_le (colors3 p) (colors3 q)
    have hp := card_colors3_le p
    have hq := card_colors3_le q
    omega
  have h := sum_sq_restricted_choose (univ : Finset C) m B colors3
    (fun _ _ => Finset.subset_univ _) (fun p _ => hk p.1 p.2)
  have hh : (∑ A ∈ slice C m, (count L₁ L₂ L₃ s t A)^2) =
      ∑ p ∈ B.product B, (Nat.choose (Fintype.card C-(colors3 p.1 ∪ colors3 p.2).card)
        (m-(colors3 p.1 ∪ colors3 p.2).card) : ℝ) := by
    dsimp [slice,count,restricted,B]
    simp only [Finset.card_univ] at h
    exact_mod_cast h
  unfold avg
  rw [hh, slice_card, Finset.sum_div, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [choose_ratio m (Fintype.card C) _ hm (hk p q),
      inclRatio_choose m (Fintype.card C) _ hm (hk p q)]

/-- Paper (2), in the equivalent E[T²] − E[T]² form, with no
covariance or independence hypotheses. -/
theorem variance_bound (m : ℕ) (hm : m ≤ Fintype.card C) (h6 : 6 ≤ m) :
    avg (slice C m) (fun A => (count L₁ L₂ L₃ s t A)^2) -
      (avg (slice C m) (count L₁ L₂ L₃ s t))^2 ≤ 9*(Fintype.card C : ℝ)^3 := by
  classical
  let B := allBridges L₁ L₂ L₃ s t
  let w := fun p : C × C × C => inclRatio m (Fintype.card C) (colors3 p).card
  let z := fun p q : C × C × C =>
    inclRatio m (Fintype.card C) (colors3 p ∪ colors3 q).card
  have h3 : 3 ≤ m := by omega
  have hu (p q : C × C × C) : (colors3 p ∪ colors3 q).card ≤ m := by
    have h := Finset.card_union_le (colors3 p) (colors3 q)
    have h₁ := card_colors3_le p
    have h₂ := card_colors3_le q
    omega
  have hstep (p q : C × C × C) (hq : q ∈ B) :
      z p q - w p*w q ≤ if q ∈ overlapping L₁ L₂ L₃ s t p then (1:ℝ) else 0 := by
    by_cases hmem : q ∈ overlapping L₁ L₂ L₃ s t p
    · rw [if_pos hmem]
      have h₁ := (incl_bounds m (Fintype.card C) _ hm (hu p q)).2
      have h₂ := (incl_bounds m (Fintype.card C) _ hm ((card_colors3_le p).trans h3)).1
      have h₃ := (incl_bounds m (Fintype.card C) _ hm ((card_colors3_le q).trans h3)).1
      dsimp [z,w]
      exact (sub_le_self _ (mul_nonneg h₂ h₃)).trans h₁
    · rw [if_neg hmem, sub_nonpos]
      have hd : Disjoint (colors3 p) (colors3 q) := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        exact hmem ((mem_overlapping L₁ L₂ L₃ s t p q).2 ⟨hq, ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩⟩)
      have ha : (colors3 p).card+(colors3 q).card ≤ m := by
        rw [← Finset.card_union_of_disjoint hd]
        exact hu p q
      dsimp [z,w]
      rw [Finset.card_union_of_disjoint hd]
      exact incl_disjoint m (Fintype.card C) _ _ hm ha
  rw [second_moment L₁ L₂ L₃ s t m hm h6, first_moment L₁ L₂ L₃ s t m hm h3]
  change (∑ p ∈ B, ∑ q ∈ B, z p q) - (∑ p ∈ B, w p)^2 ≤ _
  calc
    _ = ∑ p ∈ B, ∑ q ∈ B, (z p q - w p*w q) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
    _ ≤ ∑ p ∈ B, ∑ q ∈ B, (if q ∈ overlapping L₁ L₂ L₃ s t p then (1:ℝ) else 0) := by
      exact Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q hq => hstep p q hq))
    _ ≤ ∑ p ∈ B, ((overlapping L₁ L₂ L₃ s t p).card : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      rw [Finset.sum_boole]
      exact_mod_cast Finset.card_le_card (show B.filter (fun q => q ∈ overlapping L₁ L₂ L₃ s t p) ⊆
          overlapping L₁ L₂ L₃ s t p from fun q hq => (Finset.mem_filter.mp hq).2)
    _ ≤ 9*(Fintype.card C : ℝ)^3 := by
      exact_mod_cast sum_card_overlapping L₁ L₂ L₃ s t

#print axioms first_moment
#print axioms second_moment
#print axioms variance_bound
end FiniteGroupBirthday.Latin.BridgeStats
