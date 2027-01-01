import FiniteGroupBirthday.Latin.MixedMoments
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fin.SuccPred

/-! Exact ordered-slot count and a uniform short-spacing count.
An allocation e : Fin r ↪ Fin m numbers the slots, not the sites.
Slot k represents positive time k+1: the early exception is therefore
e i < 3, not e i < 4. Spacing less than 4 includes gaps 1,2,3.
The empty allocation is covered separately by card_alloc. -/

open Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.SeparatedTimes
noncomputable section
open Classical

abbrev Alloc (r m : ℕ) := Fin r ↪ Fin m

theorem card_alloc (r m : ℕ) : Fintype.card (Alloc r m) = m.descFactorial r := by
  rw [Fintype.card_embedding_eq]
  simp

abbrev Slots {I : Type*} (a : I → ℕ) := Σ i : I, Fin (a i)

/-- Exact count before forgetting the order within each label. -/
theorem card_labelled {I : Type*} [Fintype I] (a : I → ℕ) (m : ℕ) :
    Fintype.card (Slots a ↪ Fin m) = m.descFactorial (∑ i, a i) := by
  classical
  rw [Fintype.card_embedding_eq, Fintype.card_sigma]
  simp

def Short {r m : ℕ} (e : Alloc r m) : Prop :=
  (∃ i, (e i).val < 3) ∨
  (∃ i j, i ≠ j ∧ (e i).val ≤ (e j).val ∧ (e j).val < (e i).val + 4)

abbrev Early (r m : ℕ) (i : Fin (r+1)) :=
  {e : Alloc (r+1) m // (e i).val < 3}

abbrev Nearby (r m : ℕ) (i j : Fin (r+1)) :=
  {e : Alloc (r+1) m // i ≠ j ∧ (e i).val ≤ (e j).val ∧
    (e j).val < (e i).val + 4}

/-- One constrained slot can be deleted and encoded by its value <3.
The remaining r slots need not be injective in the target encoding. -/
theorem early_card_le (r m : ℕ) (i : Fin (r+1)) :
    Fintype.card (Early r m i) ≤ 3 * m^r := by
  classical
  let code (e : Early r m i) : Fin 3 × (Fin r → Fin m) :=
    (⟨(e.val i).val, e.property⟩, fun k => e.val (i.succAbove k))
  have hinj : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro k
    by_cases hk : k = i
    · subst k
      apply Fin.ext
      exact congrArg (fun p : Fin 3 × (Fin r → Fin m) => p.1.val) h
    · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hk
      simpa only [code, hl] using congrArg
        (fun p : Fin 3 × (Fin r → Fin m) => p.2 l) h
  have hc := Fintype.card_le_of_injective code hinj
  simpa [Fintype.card_prod, Fintype.card_fun] using hc

/-- For the oriented pair i,j, encode slot j by its offset 0..3
from the surviving slot i. The impossible i=j case has an empty domain. -/
theorem nearby_card_le (r m : ℕ) (i j : Fin (r+1)) :
    Fintype.card (Nearby r m i j) ≤ 4 * m^r := by
  classical
  let code (e : Nearby r m i j) : Fin 4 × (Fin r → Fin m) :=
    (⟨(e.val j).val - (e.val i).val, by have := e.property.2; omega⟩,
      fun k => e.val (j.succAbove k))
  have hinj : Function.Injective code := by
    intro x y h
    have hrest : ∀ k : Fin (r+1), k ≠ j → x.val k = y.val k := by
      intro k hk
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hk
      have he := congrArg (fun p : Fin 4 × (Fin r → Fin m) => p.2 l) h
      simpa only [code, hl] using he
    have hi := congrArg Fin.val (hrest i x.property.1)
    have hdiff := congrArg (fun p : Fin 4 × (Fin r → Fin m) => p.1.val) h
    change (x.val j).val - (x.val i).val =
      (y.val j).val - (y.val i).val at hdiff
    apply Subtype.ext
    apply Function.Embedding.ext
    intro k
    by_cases hk : k = j
    · subst k
      apply Fin.ext
      have hx := x.property.2.1
      have hy := y.property.2.1
      omega
    · exact hrest k hk
  have hc := Fintype.card_le_of_injective code hinj
  simpa [Fintype.card_prod, Fintype.card_fun] using hc

/-- Union bound over explicit witnesses; no independence is required.
For total order R=r+1 the bound is (3R+4R²)m^(R−1). -/
theorem short_card_le (r m : ℕ) :
    Fintype.card {e : Alloc (r+1) m // Short e} ≤
       (3*(r+1) + 4*(r+1)^2)*m^r := by
  classical
  let W := (Σ i : Fin (r+1), Early r m i) ⊕
    (Σ i : Fin (r+1), Σ j : Fin (r+1), Nearby r m i j)
  let f : W → {e : Alloc (r+1) m // Short e} :=
    fun w => match w with
    | .inl ⟨i,e⟩ => ⟨e.val, Or.inl ⟨i,e.property⟩⟩
    | .inr ⟨i,j,e⟩ => ⟨e.val, Or.inr ⟨i,j,e.property⟩⟩
  have hs : Function.Surjective f := by
    intro e
    rcases e.property with ⟨i,hi⟩ | ⟨i,j,hij⟩
    · exact ⟨Sum.inl ⟨i,⟨e.val,hi⟩⟩, Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨i,j,⟨e.val,hij⟩⟩, Subtype.ext rfl⟩
  calc
    _ ≤ Fintype.card W := Fintype.card_le_of_surjective f hs
    _ = (∑ i : Fin (r+1), Fintype.card (Early r m i)) +
          ∑ i : Fin (r+1), ∑ j : Fin (r+1), Fintype.card (Nearby r m i j) := by
      simp only [W, Fintype.card_sum, Fintype.card_sigma]
    _ ≤ (∑ _i : Fin (r+1), 3*m^r) +
          ∑ _i : Fin (r+1), ∑ _j : Fin (r+1), 4*m^r := by
      apply Nat.add_le_add
      · exact Finset.sum_le_sum (fun i _ => early_card_le r m i)
      · exact Finset.sum_le_sum (fun i _ =>
          Finset.sum_le_sum (fun j _ => nearby_card_le r m i j))
    _ = _ := by simp <;> ring

/-- Explicit real error bound for ordered allocations: the short events
are counted only once, and both errors may be conservative. D is the
positive factorial multiplicity to be divided out (typically ∏ i (a i)!).
This algebraic lemma does not assert bounds on the actual walk probabilities. -/
theorem normalized_error {r m : ℕ} (p : Alloc (r+1) m → ℝ)
    (q errLong errShort D : ℝ) (hL : 0 ≤ errLong) (hS : 0 ≤ errShort)
    (hD : 0 < D)
    (long : ∀ e, ¬ Short e → |p e - q| ≤ errLong)
    (short : ∀ e, Short e → |p e - q| ≤ errShort) :
    |(∑ e, p e)/D - ((m.descFactorial (r+1) : ℕ) : ℝ)*q/D| ≤
      (((m.descFactorial (r+1) : ℕ) : ℝ)*errLong +
        ((3*(r+1) + 4*(r+1)^2)*m^r : ℕ)*errShort)/D := by
  classical
  let S : Finset (Alloc (r+1) m) := univ.filter Short
  have boundShort : (S.card : ℝ) ≤ (((3*(r+1) + 4*(r+1)^2)*m^r : ℕ) : ℝ) := by
    exact_mod_cast (show S.card ≤ (3*(r+1) + 4*(r+1)^2)*m^r by
      simpa only [S, Fintype.card_subtype] using short_card_le r m)
  have hb : ∀ e : Alloc (r+1) m,
      |p e - q| ≤ errLong + (if Short e then errShort else 0) := by
    intro e
    by_cases he : Short e
    · simp only [if_pos he]
      linarith [short e he]
    · simpa only [if_neg he, add_zero] using long e he
  have hsum :
      |∑ e : Alloc (r+1) m, (p e - q)| ≤
        ((m.descFactorial (r+1) : ℕ) : ℝ)*errLong +
        ((3*(r+1) + 4*(r+1)^2)*m^r : ℕ)*errShort := by
    calc
      _ ≤ ∑ e : Alloc (r+1) m, |p e - q| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : Alloc (r+1) m, (errLong + (if Short e then errShort else 0)) :=
        Finset.sum_le_sum (fun e _ => hb e)
      _ = ((m.descFactorial (r+1) : ℕ) : ℝ)*errLong + (S.card : ℝ)*errShort := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [S, card_alloc, nsmul_eq_mul]
      _ ≤ _ := by
        have hshort := mul_le_mul_of_nonneg_right boundShort hS
        linarith only [hshort]
  rw [← sub_div, abs_div, abs_of_pos hD]
  -- Expand the finite sum of the constant q.
  have he : (∑ e : Alloc (r+1) m, (p e - q)) =
      (∑ e, p e) - ((m.descFactorial (r+1) : ℕ) : ℝ)*q := by
    rw [Finset.sum_sub_distrib]
    simp [card_alloc, nsmul_eq_mul]
  rw [he] at hsum
  exact div_le_div_of_nonneg_right hsum hD.le

#print axioms normalized_error
#print axioms card_labelled
#print axioms short_card_le
end
end FiniteGroupBirthday.Latin.SeparatedTimes
