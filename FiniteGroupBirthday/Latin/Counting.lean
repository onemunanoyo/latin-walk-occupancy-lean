import Mathlib
namespace FiniteGroupBirthday.Latin
open Finset

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

theorem iid_forced_bound (P : Finset I) (good : Finset (I → A))
    (force : ∀ f ∈ good, ∀ g ∈ good,
      (∀ i ∉ P, f i = g i) → f = g) :
    good.card ≤ Fintype.card A ^ (Fintype.card I - P.card) := by
  classical
  let encode : (↥good) → (↥(Pᶜ : Finset I) → A) :=
    fun f i => f.val i.val
  have inj : Function.Injective encode := by
    intro f g h
    apply Subtype.ext
    apply force _ f.property _ g.property
    intro i hi
    exact congrFun h ⟨i, Finset.mem_compl.mpr hi⟩
  simpa only [Fintype.card_coe, Fintype.card_fun, Finset.card_compl] using
    Fintype.card_le_of_injective encode inj

theorem fourth_step (a d c : ℝ) (hd : d^2 ≤ c^2) :
    (a+d)^4 ≤ a^4 + 4*(a^3*d) + 8*c^2*a^2 + 3*c^4 := by
  have h4 : d^4 ≤ c^4 := by
    have h := mul_nonneg (sub_nonneg.mpr hd)
      (add_nonneg (sq_nonneg c) (sq_nonneg d))
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hd (sq_nonneg a)
  nlinarith [sq_nonneg (a*d-d^2)]

theorem sum_fourth_step {Ω : Type*} [Fintype Ω]
    (a d : Ω → ℝ) (c : ℝ) (hd : ∀ ω, (d ω)^2 ≤ c^2)
    (hzero : ∑ ω, (a ω)^3*d ω = 0) :
    (∑ ω, (a ω + d ω)^4) ≤ (∑ ω, (a ω)^4) +
      8*c^2*(∑ ω, (a ω)^2) + 3*c^4*(Fintype.card Ω : ℝ) := by
  calc
    _ ≤ ∑ ω, ((a ω)^4+4*((a ω)^3*d ω)+8*c^2*(a ω)^2+3*c^4) :=
      Finset.sum_le_sum (fun ω _ => fourth_step _ _ _ (hd ω))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      <;> ring

#print axioms iid_forced_bound
#print axioms fourth_step
#print axioms sum_fourth_step
end FiniteGroupBirthday.Latin
