import FiniteGroupBirthday.Latin.SeparatedTimes
import FiniteGroupBirthday.Latin.MomentLimit

/-! The exact factorial normalization from ordered labelled slots.
Exclusivity (one outcome cannot hit two distinct labels at one time) is
essential: otherwise independently chosen site times need not be disjoint. -/

open Finset Filter Topology
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.SiteMomentReduction
noncomputable section
open Classical
open SeparatedTimes

variable {Ω I : Type*} [Fintype Ω] [Fintype I] {m : ℕ}

/-- Enumerate accepted ordered allocations by independently ordering the
hit times at each label. Exclusivity makes the combined embedding injective. -/
def acceptedEquiv (hit : Ω → I → Fin m → Prop)
    (exclusive : ∀ ω i j t, hit ω i t → hit ω j t → i = j)
    (a : I → ℕ) (ω : Ω) :
    {e : Slots a ↪ Fin m // ∀ z, hit ω z.1 (e z)} ≃
      ((i : I) → Fin (a i) ↪ {t : Fin m // hit ω i t}) := by
  classical
  refine
    { toFun := fun e i =>
        ⟨fun k => ⟨e.val ⟨i,k⟩, e.property ⟨i,k⟩⟩, ?_⟩
      invFun := fun f => ⟨⟨fun z => (f z.1 z.2).val, ?_⟩,
        fun z => (f z.1 z.2).property⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro k l h
    have he := e.val.injective (congrArg Subtype.val h)
    simpa using he
  · rintro ⟨i,k⟩ ⟨j,l⟩ h
    change (f i k).val = (f j l).val at h
    have hj : hit ω j (f i k).val := by
      rw [h]
      exact (f j l).property
    have hij : i = j := exclusive ω i j (f i k).val (f i k).property hj
    subst j
    exact congrArg (Sigma.mk i) ((f i).injective (Subtype.ext h))
  · intro e
    apply Subtype.ext
    apply Function.Embedding.ext
    intro z
    cases z
    rfl
  · intro f
    funext i
    apply Function.Embedding.ext
    intro k
    apply Subtype.ext
    rfl

def hitCard (hit : Ω → I → Fin m → Prop) (ω : Ω) (i : I) : ℕ :=
  Fintype.card {t : Fin m // hit ω i t}

def orderedProb (hit : Ω → I → Fin m → Prop) {a : I → ℕ}
    (e : Slots a ↪ Fin m) : ℝ :=
  ((univ.filter (fun ω => ∀ z, hit ω z.1 (e z))).card : ℝ) /
    (Fintype.card Ω : ℝ)

theorem ordered_count (hit : Ω → I → Fin m → Prop)
    (exclusive : ∀ ω i j t, hit ω i t → hit ω j t → i = j)
    (a : I → ℕ) :
    (∑ ω : Ω, ∏ i : I, (hitCard hit ω i).descFactorial (a i)) =
      ∑ e : Slots a ↪ Fin m, (univ.filter (fun ω => ∀ z, hit ω z.1 (e z))).card := by
  classical
  calc
    _ = ∑ ω : Ω, ∑ e : Slots a ↪ Fin m,
        (if ∀ z, hit ω z.1 (e z) then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro ω _
      calc
        _ = Fintype.card ((i : I) → Fin (a i) ↪ {t : Fin m // hit ω i t}) := by
          simp only [Fintype.card_pi, Fintype.card_embedding_eq, Fintype.card_fin, hitCard]
        _ = Fintype.card {e : Slots a ↪ Fin m // ∀ z, hit ω z.1 (e z)} :=
          (Fintype.card_congr (acceptedEquiv hit exclusive a ω)).symm
        _ = _ := by simp only [Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_boole, Nat.cast_id]

/-- Divide by the PRODUCT of factorials, not the factorial of total order.
Empty labels give 0!=1. All sample-space probabilities are uniform. -/
theorem ordered_moment (hit : Ω → I → Fin m → Prop)
    (exclusive : ∀ ω i j t, hit ω i t → hit ω j t → i = j)
    (a : I → ℕ) [Nonempty Ω] :
    (∑ ω : Ω, ∏ i : I, ((hitCard hit ω i).choose (a i) : ℝ)) /
      (Fintype.card Ω : ℝ) =
      (∑ e : Slots a ↪ Fin m, orderedProb hit e) /
        (∏ i : I, ((a i).factorial : ℝ)) := by
  classical
  let D : ℝ := ∏ i : I, ((a i).factorial : ℝ)
  have hD : D ≠ 0 := ne_of_gt (by
    unfold D
    exact Finset.prod_pos (fun i _ => by positivity))
  have h := ordered_count hit exclusive a
  simp_rw [Nat.descFactorial_eq_factorial_mul_choose, Finset.prod_mul_distrib,
    ← Finset.mul_sum] at h
  have hreal : D * (∑ ω : Ω, ∏ i : I, ((hitCard hit ω i).choose (a i) : ℝ)) =
      ∑ e : Slots a ↪ Fin m,
        ((univ.filter (fun ω => ∀ z, hit ω z.1 (e z))).card : ℝ) := by
    unfold D
    exact_mod_cast h
  simp only [orderedProb]
  rw [← Finset.sum_div, ← hreal]
  change _ = (D * _ / _) / D
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω ≠ 0)
  field_simp [hD,hΩ] <;> ring

/-- The cardinal of the hit predicate on Fin m is the original count on
positive times 1,…,m. -/
theorem hitCard_schedule {n : ℕ} (L : Schedule n)
    (v : I ↪ Fin n) (π : Equiv.Perm (Fin n)) (i : I) :
    hitCard (fun π i (t : Fin m) => stateAt L π (t.val+1) = v i) π i =
      visitCount L π m (v i) := by
  classical
  unfold hitCard visitCount
  let e : {t : Fin m // stateAt L π (t.val+1) = v i} ≃
      ↥((range m).filter (fun t => stateAt L π (t+1) = v i)) :=
    { toFun := fun t => ⟨t.val.val, mem_filter.mpr ⟨mem_range.mpr t.val.isLt,t.property⟩⟩
      invFun := fun t => ⟨⟨t.val,mem_range.mp (mem_filter.mp t.property).1⟩,
        (mem_filter.mp t.property).2⟩
      left_inv := by intro t; apply Subtype.ext; apply Fin.ext; rfl
      right_inv := by intro t; apply Subtype.ext; rfl }
  -- `hitCard` was defined using the classical decision procedure for an
  -- arbitrary predicate. Keep that exact Fintype instance after specialization.
  letI hitFintype : Fintype {t : Fin m // stateAt L π (t.val+1) = v i} :=
    @Subtype.fintype (Fin m) (fun t => stateAt L π (t.val+1) = v i)
      (fun t => Classical.propDecidable (stateAt L π (t.val+1) = v i)) (Fin.fintype m)
  calc
    _ = Fintype.card ↥((range m).filter (fun t => stateAt L π (t+1) = v i)) :=
      @Fintype.card_congr _ _ hitFintype _ e
    _ = _ := Fintype.card_coe _

theorem schedule_ordered_moment {n : ℕ} (L : Schedule n)
    (v : I ↪ Fin n) (a : I → ℕ) :
    (∑ π : Equiv.Perm (Fin n), ∏ i : I, ((visitCount L π m (v i)).choose (a i) : ℝ)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (∑ e : Slots a ↪ Fin m,
        orderedProb (fun π i t => stateAt L π (t.val+1) = v i) e) /
        (∏ i : I, ((a i).factorial : ℝ)) := by
  have hex : ∀ (π : Equiv.Perm (Fin n)) i j (t : Fin m),
      stateAt L π (t.val+1) = v i → stateAt L π (t.val+1) = v j → i = j :=
    fun _ _ _ _ hi hj => v.injective (hi.symm.trans hj)
  simpa only [hitCard_schedule] using
    ordered_moment (fun π i (t : Fin m) => stateAt L π (t.val+1) = v i) hex a

/-- Number the labelled slots in any fixed order. This changes neither
the joint-hit events nor their sum. -/
def reindex {r : ℕ} {a : I → ℕ} (num : Fin r ≃ Slots a) :
    Alloc r m ≃ (Slots a ↪ Fin m) :=
  { toFun := fun e => num.symm.toEmbedding.trans e
    invFun := fun e => num.toEmbedding.trans e
    left_inv := by
      intro e; apply Function.Embedding.ext; intro k; simp
    right_inv := by
      intro e; apply Function.Embedding.ext; intro k; simp }

/-- Full conditional finite mixed moment estimate. The numbering certifies
the total order, including multiplicities. For short/long hit estimates
of order R=r+1, substitute q=n^(-R), errLong=o(n^(-R)), and
errShort=O(n^(-R)); this yields the manuscript's moment limit after
the scalar asymptotics of the falling factorial are established.
Total order zero is separately the constant moment one. -/
theorem mixed_error {r : ℕ} (hit : Ω → I → Fin m → Prop)
    (exclusive : ∀ ω i j t, hit ω i t → hit ω j t → i = j)
    (a : I → ℕ) (num : Fin (r+1) ≃ Slots a) [Nonempty Ω]
    (q errLong errShort : ℝ) (hL : 0 ≤ errLong) (hS : 0 ≤ errShort)
    (long : ∀ e : Alloc (r+1) m, ¬ Short e →
      |orderedProb hit (reindex num e) - q| ≤ errLong)
    (short : ∀ e : Alloc (r+1) m, Short e →
      |orderedProb hit (reindex num e) - q| ≤ errShort) :
    |(∑ ω : Ω, ∏ i : I, ((hitCard hit ω i).choose (a i) : ℝ)) /
      (Fintype.card Ω : ℝ) -
      ((m.descFactorial (r+1) : ℕ) : ℝ)*q/(∏ i : I, ((a i).factorial : ℝ))| ≤
      (((m.descFactorial (r+1) : ℕ) : ℝ)*errLong +
      ((3*(r+1) + 4*(r+1)^2)*m^r : ℕ)*errShort) /
        (∏ i : I, ((a i).factorial : ℝ)) := by
  classical
  have hsum : (∑ e : Alloc (r+1) m, orderedProb hit (reindex num e)) =
      ∑ e : Slots a ↪ Fin m, orderedProb hit e :=
    (reindex num).sum_comp (orderedProb hit)
  rw [ordered_moment hit exclusive a, ← hsum]
  exact normalized_error (fun e => orderedProb hit (reindex num e))
    q errLong errShort _ hL hS (Finset.prod_pos (fun i _ => by positivity))
    long short

#print axioms mixed_error
#print axioms ordered_count
#print axioms ordered_moment
#print axioms schedule_ordered_moment
end
end FiniteGroupBirthday.Latin.SiteMomentReduction
