import FiniteGroupBirthday.Latin.Bridge
import FiniteGroupBirthday.Latin.Counting

namespace FiniteGroupBirthday.Latin.DuplicatePivots

/-- If an event forces P after the other coordinates are specified, and
also entails equality at u,v outside P, use u as one extra forced slot. -/
theorem duplicate_forced_bound {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (P : Finset I) (u v : I) (hu : u ∉ P) (hv : v ∉ P) (huv : u ≠ v)
    (good : Finset (I → A))
    (hdup : ∀ f ∈ good, f u = f v)
    (hforce : ∀ f ∈ good, ∀ g ∈ good, (∀ i ∉ P, f i = g i) → f = g) :
    good.card ≤ Fintype.card A ^ (Fintype.card I - (P.card+1)) := by
  classical
  have hforce' : ∀ f ∈ good, ∀ g ∈ good,
      (∀ i ∉ insert u P, f i = g i) → f = g := by
    intro f hf g hg hagree
    apply hforce f hf g hg
    intro i hi
    by_cases h : i = u
    · subst i
      exact (hdup f hf).trans ((hagree v (by simp [hv, Ne.symm huv])).trans (hdup g hg).symm)
    · exact hagree i (by simp [hi,h])
  simpa [Finset.card_insert_of_notMem hu] using
    (iid_forced_bound (insert u P) good hforce')

/-- A four-color bridge, with outgoing state explicitly expressed by
the row of the first table, then the columns selected by later colors. -/
def run4 {S C : Type*} (T : Fin 4 → LatinStep S C) (s : S) (x : Fin 4 → C) : S :=
  (T 3).col (x 3) ((T 2).col (x 2) ((T 1).col (x 1) ((T 0).row s (x 0))))

/-- Agree outside a single index, and agree at the endpoint: then the
missing color is the same.  Holds for arbitrary, noncommuting tables. -/
theorem unique_pivot {S C : Type*} (T : Fin 4 → LatinStep S C) (s : S)
    (j : Fin 4) (f g : Fin 4 → C) (ho : ∀ i, i ≠ j → f i = g i)
    (ht : run4 T s f = run4 T s g) : f j = g j := by
  unfold run4 at ht
  fin_cases j
  · rw [ho 1 (by decide),ho 2 (by decide),ho 3 (by decide)] at ht
    exact ((T 0).row s).injective (((T 1).col (g 1)).injective
      (((T 2).col (g 2)).injective (((T 3).col (g 3)).injective ht)))
  · rw [ho 0 (by decide),ho 2 (by decide),ho 3 (by decide)] at ht
    have h := ((T 2).col (g 2)).injective (((T 3).col (g 3)).injective ht)
    simp only [LatinStep.col_eq_row] at h
    exact ((T 1).row _).injective h
  · rw [ho 0 (by decide),ho 1 (by decide),ho 3 (by decide)] at ht
    have h := ((T 3).col (g 3)).injective ht
    simp only [LatinStep.col_eq_row] at h
    exact ((T 2).row _).injective h
  · rw [ho 0 (by decide),ho 1 (by decide),ho 2 (by decide)] at ht
    simp only [LatinStep.col_eq_row] at ht
    exact ((T 3).row _).injective ht

private def diagonalSlots {B : Type*} (j : Fin 4) : B ↪ B × Fin 4 where
  toFun b := (b,j)
  inj' := fun _ _ h => congrArg Prod.fst h

/-- For two nominated, distinct duplicated slots and r labelled length-4
bridges, joint success forces r+1 coordinates, not just one. A is the
restricted color reservoir, included injectively in the ambient colors C.
The uniform choice of starting states and targets is NOT required here:
they are fixed after the exposure. -/
theorem block_duplicate_count {B A S C : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] (into : A ↪ C) (T : B → Fin 4 → LatinStep S C)
    (start target : B → S) (u v : B × Fin 4) (huv : u ≠ v)
    (good : Finset ((B × Fin 4) → A))
    (hsuccess : ∀ f ∈ good, ∀ b,
      run4 (T b) (start b) (fun i => into (f (b,i))) = target b)
    (hdup : ∀ f ∈ good, f u = f v) :
    good.card ≤ Fintype.card A ^ (Fintype.card (B × Fin 4) - (Fintype.card B+1)) := by
  classical
  have hex (a b : Fin 4) : ∃ j : Fin 4, j ≠ a ∧ j ≠ b := by
    fin_cases a <;> fin_cases b <;> decide
  obtain ⟨j,hju,hjv⟩ := hex u.2 v.2
  let P := (Finset.univ : Finset B).map (diagonalSlots j)
  have hm (x : B × Fin 4) : x ∈ P ↔ x.2 = j := by
    constructor
    · intro hx
      obtain ⟨b,hb,he⟩ := Finset.mem_map.mp hx
      exact (congrArg Prod.snd he).symm
    · intro hx
      refine Finset.mem_map.mpr ⟨x.1,Finset.mem_univ _,?_⟩
      exact Prod.ext rfl hx.symm
  have hfu : u ∉ P := fun h => hju ((hm u).mp h).symm
  have hfv : v ∉ P := fun h => hjv ((hm v).mp h).symm
  have hcard : P.card = Fintype.card B := by simp [P]
  rw [← hcard]
  apply duplicate_forced_bound P u v hfu hfv huv good hdup
  intro f hf g hg ha
  funext x
  by_cases h : x.2 = j
  · rcases x with ⟨b,i⟩
    change i = j at h
    subst i
    apply into.injective
    apply unique_pivot (T b) (start b) j (fun i => into (f (b,i))) (fun i => into (g (b,i)))
    · intro t ht
      exact congrArg into (ha (b,t) (fun hin => ht ((hm (b,t)).mp hin)))
    · exact (hsuccess f hf b).trans (hsuccess g hg b).symm
  · exact ha x (fun hin => h ((hm x).mp hin))

/-- For a given duplicate pair the iid probability of joint success and
duplication is at most M^(-(r+1)). This is a *joint* relative-scale
bound, not a generic estimate of the probability of duplication alone. -/
theorem block_duplicate_frequency {B A S C : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [Nonempty A] (into : A ↪ C) (T : B → Fin 4 → LatinStep S C)
    (start target : B → S) (u v : B × Fin 4) (huv : u ≠ v)
    (good : Finset ((B × Fin 4) → A))
    (hsuccess : ∀ f ∈ good, ∀ b,
      run4 (T b) (start b) (fun i => into (f (b,i))) = target b)
    (hdup : ∀ f ∈ good, f u = f v) :
    (good.card : ℝ) / (Fintype.card ((B × Fin 4) → A) : ℝ) ≤
        1 / (Fintype.card A : ℝ)^(Fintype.card B+1) := by
  classical
  letI : Nonempty B := ⟨u.1⟩
  have hb : 0 < Fintype.card B := Fintype.card_pos
  have hdim : Fintype.card B + 1 ≤ Fintype.card (B × Fin 4) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    omega
  have hcount := block_duplicate_count into T start target u v huv good hsuccess hdup
  have hn : good.card * (Fintype.card A)^(Fintype.card B+1) ≤
        (Fintype.card A)^Fintype.card (B × Fin 4) := by
    calc
      _ ≤ _ := Nat.mul_le_mul_right ((Fintype.card A)^(Fintype.card B+1)) hcount
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hdim]
  have hapos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast (Fintype.card_pos (α := A))
  rw [Fintype.card_fun, Nat.cast_pow]
  apply (div_le_div_iff₀ (pow_pos hapos _) (pow_pos hapos _)).2
  rw [one_mul]
  exact_mod_cast hn

#print axioms duplicate_forced_bound
#print axioms unique_pivot
#print axioms block_duplicate_count
#print axioms block_duplicate_frequency

end FiniteGroupBirthday.Latin.DuplicatePivots
