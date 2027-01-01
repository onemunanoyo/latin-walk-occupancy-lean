import FiniteGroupBirthday.Latin.Contract
import FiniteGroupBirthday.Definitions

/-!
Relabeling of state/color types and the multiplication schedule. Conclusions
are exact identities, or implications from the uniform occupancy hypothesis.
-/
open scoped BigOperators
namespace FiniteGroupBirthday.Latin
namespace Transport
open Contract

variable {n : ℕ} {S C : Type*}

def encode (es : Fin n ≃ S) (ec : Fin n ≃ C) (s₀ : S) (F : Fin n → LatinStep S C) :
    Schedule n where
  start := es.symm s₀
  step t := {
    row := fun s => (ec.trans ((F t).row (es s))).trans es.symm
    col := fun c => (es.trans ((F t).col (ec c))).trans es.symm
    col_eq_row := by intro c s; exact congrArg es.symm ((F t).col_eq_row (ec c) (es s)) }

def unpack (F : Fin n → LatinStep S C) (t : Fin n) (s : S) (c : C) : S :=
  (F t).row s c

def orderingEquiv (ec : Fin n ≃ C) : Equiv.Perm (Fin n) ≃ (Fin n ≃ C) where
  toFun p := p.trans ec
  invFun q := q.trans ec.symm
  left_inv p := by ext i; simp
  right_inv q := by ext i; simp

theorem state_encode (es : Fin n ≃ S) (ec : Fin n ≃ C) (s₀ : S)
    (F : Fin n → LatinStep S C) (p : Equiv.Perm (Fin n)) (k : ℕ) :
    es (stateAt (encode es ec s₀ F) p k) = run s₀ (unpack F) (p.trans ec) k := by
  induction k with
  | zero => simp [stateAt, encode, run]
  | succ k ih =>
    by_cases hk : k < n <;>
      simp [stateAt, run, hk, encode, unpack, Equiv.trans_apply] at ih ⊢ <;>
      simp_all

theorem count_encode [DecidableEq S] (es : Fin n ≃ S) (ec : Fin n ≃ C) (s₀ : S)
    (F : Fin n → LatinStep S C) (p : Equiv.Perm (Fin n)) (m : ℕ) (v : Fin n) :
    visitCount (encode es ec s₀ F) p m v = rawCount s₀ (unpack F) (p.trans ec) m (es v) := by
  classical
  unfold visitCount rawCount
  apply congrArg Finset.card
  ext t
  simp only [Finset.mem_filter]
  rw [← state_encode es ec s₀ F p (t+1), es.injective.eq_iff]

private theorem filter_card_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (P : A → Prop) (Q : B → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ a, P a ↔ Q (e a)) :
    ((Finset.univ : Finset A).filter P).card = ((Finset.univ : Finset B).filter Q).card := by
  classical
  have he : ((Finset.univ.filter P).map e.toEmbedding) = Finset.univ.filter Q := by
    ext b
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [e.apply_symm_apply] using h (e.symm b)
  rw [← he, Finset.card_map]

noncomputable def labeledMass [Fintype S] [DecidableEq S] (s₀ : S)
    (F : Fin n → LatinStep S C) (q : Fin n ≃ C) (m j : ℕ) : ℝ := by
  classical
  exact (((Finset.univ : Finset S).filter (fun v => rawCount s₀ (unpack F) q m v = j)).card : ℝ) / n

theorem mass_encode [Fintype S] [DecidableEq S] (es : Fin n ≃ S) (ec : Fin n ≃ C) (s₀ : S)
    (F : Fin n → LatinStep S C) (p : Equiv.Perm (Fin n)) (m j : ℕ) :
    histogramMass (encode es ec s₀ F) p m j = labeledMass s₀ F (p.trans ec) m j := by
  classical
  unfold histogramMass labeledMass
  apply congrArg (fun x : ℕ => (x:ℝ)/n)
  apply filter_card_equiv es
  intro v
  rw [count_encode es ec s₀ F p m v]

noncomputable def labeledTV [Fintype S] [DecidableEq S] (s₀ : S)
    (F : Fin n → LatinStep S C) (q : Fin n ≃ C) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), max (labeledMass s₀ F q m j - poissonMass ((m:ℝ)/n) j) 0

noncomputable def labeledError [Fintype S] [DecidableEq S] [Fintype C] (s₀ : S)
    (F : Fin n → LatinStep S C) : ℝ := by
  classical
  letI : Fintype (Fin n ≃ C) := Fintype.ofFinite _
  exact (∑ q : Fin n ≃ C, gridMax n (labeledTV s₀ F q)) / (Fintype.card (Fin n ≃ C) : ℝ)

theorem labeledError_eq [Fintype S] [DecidableEq S] [Fintype C]
    (es : Fin n ≃ S) (ec : Fin n ≃ C) (s₀ : S) (F : Fin n → LatinStep S C) :
    uniformHistogramError (encode es ec s₀ F) = labeledError s₀ F := by
  classical
  letI : Fintype (Fin n ≃ C) := Fintype.ofFinite _
  unfold uniformHistogramError labeledError
  have hsum : (∑ p : Equiv.Perm (Fin n), gridMax n (histogramTV (encode es ec s₀ F) p)) =
      ∑ q : Fin n ≃ C, gridMax n (labeledTV s₀ F q) := by
    apply Fintype.sum_equiv (orderingEquiv ec)
    intro p
    apply congrArg (gridMax n)
    funext m
    change histogramTV (encode es ec s₀ F) p m = labeledTV s₀ F (p.trans ec) m
    simp only [histogramTV, labeledTV, mass_encode]
  rw [hsum, Fintype.card_congr (orderingEquiv ec)]

/-- The arbitrary-finite-label version; the quantifiers retain one uniform
    threshold for every pair of label sets and all their schedules. -/
theorem labeled_of_uniform (h : UniformOccupancyClaim) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (S C : Type*) [Fintype S] [DecidableEq S] [Fintype C],
      Fintype.card S = n → Fintype.card C = n →
      ∀ (s₀ : S) (F : Fin n → LatinStep S C), labeledError s₀ F ≤ ε := by
  obtain ⟨N,hN,h⟩ := h ε hε
  refine ⟨N,hN,?_⟩
  intro n hn S C _ _ _ hs hc s₀ F
  classical
  let es := (Fintype.equivFinOfCardEq hs).symm
  let ec := (Fintype.equivFinOfCardEq hc).symm
  rw [← labeledError_eq es ec s₀ F]
  exact h n hn _

section Groups
variable {G : Type*} [Group G]

def groupSchedule (e : Fin n ≃ G) : Schedule n := encode e e 1 (fun _ => ofGroup G)

theorem prefix_succ (q : Fin n ≃ G) (k : ℕ) (hk : k < n) :
    FiniteGroupBirthday.prefixProduct q (k+1) = FiniteGroupBirthday.prefixProduct q k * q ⟨k,hk⟩ := by
  unfold FiniteGroupBirthday.prefixProduct
  have hl : k < (List.ofFn (fun i : Fin n => q i)).length := by simpa using hk
  rw [List.take_succ_eq_append_getElem hl, List.prod_append]
  simp [List.getElem_ofFn]

theorem stateAt_group (e : Fin n ≃ G) (p : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    e (stateAt (groupSchedule e) p k) = FiniteGroupBirthday.prefixProduct (p.trans e) k := by
  induction k with
  | zero => simp [groupSchedule, encode, stateAt, FiniteGroupBirthday.prefixProduct]
  | succ k ih =>
    have hkn : k < n := by omega
    rw [prefix_succ (p.trans e) k hkn]
    simp only [stateAt, dif_pos hkn, groupSchedule, encode, ofGroup, Equiv.trans_apply,
      Equiv.apply_symm_apply] at ih ⊢
    rw [ih hkn.le]
    -- The group row equivalence is left multiplication; proof witnesses
    -- of the same finite index are definitionally interchangeable.
    rfl

private theorem occupied_iff_exists {L : Schedule n} (p : Equiv.Perm (Fin n))
    (m : ℕ) (v : Fin n) :
    visitCount L p m v ≠ 0 ↔ ∃ k, 1 ≤ k ∧ k ≤ m ∧ stateAt L p k = v := by
  classical
  unfold visitCount
  rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp ht
    exact ⟨t+1, by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hm), hv⟩
  · rintro ⟨k,hk,hm,hv⟩
    cases k with
    | zero => omega
    | succ t => exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv⟩⟩

theorem occupied_group [Fintype G] [DecidableEq G]
    (e : Fin n ≃ G) (p : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) :
    occupied (groupSchedule e) p m = (FiniteGroupBirthday.distinctCount (p.trans e) m : ℝ)/n := by
  classical
  let X := (Finset.univ : Finset (Fin n)).filter (fun v => visitCount (groupSchedule e) p m v ≠ 0)
  let Y := (Finset.Icc 1 m).image (FiniteGroupBirthday.prefixProduct (p.trans e))
  have he : X.map e.toEmbedding = Y := by
    ext g
    simp only [Finset.mem_map_equiv, X, Finset.mem_filter, Finset.mem_univ, true_and,
      occupied_iff_exists, Y, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨k,hk,hkm,hh⟩
      refine ⟨k,⟨hk,hkm⟩,?_⟩
      rw [← stateAt_group e p k (hkm.trans hm), hh, Equiv.apply_symm_apply]
    · rintro ⟨k,⟨hk,hkm⟩,hh⟩
      refine ⟨k,hk,hkm,?_⟩
      apply e.injective
      rw [stateAt_group e p k (hkm.trans hm), hh, Equiv.apply_symm_apply]
  have hcard : X.card = Y.card := by rw [← he, Finset.card_map]
  exact congrArg (fun a : ℕ => (a:ℝ)/n) hcard

noncomputable def groupMeanRangeSquare (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℝ := by
  classical
  let n := Fintype.card G
  letI : Fintype (Fin n ≃ G) := Fintype.ofFinite _
  exact (∑ q : Fin n ≃ G, |(FiniteGroupBirthday.distinctCount q n : ℝ)/n -
    (1-Real.exp (-1))|^2) / (Fintype.card (Fin n ≃ G) : ℝ)

/-- Full-length group range L² estimate derives from the canonical asymptotic
    hypothesis; it does not provide that hypothesis. -/
theorem groupRangeL2_of_uniform (h : UniformOccupancyClaim) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
      N ≤ Fintype.card G → groupMeanRangeSquare G ≤ ε := by
  obtain ⟨N,hN,h⟩ := rangeL2_of_occupancy h ε hε
  refine ⟨N,hN,?_⟩
  intro G _ _ _ hn
  classical
  let n := Fintype.card G
  let e : Fin n ≃ G := (Fintype.equivFin G).symm
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (hN.trans_le hn).ne'
  letI : Fintype (Fin n ≃ G) := Fintype.ofFinite _
  apply le_trans _ (h n hn (groupSchedule e))
  unfold groupMeanRangeSquare meanMaxRangeSquare
  change (∑ q : Fin n ≃ G, |(FiniteGroupBirthday.distinctCount q n : ℝ)/n -
    (1-Real.exp (-1))|^2) / (Fintype.card (Fin n ≃ G) : ℝ) ≤ _
  rw [← Fintype.card_congr (orderingEquiv e)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← (orderingEquiv e).sum_comp (fun q : Fin n ≃ G =>
    |(FiniteGroupBirthday.distinctCount q n : ℝ)/n - (1-Real.exp (-1))|^2)]
  apply Finset.sum_le_sum
  intro p _
  let z : Fin (n+1) := ⟨n, by omega⟩
  have hterm : rangeError (groupSchedule e) p n ≤ gridMax n (rangeError (groupSchedule e) p) :=
    Finset.le_sup' (fun j : Fin (n+1) => rangeError (groupSchedule e) p j.val)
      (Finset.mem_univ z)
  have hnonneg : 0 ≤ rangeError (groupSchedule e) p n := abs_nonneg _
  have hsq := mul_self_le_mul_self hnonneg hterm
  simpa only [pow_two, orderingEquiv, rangeError, occupied_group e p n le_rfl, div_self hn']
    using hsq

end Groups
#print axioms labeledError_eq
#print axioms stateAt_group
#print axioms occupied_group
#print axioms groupRangeL2_of_uniform
end Transport
end FiniteGroupBirthday.Latin
