import FiniteGroupBirthday.Latin.TV

/-!
Unbundled finite-sum transcription of Theorem 1, with physical row and column
bijections as explicit hypotheses. Also records the separate range and
fixed-site targets. Equivalence and implication lemmas below do not prove
the asymptotic hypothesis `UniformOccupancyClaim`.
-/

open scoped BigOperators
namespace FiniteGroupBirthday.Latin
namespace Contract

/-- Direct walk on arbitrary state and color types; sampling is supplied separately. -/
def run {n : ℕ} {S C : Type*} (s₀ : S) (F : Fin n → S → C → S)
    (colors : Fin n → C) : ℕ → S
  | 0 => s₀
  | k+1 => if hk : k < n then F ⟨k,hk⟩ (run s₀ F colors k) (colors ⟨k,hk⟩)
           else run s₀ F colors k

def rawCount {n : ℕ} {S C : Type*} [DecidableEq S] (s₀ : S)
    (F : Fin n → S → C → S) (colors : Fin n → C) (m : ℕ) (v : S) : ℕ :=
  ((Finset.range m).filter (fun t => run s₀ F colors (t+1) = v)).card

/-- This transcription does not use stateAt, visitCount, histogramMass,
    poissonMass, histogramTV, gridMax, or uniformHistogramError. -/
noncomputable def rawError {n : ℕ} (s₀ : Fin n) (F : Fin n → Fin n → Fin n → Fin n) : ℝ := by
  classical
  exact (∑ p : Equiv.Perm (Fin n),
    (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty (fun m =>
      ∑ j ∈ Finset.range (m.val+1),
        max ((((Finset.univ : Finset (Fin n)).filter
              (fun v => rawCount s₀ F p m.val v = j)).card : ℝ) / n -
             Real.exp (-((m.val : ℝ) / n)) * ((m.val : ℝ)/n)^j / (j.factorial : ℝ)) 0)) /
       (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

def RawUniformClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ∀ (s₀ : Fin n) (F : Fin n → Fin n → Fin n → Fin n),
    (∀ t s, Function.Bijective (F t s)) →
    (∀ t c, Function.Bijective (fun s => F t s c)) →
    rawError s₀ F ≤ ε

def physical {n : ℕ} (L : Schedule n) (t s c : Fin n) : Fin n := (L.step t).row s c

theorem run_physical {n : ℕ} (L : Schedule n) (p : Equiv.Perm (Fin n)) (t : ℕ) :
    run L.start (physical L) p t = stateAt L p t := by
  induction t with
  | zero => rfl
  | succ t ih => by_cases ht : t < n <;> simp [run, stateAt, ht, ih, physical]

theorem rawCount_physical {n : ℕ} (L : Schedule n) (p : Equiv.Perm (Fin n))
    (m : ℕ) (v : Fin n) :
    rawCount L.start (physical L) p m v = visitCount L p m v := by
  classical
  simp only [rawCount, visitCount, run_physical]

theorem rawError_physical {n : ℕ} (L : Schedule n) :
    rawError L.start (physical L) = uniformHistogramError L := by
  classical
  simp only [rawError, uniformHistogramError, gridMax, histogramTV, rawCount_physical,
    histogramMass, poissonMass]

noncomputable def bundle {n : ℕ} (s₀ : Fin n) (F : Fin n → Fin n → Fin n → Fin n)
    (hr : ∀ t s, Function.Bijective (F t s))
    (hc : ∀ t c, Function.Bijective (fun s => F t s c)) : Schedule n where
  start := s₀
  step t := {
    row := fun s => Equiv.ofBijective (F t s) (hr t s)
    col := fun c => Equiv.ofBijective (fun s => F t s c) (hc t c)
    col_eq_row := fun _ _ => rfl }

/-- Semantic equivalence; neither side is assumed unconditionally true here. -/
theorem rawUniform_iff : RawUniformClaim ↔ UniformOccupancyClaim := by
  constructor
  · intro h ε hε
    obtain ⟨N,hN,h⟩ := h ε hε
    refine ⟨N,hN,?_⟩
    intro n hn L
    rw [← rawError_physical]
    apply h n hn
    · intro t s
      exact ((L.step t).row s).bijective
    · intro t c
      have he : (fun s => physical L t s c) = ((L.step t).col c : Fin n → Fin n) := by
        funext s
        exact ((L.step t).col_eq_row c s).symm
      rw [he]
      exact ((L.step t).col c).bijective
  · intro h ε hε
    obtain ⟨N,hN,h⟩ := h ε hε
    refine ⟨N,hN,?_⟩
    intro n hn s₀ F hr hc
    let L := bundle s₀ F hr hc
    have he := rawError_physical L
    change rawError s₀ F = uniformHistogramError L at he
    rw [he]
    exact h n hn L

/-- Literal occupied fraction including a state iff it had a positive-time visit. -/
noncomputable def occupied {n : ℕ} (L : Schedule n) (p : Equiv.Perm (Fin n))
    (m : ℕ) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Fin n)).filter
    (fun v => visitCount L p m v ≠ 0)).card : ℝ) / n

theorem occupied_eq {n : ℕ} (hn : 0 < n) (L : Schedule n)
    (p : Equiv.Perm (Fin n)) (m : ℕ) : occupied L p m = 1 - histogramMass L p m 0 := by
  classical
  let z := fun v : Fin n => visitCount L p m v = 0
  have hnat :
      ((Finset.univ : Finset (Fin n)).filter z).card +
      ((Finset.univ : Finset (Fin n)).filter (fun v => ¬ z v)).card = n := by
    simpa using (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) z)
  have hreal :
      (((Finset.univ : Finset (Fin n)).filter z).card : ℝ) +
      (((Finset.univ : Finset (Fin n)).filter (fun v => ¬ z v)).card : ℝ) = n := by
    exact_mod_cast hnat
  change (((Finset.univ : Finset (Fin n)).filter (fun v => ¬ z v)).card : ℝ)/n =
    1 - (((Finset.univ : Finset (Fin n)).filter z).card : ℝ)/n
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hn'] <;> linarith

noncomputable def rangeError {n : ℕ} (L : Schedule n) (p : Equiv.Perm (Fin n)) (m : ℕ) : ℝ :=
  |occupied L p m - (1 - Real.exp (-((m:ℝ)/n)))|

noncomputable def meanMaxRangeSquare {n : ℕ} (L : Schedule n) : ℝ := by
  classical
  exact (∑ p : Equiv.Perm (Fin n), (gridMax n (rangeError L p)) ^ 2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

def UniformRangeL2Claim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ∀ L : Schedule n, meanMaxRangeSquare L ≤ ε

theorem rangeError_le_tv {n : ℕ} (hn : 0 < n) (L : Schedule n)
    (p : Equiv.Perm (Fin n)) (m : ℕ) : rangeError L p m ≤ histogramTV L p m := by
  classical
  let B : Set ℕ := {0}
  have h := (histogramTV_greatest L p hn m).2 (Set.mem_range_self B)
  have he : rangeError L p m = |histogramMass L p m 0 - poissonMass ((m:ℝ)/n) 0| := by
    unfold rangeError
    rw [occupied_eq hn]
    simp only [poissonMass, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    rw [show (1 - histogramMass L p m 0) - (1 - Real.exp (-((m:ℝ)/n))) =
      Real.exp (-((m:ℝ)/n)) - histogramMass L p m 0 by ring, abs_sub_comm]
  rw [he]
  simpa [B, poissonEvent, Set.indicator] using h

theorem rangeError_le_one {n : ℕ} (hn : 0 < n) (L : Schedule n)
    (p : Equiv.Perm (Fin n)) (m : ℕ) : rangeError L p m ≤ 1 := by
  classical
  have hcard : ((Finset.univ : Finset (Fin n)).filter
      (fun v => visitCount L p m v ≠ 0)).card ≤ n := by
    simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun v => visitCount L p m v ≠ 0))
  have hu : occupied L p m ≤ 1 := by
    unfold occupied
    apply (div_le_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn)).2
    simpa using (show (((Finset.univ : Finset (Fin n)).filter
      (fun v => visitCount L p m v ≠ 0)).card : ℝ) ≤ n by exact_mod_cast hcard)
  have hl : 0 ≤ occupied L p m := by unfold occupied; positivity
  have hx : 0 ≤ (m:ℝ)/n := by positivity
  have hpos := Real.exp_pos (-((m:ℝ)/n))
  have hle : Real.exp (-((m:ℝ)/n)) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hx)
  unfold rangeError
  rw [abs_le]
  constructor <;> linarith

theorem meanMaxRangeSquare_le {n : ℕ} (hn : 0 < n) (L : Schedule n) :
    meanMaxRangeSquare L ≤ uniformHistogramError L := by
  classical
  unfold meanMaxRangeSquare uniformHistogramError
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro p _
  let e := gridMax n (rangeError L p)
  have h0 : 0 ≤ e := by
    change 0 ≤ (Finset.univ : Finset (Fin (n+1))).sup' _
        (fun j => rangeError L p j.val)
    let z : Fin (n+1) := ⟨0, by omega⟩
    exact (abs_nonneg _).trans (Finset.le_sup' (fun j : Fin (n+1) => rangeError L p j.val)
      (Finset.mem_univ z))
  have h1 : e ≤ 1 := by
    unfold e gridMax
    apply Finset.sup'_le
    intro j _
    exact rangeError_le_one hn L p j.val
  have htv : e ≤ gridMax n (histogramTV L p) := by
    unfold e gridMax
    apply Finset.sup'_le
    intro j hj
    exact (rangeError_le_tv hn L p j.val).trans
      (Finset.le_sup' (fun i : Fin (n+1) => histogramTV L p i.val) hj)
  change e^2 ≤ _
  exact (show e^2 ≤ e by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]).trans htv

theorem rangeL2_of_occupancy (h : UniformOccupancyClaim) : UniformRangeL2Claim := by
  intro ε hε
  obtain ⟨N,hN,h⟩ := h ε hε
  exact ⟨N,hN,fun n hn L => (meanMaxRangeSquare_le (hN.trans_le hn) L).trans (h n hn L)⟩

noncomputable def fixedSiteAtom {n b : ℕ} (L : Schedule n) (v : Fin b ↪ Fin n)
    (m : ℕ) (a : Fin b → ℕ) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun p =>
    ∀ i, rawCount L.start (physical L) p m (v i) = a i)).card : ℝ) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

/-- All b sites are prescribed, pairwise distinct; the terminal time is excluded. -/
def FixedSiteAtomClaim : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ b : ℕ, 0 < b → ∀ a : Fin b → ℕ,
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ b ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ L : Schedule n, ∀ v : Fin b ↪ Fin n,
        |fixedSiteAtom L v ⌊α*(n:ℝ)⌋₊ a - ∏ i, poissonMass α (a i)| ≤ ε

#print axioms rawUniform_iff
#print axioms rangeL2_of_occupancy
end Contract
end FiniteGroupBirthday.Latin
