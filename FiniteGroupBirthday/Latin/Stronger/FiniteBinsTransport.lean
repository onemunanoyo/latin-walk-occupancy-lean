import FiniteGroupBirthday.Latin.GroupTransport
import FiniteGroupBirthday.Latin.Stronger.FiniteBinsMain

/-! # Finite-bin product Poisson law with arbitrary labels and for groups

The empirical cell and product comparator are defined on actual path
counts. Every bin assignment is deterministic and assigns time index t
to the positive visit t.val+1, including the terminal visit. The distance
used here retains the canonical checked finite positive-excess formula.
-/

open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger
namespace FiniteBinsTransport

open Contract Transport
noncomputable section

/-- Visits of a state in a given bin of an arbitrary actual path. -/
def pathBinVisits {S : Type*} {m d : ℕ} (z : ℕ → S)
    (bin : Fin m → Fin d) (s : S) (j : Fin d) : ℕ :=
  Nat.card {t : Fin m // bin t = j ∧ z (t.val+1) = s}

/-- Empirical probability mass of one vector of actual bin counts. -/
def pathBinCell {S : Type*} [Fintype S] {m d : ℕ} (z : ℕ → S)
    (bin : Fin m → Fin d) (x : Fin d → ℕ) : ℝ := by
  classical
  exact Empirical.avg (fun s : S => if pathBinVisits z bin s = x then 1 else 0)

/-- Positive excess on the complete empirical support box. The comparator
has rates equal to bin cardinalities divided by full length n. -/
def pathBinTV {S : Type*} [Fintype S] {m d : ℕ} (n : ℕ) (z : ℕ → S)
    (bin : Fin m → Fin d) : ℝ :=
  ∑ x : Fin d → Fin (m+1), max
    (pathBinCell z bin (fun j => (x j).val) -
      FiniteBins.productMass n bin (fun j => (x j).val)) 0

private theorem avg_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : A → ℝ) (g : B → ℝ) (h : ∀ a, f a = g (e a)) :
    Empirical.avg f = Empirical.avg g := by
  unfold Empirical.avg
  have hs : (∑ a, f a) = ∑ b, g b := by
    apply Fintype.sum_equiv e
    exact h
  rw [hs, Fintype.card_congr e]

variable {S C : Type*} {n m d : ℕ}

/-- Relabeling every visited state preserves the cardinality of each
bin-specific hit set, regardless of the time assignment. -/
theorem visits_path_eq (L : Schedule n) (p : Equiv.Perm (Fin n))
    (es : Fin n ≃ S) (z : ℕ → S)
    (hpath : ∀ k : ℕ, k ≤ n → es (stateAt L p k) = z k)
    (hm : m ≤ n) (bin : Fin m → Fin d) (v : Fin n) (j : Fin d) :
    FiniteBins.visits L p bin v j = pathBinVisits z bin (es v) j := by
  classical
  unfold FiniteBins.visits SiteMomentReduction.hitCard pathBinVisits
  rw [Fintype.card_eq_nat_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl (Fin m))
  intro t
  simp only [Equiv.refl_apply]
  have ht : t.val+1 ≤ n := (Nat.succ_le_of_lt t.isLt).trans hm
  rw [← hpath _ ht, es.injective.eq_iff]

theorem cell_path_eq [Fintype S] (L : Schedule n) (p : Equiv.Perm (Fin n))
    (es : Fin n ≃ S) (z : ℕ → S)
    (hpath : ∀ k : ℕ, k ≤ n → es (stateAt L p k) = z k)
    (hm : m ≤ n) (bin : Fin m → Fin d) (x : Fin d → ℕ) :
    FiniteBins.cell L p bin x = pathBinCell z bin x := by
  classical
  unfold FiniteBins.cell pathBinCell
  apply avg_equiv es
  intro v
  have hv : FiniteBins.visits L p bin v = pathBinVisits z bin (es v) := by
    funext j
    exact visits_path_eq L p es z hpath hm bin v j
  rw [hv]

theorem binTV_path_eq [Fintype S] (L : Schedule n) (p : Equiv.Perm (Fin n))
    (es : Fin n ≃ S) (z : ℕ → S)
    (hpath : ∀ k : ℕ, k ≤ n → es (stateAt L p k) = z k)
    (hm : m ≤ n) (bin : Fin m → Fin d) :
    FiniteBins.binTV L p bin = pathBinTV n z bin := by
  classical
  unfold FiniteBins.binTV pathBinTV
  apply Finset.sum_congr rfl
  intro x _
  rw [cell_path_eq L p es z hpath hm bin]

/-- The mean positive-excess distance for the raw labeled walk, averaging
over all actual bijective orderings of colors. -/
def labeledBinError [Fintype S] [Fintype C] (s₀ : S)
    (F : Fin n → LatinStep S C) (bin : Fin n → Fin d) : ℝ := by
  classical
  letI : Fintype (Fin n ≃ C) := Fintype.ofFinite _
  exact Empirical.avg (fun q : Fin n ≃ C =>
    pathBinTV n (run s₀ (unpack F) q) bin)

theorem labeled_error_encode [Fintype S] [Fintype C]
    (es : Fin n ≃ S) (ec : Fin n ≃ C) (s₀ : S)
    (F : Fin n → LatinStep S C) (bin : Fin n → Fin d) :
    Empirical.avg (fun p => FiniteBins.binTV (encode es ec s₀ F) p bin) =
      labeledBinError s₀ F bin := by
  classical
  letI : Fintype (Fin n ≃ C) := Fintype.ofFinite _
  unfold labeledBinError
  apply avg_equiv (orderingEquiv ec)
  intro p
  change FiniteBins.binTV (encode es ec s₀ F) p bin =
    pathBinTV n (run s₀ (unpack F) (p.trans ec)) bin
  exact binTV_path_eq _ _ es _ (fun k _ => state_encode es ec s₀ F p k) le_rfl bin

/-- For every fixed positive dimension, a single threshold applies to all
finite label sets, schedules, deterministic starts, and time assignments. -/
theorem labeled_bins :
    ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
      ∀ n ≥ N, ∀ (S C : Type*) [Fintype S] [Fintype C],
      Fintype.card S = n → Fintype.card C = n →
      ∀ (s₀ : S) (F : Fin n → LatinStep S C) (bin : Fin n → Fin d),
        labeledBinError s₀ F bin ≤ ε := by
  intro d hd ε hε
  obtain ⟨N,hN,h⟩ := FiniteBins.empirical_product_poisson d hd ε hε
  refine ⟨N,hN,?_⟩
  intro n hn S C _ _ hs hc s₀ F bin
  classical
  let es : Fin n ≃ S := (Fintype.equivFinOfCardEq hs).symm
  let ec : Fin n ≃ C := (Fintype.equivFinOfCardEq hc).symm
  rw [← labeled_error_encode es ec s₀ F bin]
  exact h n hn (encode es ec s₀ F) bin

section Groups

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Binwise empirical distance on the actual ordered group prefix products. -/
def groupBinError (bin : Fin (Fintype.card G) → Fin d) : ℝ := by
  classical
  let n := Fintype.card G
  letI : Fintype (Fin n ≃ G) := Fintype.ofFinite _
  exact Empirical.avg (fun q : Fin n ≃ G =>
    pathBinTV n (FiniteGroupBirthday.prefixProduct q) bin)

theorem group_error_encode (e : Fin (Fintype.card G) ≃ G)
    (bin : Fin (Fintype.card G) → Fin d) :
    Empirical.avg (fun p => FiniteBins.binTV (groupSchedule e) p bin) =
      groupBinError (G := G) bin := by
  classical
  letI : Fintype (Fin (Fintype.card G) ≃ G) := Fintype.ofFinite _
  unfold groupBinError
  apply avg_equiv (orderingEquiv e)
  intro p
  change FiniteBins.binTV (groupSchedule e) p bin =
    pathBinTV (Fintype.card G) (FiniteGroupBirthday.prefixProduct (p.trans e)) bin
  exact binTV_path_eq _ _ e _ (stateAt_group e p) le_rfl bin

/-- The finite-bin product-Poisson conclusion for every finite group, on
its actual original prefix-product walk. No commutativity is required. -/
theorem group_bins :
    ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
      ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
      N ≤ Fintype.card G →
      ∀ bin : Fin (Fintype.card G) → Fin d, groupBinError (G := G) bin ≤ ε := by
  intro d hd ε hε
  obtain ⟨N,hN,h⟩ := FiniteBins.empirical_product_poisson d hd ε hε
  refine ⟨N,hN,?_⟩
  intro G _ _ _ hn bin
  classical
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  rw [← group_error_encode e bin]
  exact h (Fintype.card G) hn (groupSchedule e) bin

end Groups

#print axioms visits_path_eq
#print axioms labeled_error_encode
#print axioms group_error_encode
#print axioms labeled_bins
#print axioms group_bins

end
end FiniteBinsTransport
end FiniteGroupBirthday.Latin.Stronger
