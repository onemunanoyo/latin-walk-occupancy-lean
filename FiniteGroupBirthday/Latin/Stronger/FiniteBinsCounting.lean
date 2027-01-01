import FiniteGroupBirthday.Latin.Stronger.FiniteBinsHitSum

/-! # Count the compatible time assignments

Ignoring collisions, slots choose stored times independently within their
bins, giving a product. Restoring distinctness loses no more maps than
discarding all noninjective maps (even ones outside the bin constraints).
This remains a useful absolute bound when some bins are empty. -/

open Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.FiniteBins
noncomputable section
open Classical SeparatedTimes UniformMomentBridge

variable {m R d : ℕ}

def fitSet (bin : Fin m → Fin d) (j : Fin R → Fin d) : Finset (Alloc R m) :=
  univ.filter (fun e => ∀ k, bin (e k) = j k)

private def coordEquiv (bin : Fin m → Fin d) (j : Fin R → Fin d) :
    {f : Fin R → Fin m // ∀ k, bin (f k) = j k} ≃
       ((k : Fin R) → {t : Fin m // bin t = j k}) where
  toFun f k := ⟨f.val k, f.property k⟩
  invFun u := ⟨fun k => (u k).val, fun k => (u k).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def fitInjEquiv (bin : Fin m → Fin d) (j : Fin R → Fin d) :
    {f : Fin R → Fin m // (∀ k, bin (f k) = j k) ∧ Function.Injective f} ≃
      {e : Alloc R m // ∀ k, bin (e k) = j k} where
  toFun f := ⟨⟨f.val,f.property.2⟩,f.property.1⟩
  invFun e := ⟨e.val.toFun,e.property,e.val.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def injEquiv (R m : ℕ) :
    {f : Fin R → Fin m // Function.Injective f} ≃ Alloc R m where
  toFun f := ⟨f.val,f.property⟩
  invFun e := ⟨e.toFun,e.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A two-sided cardinal comparison without any asymptotic hypotheses.
The upper bound on collisions is exactly m^R - (m)_R in additive form. -/
theorem fitSet_card_bounds (bin : Fin m → Fin d) (j : Fin R → Fin d) :
    let U := ∏ k, (univ.filter (fun t => bin t = j k)).card
    (fitSet bin j).card ≤ U ∧ U + m.descFactorial R ≤ (fitSet bin j).card + m^R := by
  classical
  let A := (univ : Finset (Fin R → Fin m)).filter (fun f => ∀ k, bin (f k) = j k)
  let I := fun f : Fin R → Fin m => Function.Injective f
  have hfull : A.card = ∏ k, (univ.filter (fun t => bin t = j k)).card := by
    have h := Fintype.card_congr (coordEquiv bin j)
    simpa only [A,Fintype.card_pi,Fintype.card_subtype] using h
  have hfit : (A.filter I).card = (fitSet bin j).card := by
    have h := Fintype.card_congr (fitInjEquiv bin j)
    simpa only [A,I,fitSet,Finset.filter_filter,Fintype.card_subtype] using h
  have hall : ((univ : Finset (Fin R → Fin m)).filter I).card = m.descFactorial R := by
    have h := Fintype.card_congr (injEquiv R m)
    simpa only [I,Fintype.card_subtype,card_alloc] using h
  have hpow : (univ : Finset (Fin R → Fin m)).card = m^R := by simp [Fintype.card_fun]
  have h₁ := Finset.card_filter_add_card_filter_not (s := A) I
  have h₂ := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin R → Fin m))) I
  have h₃ : (A.filter (fun f => ¬ I f)).card ≤
      ((univ : Finset (Fin R → Fin m)).filter (fun f => ¬ I f)).card := by
    apply Finset.card_le_card
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩
  dsimp only
  rw [hfit,hfull] at h₁
  rw [hall,hpow] at h₂
  omega

/-- Integer part of a fixed rational time is below the unrounded time. -/
private theorem mean_floor_le {n K : ℕ} (hn : 0<n) (hK : 0<K) (g : Fin K) :
    ((interiorTime n K g : ℕ):ℝ)/n ≤ (g.val:ℝ)/K := by
  have hx : interiorTime n K g * K ≤ n*g.val := Nat.div_mul_le_self _ _
  have hr : ((interiorTime n K g:ℕ):ℝ)*K ≤ (n:ℝ)*g.val := by exact_mod_cast hx
  apply (div_le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)
                          (by exact_mod_cast hK : (0:ℝ)<K)).2
  simpa [mul_comm] using hr

/-- Difference between the scaled count of compatible *injective* assignments
and the independent per-slot bin-rate product is O(R²/n), irrespective of bins. -/
theorem fitSet_rate_error {n K : ℕ} (hn : 0<n) (hK : 0<K) (g : Fin K)
    (bin : Fin (interiorTime n K g) → Fin d) (j : Fin R → Fin d) :
    |((fitSet bin j).card:ℝ)/(n:ℝ)^R - ∏ k, rate n bin (j k)| ≤ (R:ℝ)^2/n := by
  classical
  let m := interiorTime n K g
  let z := (n:ℝ)^R
  let U := ∏ k, (univ.filter (fun t => bin t = j k)).card
  let A := (fitSet bin j).card
  have hz : 0<z := by dsimp [z]; positivity
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hr : (∏ k, rate n bin (j k)) = (U:ℝ)/z := by
    dsimp only [rate,z,U]
    simp only [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Nat.cast_prod]
  obtain ⟨hle,hbad⟩ := fitSet_card_bounds bin j
  have hA : (A:ℝ) ≤ U := by exact_mod_cast hle
  have hcoll : (U:ℝ) + (m.descFactorial R:ℝ) ≤ (A:ℝ)+(m:ℝ)^R := by
    exact_mod_cast hbad
  have hpow : (m:ℝ)^R/z ≤ ((g.val:ℝ)/K)^R := by
    change (m:ℝ)^R/(n:ℝ)^R ≤ _
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) (mean_floor_le hn hK g) R
  have hnorm := normalized_descFactorial_error hn hK g R
  change |(m.descFactorial R:ℝ)/z-((g.val:ℝ)/K)^R| ≤ (R:ℝ)^2/n at hnorm
  have hdef : (U:ℝ)/z-(A:ℝ)/z ≤ (m:ℝ)^R/z-(m.descFactorial R:ℝ)/z := by
    rw [← sub_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hz.le
  rw [hr, abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right hA hz.le))]
  linarith [(abs_le.mp hnorm).1]

/-- Combine the two comparisons: actual marked-site mixed moment vs the
product of per-slot Poisson rates (times the usual factorial factors).
Valid for arbitrary positive total order and all bin assignments. -/
theorem binned_factorial_rate (K : ℕ) (hK : 0<K) (g : Fin K) (hg : 0<g.val)
    (r : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ N : ℕ, 0<N ∧ ∀ n : ℕ, N ≤ n → ∀ (L : Schedule n)
      (d : ℕ) (I : Type) [Fintype I] (v : I ↪ Fin n)
      (a : I × Fin d → ℕ) (num : Fin (r+1) ≃ Slots a)
      (bin : Fin (interiorTime n K g) → Fin d),
      let D := ∏ i : I × Fin d, ((a i).factorial : ℝ)
      |(∑ π : Equiv.Perm (Fin n), ∏ i : I × Fin d,
          ((visits L π bin (v i.1) i.2).choose (a i):ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)):ℝ) -
        (∏ k : Fin (r+1), rate n bin (num k).1.2)/D| ≤ δ/D := by
  classical
  obtain ⟨N₁,hN₁,h₁⟩ := uniform_binned_moment_to_count K hK g hg r (δ/2) (by linarith)
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (((r+1:ℕ):ℝ)^2/(δ/2))
  refine ⟨max N₁ N₀,by omega,?_⟩
  intro n hn L d I _ v a num bin
  let D := ∏ i : I × Fin d, ((a i).factorial : ℝ)
  let A := Finset.univ.filter (Fits bin num)
  let z := (n:ℝ)^(r+1)
  let M := (∑ π : Equiv.Perm (Fin n), ∏ i : I × Fin d,
          ((visits L π bin (v i.1) i.2).choose (a i):ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)):ℝ)
  let P := ∏ k : Fin (r+1), rate n bin (num k).1.2
  have hD : 0<D := Finset.prod_pos (fun i _ => by positivity)
  have hnpos : 0<n := by omega
  have hc : |M-(A.card:ℝ)/z/D| ≤ (δ/2)/D := h₁ n (by omega) L d I v a num bin
  have hAeq : fitSet bin (fun k => (num k).1.2) = A := by
    ext e
    simp only [A,fitSet,Finset.mem_filter,Finset.mem_univ,true_and,Fits]
  have hnorm := fitSet_rate_error hnpos hK g bin (fun k => (num k).1.2)
  rw [hAeq] at hnorm
  have hN₀ : (N₀:ℝ) ≤ n := by exact_mod_cast (show N₀ ≤ n by omega)
  have hsmall : ((r+1:ℕ):ℝ)^2/n ≤ δ/2 := by
    apply (div_le_iff₀ (by exact_mod_cast hnpos : (0:ℝ)<n)).2
    have h := (div_lt_iff₀ (by linarith : 0<δ/2)).1 (h₀.trans_le hN₀)
    linarith
  have hi : |(A.card:ℝ)/z/D-P/D| ≤ (δ/2)/D := by
    rw [← sub_div,abs_div,abs_of_pos hD]
    exact div_le_div_of_nonneg_right (hnorm.trans hsmall) hD.le
  change |M-P/D| ≤ δ/D
  calc
    _ ≤ |M-(A.card:ℝ)/z/D| + |(A.card:ℝ)/z/D-P/D| := abs_sub_le _ _ _
    _ ≤ (δ/2)/D+(δ/2)/D := add_le_add hc hi
    _ = _ := by ring

end
end FiniteGroupBirthday.Latin.Stronger.FiniteBins
