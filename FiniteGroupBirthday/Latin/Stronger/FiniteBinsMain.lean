import FiniteGroupBirthday.Latin.Stronger.FiniteBinsSuffix

/-! # Fixed-dimensional empirical product Poisson law for deterministic time bins

The count at time n is included. The last step is handled by coupling to
a rational interior time, not by applying a mixing bound at the endpoint.
Bin sizes and assignments remain arbitrary and may change with n. -/
open Finset
open scoped BigOperators
namespace FiniteGroupBirthday.Latin.Stronger.FiniteBins
noncomputable section
open Classical Empirical

/-- At the interior fraction (k+1)/(k+2), the discarded fraction is at
most 2/(k+2) once n ≥ k+2. This includes integer rounding. -/
private theorem last_fraction (n k : ℕ) (hn : k+2≤n)
    (g : Fin (k+2)) (hg : g.val=k+1) :
    ((n-interiorTime n (k+2) g:ℕ):ℝ)/n ≤ 2/((k+2:ℕ):ℝ) := by
  let m := interiorTime n (k+2) g
  let r := n*(k+1) % (k+2)
  have hi : 0 < n := by omega
  have hmn : m≤n := (interiorTime_lt hi g).le
  have hR : r < k+2 := Nat.mod_lt _ (by omega)
  have he : (k+2)*m+r=n*(k+1) := by
    simpa [m,r,interiorTime,hg,Nat.mul_comm] using Nat.div_add_mod (n*(k+1)) (k+2)
  have he' : ((k:ℝ)+2)*(m:ℝ)+(r:ℝ)=(n:ℝ)*((k:ℝ)+1) := by exact_mod_cast he
  have hre : (r:ℝ) ≤ n := by exact_mod_cast (show r≤n by omega)
  change ((n-m:ℕ):ℝ)/n ≤ _
  rw [div_le_div_iff₀ (by exact_mod_cast hi : (0:ℝ) < n) (by positivity),
    Nat.cast_sub hmn]
  push_cast
  nlinarith

theorem endpoint_cell_abs {d : ℕ} (x : Fin d → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (L : Schedule n) (bin : Fin n → Fin d),
      avg (fun π => |cell L π bin x-productMass n bin x|) ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4*((d:ℝ)+1)/ε)
  let K := k+2
  let g : Fin K := ⟨k+1,by dsimp [K]; omega⟩
  have hK : 0 < K := by dsimp [K]; omega
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hK
  have small : (1+(d:ℝ))*(2/(K:ℝ)) ≤ ε/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hK').2
    have hl := (div_lt_iff₀ hε).1 hk
    dsimp [K]
    push_cast
    nlinarith
  obtain ⟨N₀,h₀⟩ := interior_cell_abs hK g (by dsimp [g]; omega) x
    (by linarith : 0 < ε/2)
  refine ⟨max K N₀,fun n hn L bin => ?_⟩
  have hnK : K≤n := (le_max_left _ _).trans hn
  have hni := hK.trans_le hnK
  let m := interiorTime n K g
  have hm : m≤n := (interiorTime_lt hni g).le
  let sub := prefixBin hm bin
  let r : ℝ := ((n-m:ℕ):ℝ)/n
  have hr : r ≤ 2/(K:ℝ) := last_fraction n k hnK g rfl
  have est (π : Equiv.Perm (Fin n)) :
      |cell L π bin x-productMass n bin x| ≤
        |cell L π sub x-productMass n sub x| + (1+(d:ℝ))*r := by
    have e₁ := abs_sub_le (cell L π bin x) (cell L π sub x) (productMass n bin x)
    have e₂ := abs_sub_le (cell L π sub x) (productMass n sub x) (productMass n bin x)
    have a : |cell L π bin x-cell L π sub x| ≤ r := cell_prefix_error hm L π bin x
    have b : |productMass n sub x-productMass n bin x| ≤ (d:ℝ)*r := by
      rw [abs_sub_comm]
      exact productMass_prefix_error hm bin x
    linarith
  have h := avg_mono est
  rw [avg_add,avg_const] at h
  have ha := h₀ n ((le_max_right _ _).trans hn) L sub
  have hb := (mul_le_mul_of_nonneg_left hr (by positivity : 0≤1+(d:ℝ))).trans small
  linarith

/-- Actual endpoint theorem. The threshold is uniform in all Latin schedules
and all assignments of n positive times to the prescribed d bins. -/
theorem empirical_product_poisson : Claim := by
  classical
  intro d _ ε hε
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/ε)
  let M : ℝ := (((J+1)^d:ℕ):ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  let h := ε/(2*M)
  have hh : 0 < h := by dsimp [h]; positivity
  have htail : 1/((J:ℝ)+1) ≤ ε/2 := by
    apply (div_le_iff₀ (by positivity)).2
    have hl := (div_lt_iff₀ hε).1 hJ
    nlinarith
  let Ns := fun c : Box d J => (endpoint_cell_abs (unbox c) hh).choose
  let N := max 1 (∑ c : Box d J, Ns c)
  have hN : 0 < N := Nat.zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨N,hN,fun n hn L bin => ?_⟩
  have hni : 0 < n := hN.trans_le hn
  have hni' : (n:ℝ) ≠ 0 := by exact_mod_cast hni.ne'
  let S := univ.filter (fun z : Box d n => ∀ j,(z j).val ≤ J)
  have hcut := avg_mono (fun π => binTV_truncate L π bin J)
  rw [avg_add,avg_const,avg_finset_sum,div_self hni'] at hcut
  have hhead :
      (∑ z ∈ S, avg (fun π => |cell L π bin (unbox z)-productMass n bin (unbox z)|)) ≤ M*h := by
    calc
      _ ≤ ∑ _z ∈ S, h := by
        apply Finset.sum_le_sum
        intro z hz
        let c : Box d J := fun j => ⟨(z j).val,Nat.lt_succ_of_le ((mem_filter.mp hz).2 j)⟩
        have hi : Ns c ≤ ∑ y : Box d J, Ns y :=
          Finset.single_le_sum (fun y _ => Nat.zero_le (Ns y)) (mem_univ c)
        exact (endpoint_cell_abs (unbox c) hh).choose_spec n
          (hi.trans ((le_max_right _ _).trans hn)) L bin
      _ = (S.card:ℝ)*h := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        have hS : S.card ≤ (J+1)^d := head_card_le d n J
        have hcast : (S.card:ℝ) ≤ M := by
          change (S.card:ℝ) ≤ (((J+1)^d:ℕ):ℝ)
          exact_mod_cast hS
        exact mul_le_mul_of_nonneg_right hcast hh.le
  have he : M*h=ε/2 := by dsimp [h]; field_simp [hM.ne'] <;> ring
  exact (hcut.trans (add_le_add hhead htail)).trans (by rw [he]; linarith)

#print axioms empirical_product_poisson
end
end FiniteGroupBirthday.Latin.Stronger.FiniteBins
