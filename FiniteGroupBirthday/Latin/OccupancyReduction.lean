import FiniteGroupBirthday.Latin.Empirical

/-! Terminal interpolation uses only times floor(n*j/K) with 0 ≤ j < K.
The terminal time is never an assumption of the interior theorem. -/
noncomputable section
open scoped BigOperators
namespace FiniteGroupBirthday.Latin
open Empirical

theorem histogramTV_at_zero {n : ℕ} (L : Schedule n) (π : Equiv.Perm (Fin n)) (hn : 0<n) :
    histogramTV L π 0 = 0 := by
  classical
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [histogramTV, histogramMass, visitCount, poissonMass, hn']

theorem histogramTV_forward {n : ℕ} (L : Schedule n) (π : Equiv.Perm (Fin n))
    (hn : 0<n) (a k : ℕ) :
    histogramTV L π (a+k) ≤ histogramTV L π a + (k:ℝ)*(2/n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu := (abs_le.mp (histogramTV_one_step L π hn (a+k))).2
    rw [Nat.add_succ, Nat.cast_succ]
    linarith

/-- Exact integer rounding of the j/K grid, without ever taking a sampled j=K. -/
def interiorTime (n K : ℕ) (j : Fin K) := n*j.val/K

theorem interiorTime_lt {n K : ℕ} (hn : 0<n) (j : Fin K) :
    interiorTime n K j < n := by
  unfold interiorTime
  have hj := j.isLt
  have hK : 0 < K := by omega
  exact (Nat.div_lt_iff_lt_mul hK).2 (Nat.mul_lt_mul_of_pos_left hj hn)

/-- Every time including n has an earlier rational-interior grid time nearby. -/
theorem interiorTime_cover (n K m : ℕ) (hK : 0<K) (hm : m≤n) :
    ∃ j : Fin K, interiorTime n K j ≤ m ∧ m-interiorTime n K j ≤ n/K+K := by
  obtain ⟨j,hj,hgap⟩ := grid_cover n K m hK hm
  have hmul : (n/K)*K ≤ n := Nat.div_mul_le_self n K
  have hlo : (n/K)*j.val ≤ interiorTime n K j := by
    unfold interiorTime
    apply (Nat.le_div_iff_mul_le hK).2
    calc
      _ = ((n/K)*K)*j.val := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hmul
  have hns : n < (n/K+1)*K := by
    have hd := Nat.div_add_mod n K
    have hr := Nat.mod_lt n hK
    rw [Nat.add_mul, one_mul, Nat.mul_comm (n/K) K]
    omega
  have hup : interiorTime n K j ≤ (n/K+1)*j.val := by
    apply Nat.le_of_lt_succ
    unfold interiorTime
    apply (Nat.div_lt_iff_lt_mul hK).2
    calc
      n*j.val ≤ ((n/K+1)*K)*j.val := Nat.mul_le_mul_right _ hns.le
      _ = ((n/K+1)*j.val)*K := by ring
      _ < (((n/K+1)*j.val)+1)*K := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hK
  have hmax : interiorTime n K j ≤ n := by
    by_cases hn : n=0
    · simp [interiorTime,hn]
    · exact (interiorTime_lt (Nat.pos_of_ne_zero hn) j).le
  have hleft : interiorTime n K j ≤ gridPoint n K j := le_min hmax hup
  have hright : gridPoint n K j ≤ (n/K)*j.val + j.val := by
    simpa [gridPoint, Nat.add_mul] using (Nat.min_le_right n ((n/K+1)*j.val))
  have hjlt := j.isLt
  exact ⟨j,hleft.trans hj,by omega⟩

theorem avg_weight {A : Type*} [Fintype A] (f : A → ℝ) :
    (∑ i, ((Fintype.card A : ℝ)⁻¹) * f i) = avg f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

/-- Quantitative endpoint completion from finitely many interior means. -/
theorem uniformHistogramError_of_mesh {n K : ℕ} (L : Schedule n) (hn : 0<n)
    (hK : 0<K) (a : ℝ)
    (havg : ∀ j : Fin K, avg (fun π => histogramTV L π (interiorTime n K j)) ≤ a) :
    uniformHistogramError L ≤ ((n/K+K : ℕ):ℝ)*(2/n) + (K:ℝ)*a := by
  classical
  let Ω := Equiv.Perm (Fin n)
  let w := fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹
  have hw : ∀ π, 0 ≤ w π := by intro π; dsimp [w]; positivity
  have hw1 : ∑ π, w π = 1 := by
    simpa [w] using (avg_weight (fun _ : Ω => (1:ℝ))).trans (avg_const 1)
  have htv : ∀ (π : Ω) (m : ℕ), 0 ≤ histogramTV L π m := by
    intro π m
    unfold histogramTV
    apply Finset.sum_nonneg
    intro j _
    exact le_max_right _ _
  have hgrid (i : Fin K) :
      (∑ π, w π * histogramTV L π (interiorTime n K i)) ≤ a := by
    simpa only [w, avg_weight] using havg i
  have hcover (m : ℕ) (hm : m≤n) :
      ∃ j : Fin K, ∀ π : Ω, histogramTV L π m ≤
        ((n/K+K:ℕ):ℝ)*(2/n) + histogramTV L π (interiorTime n K j) := by
    obtain ⟨j,hj,hgap⟩ := interiorTime_cover n K m hK hm
    refine ⟨j, fun π => ?_⟩
    have h := histogramTV_forward L π hn (interiorTime n K j) (m-interiorTime n K j)
    have heq : interiorTime n K j + (m - interiorTime n K j) = m := by omega
    rw [heq] at h
    have hg : ((m-interiorTime n K j:ℕ):ℝ) ≤ ((n/K+K:ℕ):ℝ) := by exact_mod_cast hgap
    linarith [mul_le_mul_of_nonneg_right hg (show (0:ℝ)≤2/n by positivity)]
  have hj := grid_expectation n (fun π => histogramTV L π) (interiorTime n K) w a
    (((n/K+K:ℕ):ℝ)*(2/n)) hw hw1 htv hgrid hcover
  change avg (fun π : Ω => gridMax n (histogramTV L π)) ≤ _
  rw [← avg_weight]
  simpa only [w, Fintype.card_fin] using hj

/-- Positive fixed rational times only, with the same n-independent denominator K
for every schedule. An explicit prerequisite, not an asserted probability theorem. -/
def RationalInteriorTV : Prop :=
  ∀ K : ℕ, 0<K → ∀ j : Fin K, 0<j.val → ∀ e : ℝ, 0<e →
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ L : Schedule n,
      avg (fun π => histogramTV L π (interiorTime n K j)) ≤ e

theorem uniformOccupancy_of_interior (hinterior : RationalInteriorTV) : UniformOccupancyClaim := by
  classical
  intro ε hε
  obtain ⟨K,hKbig⟩ := exists_nat_gt (8/ε)
  have hk' : (0:ℝ)<K := lt_trans (by positivity : 0 < 8/ε) hKbig
  have hk : 0<K := by exact_mod_cast hk'
  let a : ℝ := ε/(2*K)
  have ha : 0<a := by dsimp [a]; positivity
  have hf (j : Fin K) : ∃ Nj : ℕ, ∀ n : ℕ, Nj≤n → ∀ L : Schedule n,
      avg (fun π => histogramTV L π (interiorTime n K j)) ≤ a := by
    by_cases hj : j.val=0
    · refine ⟨1, fun n hn L => ?_⟩
      have hp : 0<n := by omega
      have ht : interiorTime n K j=0 := by simp [interiorTime,hj]
      simp_rw [ht,histogramTV_at_zero L _ hp]
      rw [avg_const]
      exact ha.le
    · exact hinterior K hk j (Nat.pos_of_ne_zero hj) a ha
  choose Ns hNs using hf
  let N := max (K*K) (∑ j : Fin K, Ns j)
  have hN : 0<N := lt_of_lt_of_le (Nat.mul_pos hk hk) (le_max_left _ _)
  refine ⟨N,hN,?_⟩
  intro n hn L
  have hp : 0<n := hN.trans_le hn
  have hp' : (0:ℝ)<n := by exact_mod_cast hp
  have hk2 : K*K≤n := (le_max_left _ _).trans hn
  have hg (j : Fin K) : avg (fun π => histogramTV L π (interiorTime n K j)) ≤ a := by
    have hl : Ns j ≤ ∑ i : Fin K, Ns i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (Ns i)) (Finset.mem_univ j)
    exact hNs j n (hl.trans ((le_max_right _ _).trans hn)) L
  have hm := uniformHistogramError_of_mesh L hp hk a hg
  have hd : ((n/K : ℕ):ℝ)*(K:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n K
  have hsq : (K:ℝ)*K≤n := by exact_mod_cast hk2
  have hspace : ((n/K+K:ℕ):ℝ)*(2/(n:ℝ)) ≤ 4/(K:ℝ) := by
    rw [Nat.cast_add, ← mul_div_assoc, div_le_div_iff₀ hp' hk']
    nlinarith
  have hεK : 4/(K:ℝ) ≤ ε/2 := by
    apply (div_le_iff₀ hk').2
    have h := (div_lt_iff₀ hε).1 hKbig
    nlinarith
  have hKa : (K:ℝ)*a=ε/2 := by
    dsimp [a]
    field_simp [ne_of_gt hk'] <;> ring
  rw [hKa] at hm
  linarith

/-- Uniform fixed-cell hypotheses only; no assertion of joint or TV convergence
is hidden in this premise. Both estimates use the *same* permutation in the
joint law, and they are uniform in schedules as well as marked sites. -/
def RationalSiteApprox : Prop :=
  ∀ K : ℕ, 0<K → ∀ g : Fin K, 0<g.val → ∀ c : ℕ, ∀ δ : ℝ, 0<δ →
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ L : Schedule n,
      let m := interiorTime n K g
      let p := poissonMass ((m:ℝ)/n) c
      (∀ x, |one L m c x - p| ≤ δ) ∧
        (∀ x y, x ≠ y → |two L m c x y - p^2| ≤ δ)

theorem rationalInteriorTV_of_sites (hsites : RationalSiteApprox) : RationalInteriorTV := by
  classical
  intro K hK g hg ε hε
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/ε)
  let M : ℝ := (J:ℝ)+1
  have hM : 0<M := by dsimp [M]; positivity
  have htail : 1/M ≤ ε/2 := by
    apply (div_le_iff₀ hM).2
    have hh := (div_lt_iff₀ hε).1 hJ
    dsimp [M]
    nlinarith
  let h := ε/(2*M)
  have hh : 0<h := by dsimp [h]; positivity
  let δ := h^2/4
  have hδ : 0<δ := by dsimp [δ]; positivity
  let N := fun c : Fin (J+1) => (hsites K hK g hg c.val δ hδ).choose
  obtain ⟨N0,hN0⟩ := exists_nat_gt (1/δ)
  let threshold := max N0 (∑ c : Fin (J+1), N c)
  refine ⟨threshold, ?_⟩
  intro n hn L
  have hn0 : N0≤n := (le_max_left _ _).trans hn
  have hn0' : (N0:ℝ)≤n := by exact_mod_cast hn0
  have hn' : 0<(n:ℝ) := lt_of_lt_of_le (lt_trans (by positivity : 0<1/δ) hN0) hn0'
  have hnpos : 0<n := by exact_mod_cast hn'
  have hinv : 1/(n:ℝ) ≤ δ := by
    apply (div_le_iff₀ hn').2
    have hlt := (div_lt_iff₀ hδ).1 (hN0.trans_le hn0')
    linarith
  let m := interiorTime n K g
  have hmn : (m:ℝ)≤n := by exact_mod_cast (interiorTime_lt hnpos g).le
  have herr (c : ℕ) (hc : c≤J) :
      avg (fun π => (histogramMass L π m c - poissonMass ((m:ℝ)/n) c)^2) ≤ h^2 := by
    let i : Fin (J+1) := ⟨c,by omega⟩
    have hi : N i ≤ ∑ j : Fin (J+1), N j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)
    have hni := hi.trans ((le_max_right _ _).trans hn)
    have hs := (hsites K hK g hg i.val δ hδ).choose_spec n hni L
    let p := poissonMass ((m:ℝ)/n) c
    have hp : 0 ≤ p := poissonMass_nonneg _ (by positivity) _
    have hp1 : p ≤ 1 := by
      have hs1 := (poissonEvent_bounds ((m:ℝ)/n) (by positivity) ({c} : Set ℕ)).2
      simpa [p, poissonEvent, Set.indicator] using hs1
    have he := histogram_mse_le L hnpos m c p δ δ hp hδ.le hδ.le hs.1 hs.2
    have hmul := mul_le_mul_of_nonneg_right hp1 hδ.le
    change avg (fun π => (histogramMass L π m c - p)^2) ≤ h^2
    have hd : 4*δ=h^2 := by dsimp [δ]; ring
    nlinarith
  have htot := avgTV_le_of_cell_mse L hnpos m J h hh herr
  have hterm : (m:ℝ)/((n:ℝ)*M) ≤ 1/M := by
    apply (div_le_div_iff₀ (mul_pos hn' hM) hM).2
    nlinarith [mul_le_mul_of_nonneg_right hmn hM.le]
  have heq : M*h=ε/2 := by dsimp [h]; field_simp [ne_of_gt hM] <;> ring
  change avg (fun π => histogramTV L π m) ≤ ε
  change avg (fun π => histogramTV L π m) ≤ M*h + (m:ℝ)/((n:ℝ)*M) at htot
  linarith

theorem uniformOccupancy_of_sites (hsites : RationalSiteApprox) : UniformOccupancyClaim :=
  uniformOccupancy_of_interior (rationalInteriorTV_of_sites hsites)

#print axioms uniformOccupancy_of_sites

#print axioms histogramTV_at_zero
#print axioms uniformHistogramError_of_mesh
#print axioms uniformOccupancy_of_interior
end FiniteGroupBirthday.Latin
end
