import FiniteGroupBirthday.Latin.LongGapEstimate

/-! Explicit scalar estimates for the separated joint-hit law. The lower
bound M ≥ n/K expresses the linear-size reservoir at any fixed rational
interior time. The proof is elementary and uses a single Archimedean
threshold, rather than an unspecified asymptotic constant. -/
namespace FiniteGroupBirthday.Latin.LongGapAsymptotics

open ConditionalReservoir PathFactorization LongGapEstimate
open scoped BigOperators

private theorem scaled_error_algebra {x y k d z η : ℝ} (r : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
    (hxy : x ≤ k*y) (hd : 0 < d) (hdhalf : (1/2:ℝ) ≤ d) (hd1 : d ≤ 1)
    (L : ℝ) (hL : 1 ≤ L) (hs : L ≤ Real.sqrt x)
    (hlx : L ≤ x)
    (hc : 1-d ≤ ((4*(r+1):ℕ):ℝ)^2 / y)
    (herr : |z-(1/x)^(r+1)| ≤
      ((1/y)^r*((r+1:ℕ):ℝ)*(x*((3*x*Real.sqrt x+9*x)/y^3)/y) +
        ((4*(r+1):ℕ):ℝ)^2/y^(r+2) +
        (1/x)^(r+1)*(1-d))/d)
    (hη : 2*(12*((r+1:ℕ):ℝ)*k^(r+4) +
      ((4*(r+1):ℕ):ℝ)^2*k^(r+2) + ((4*(r+1):ℕ):ℝ)^2*k) ≤ η*L) :
    |z*x^(r+1)-1| ≤ η := by
  let B := ((4*(r+1):ℕ):ℝ)^2
  let e := (1/y)^r*((r+1:ℕ):ℝ)*(x*((3*x*Real.sqrt x+9*x)/y^3)/y)
  let b := B/y^(r+2)
  let c := (1/x)^(r+1)
  let C := 12*((r+1:ℕ):ℝ)*k^(r+4) + B*k^(r+2) + B*k
  have hLs : 0 < L := by linarith
  have hratio : x/y ≤ k := (div_le_iff₀ hy).2 hxy
  have hratnon : 0 ≤ x/y := by positivity
  have hS : 1 ≤ Real.sqrt x := hL.trans hs
  have hSq := Real.sq_sqrt hx.le
  have hfactor : (3*Real.sqrt x+9)/x ≤ 12/L := by
    apply (div_le_div_iff₀ hx hLs).2
    calc
      _ ≤ (12*Real.sqrt x)*L := mul_le_mul_of_nonneg_right (by linarith) hLs.le
      _ ≤ (12*Real.sqrt x)*Real.sqrt x :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 12*x := by nlinarith
  have hInv : 1/x ≤ 1/L := one_div_le_one_div_of_le hLs hlx
  have heq : x^(r+1)*e =
      ((r+1:ℕ):ℝ)*(x/y)^(r+4)*((3*Real.sqrt x+9)/x) := by
    unfold e
    simp only [div_pow, one_pow, pow_add, pow_one]
    field_simp [hx.ne',hy.ne'] <;> ring
  have heBound : x^(r+1)*e ≤ (12*((r+1:ℕ):ℝ)*k^(r+4))/L := by
    rw [heq]
    calc
      _ ≤ ((r+1:ℕ):ℝ)*k^(r+4)*(12/L) := by
        have hp := pow_le_pow_left₀ hratnon hratio (r+4)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hfactor
          (by positivity) (by positivity)
      _ = _ := by ring
  have hbeq : x^(r+1)*b = B*(x/y)^(r+2)/x := by
    unfold b
    simp only [div_pow, pow_add, pow_one]
    field_simp [hx.ne',hy.ne'] <;> ring
  have hbBound : x^(r+1)*b ≤ (B*k^(r+2))/L := by
    rw [hbeq]
    have hp := pow_le_pow_left₀ hratnon hratio (r+2)
    have hn : 0 ≤ B := by positivity
    calc
      _ ≤ B*k^(r+2)/x := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp hn) hx.le
      _ = B*k^(r+2)*(1/x) := by ring
      _ ≤ B*k^(r+2)*(1/L) :=
        mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by ring
  have hceq : x^(r+1)*c = 1 := by
    unfold c
    have hx1 : x*(1/x)=1 := by field_simp [hx.ne']
    rw [← mul_pow, hx1, one_pow]
  have hcBound : x^(r+1)*(c*(1-d)) ≤ B*k/L := by
    rw [← mul_assoc, hceq, one_mul]
    change 1-d ≤ B*k/L
    calc
      _ ≤ B/y := hc
      _ = B*(x/y)/x := by field_simp [hx.ne',hy.ne'] <;> ring
      _ ≤ B*k/x := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio (by positivity)) hx.le
      _ = B*k*(1/x) := by ring
      _ ≤ B*k*(1/L) := mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by ring
  have hw : x^(r+1)*(e+b+c*(1-d)) ≤ C/L := by
    rw [mul_add, mul_add]
    calc
      _ ≤ (12*((r+1:ℕ):ℝ)*k^(r+4))/L +
          (B*k^(r+2))/L + B*k/L :=
        add_le_add (add_le_add heBound hbBound) hcBound
      _ = _ := by unfold C; ring
  have hCn : 0 ≤ C/L := by unfold C B; positivity
  calc
    |z*x^(r+1)-1| = x^(r+1)*|z-c| := by
      calc
        _ = |x^(r+1)*(z-c)| := by congr 1; rw [mul_sub, hceq]; ring
        _ = _ := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x^(r+1))]
    _ ≤ x^(r+1)*((e+b+c*(1-d))/d) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    _ = (x^(r+1)*(e+b+c*(1-d)))/d := by ring
    _ ≤ (C/L)/d := div_le_div_of_nonneg_right hw hd.le
    _ ≤ (C/L)/(1/2:ℝ) :=
      div_le_div_of_nonneg_left hCn (by norm_num) hdhalf
    _ = (2*C)/L := by ring
    _ ≤ η := (div_le_iff₀ hLs).2 hη

/-- Uniformly over every schedule, target word and separated tuple with
a reservoir of size at least n/K, its joint probability times n^R tends
to one. K and R are fixed independently of the schedule. -/
theorem uniform_long_scaled (K : ℕ) (hK : 0 < K) (r : ℕ)
    (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (L : Schedule n) (P : SeparatedPlan n (r+1)) (u : ℕ → Fin n),
        u 0 = L.start → n ≤ K*P.hidden.card →
        |freq (fun π : Equiv.Perm (Fin n) =>
          ∀ i ≤ r+1, stateAt L π (P.t i) = u i)*(n:ℝ)^(r+1)-1| ≤ η := by
  let B := (4*(r+1))^2
  let C : ℝ := 12*((r+1:ℕ):ℝ)*(K:ℝ)^(r+4) +
    ((4*(r+1):ℕ):ℝ)^2*(K:ℝ)^(r+2) + ((4*(r+1):ℕ):ℝ)^2*K
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨A,hA⟩ := exists_nat_gt (2*C/η+1)
  have hA1 : (1:ℝ) ≤ A := by linarith [div_nonneg (by positivity : 0≤2*C) hη.le]
  have hA1n : 1 ≤ A := by exact_mod_cast hA1
  have hAη : 2*C ≤ η*(A:ℝ) := by
    have h0 : 2*C/η ≤ A := by linarith
    simpa [mul_comm] using (div_le_iff₀ hη).1 h0
  let N := K*6 + K*(2*B) + A^2 + 1
  refine ⟨N, ?_⟩
  intro n hn L P u hu hres
  let M := P.hidden.card
  have hn6 : K*6 < n := by dsimp [N] at hn; omega
  have hnB : K*(2*B) < n := by dsimp [N] at hn; omega
  have hnA : A^2 ≤ n := by dsimp [N] at hn; omega
  have hnpos : 0 < n := by omega
  have h6 : 6 ≤ M := by
    by_contra! h
    have hk := Nat.mul_le_mul_left K (Nat.le_of_lt h)
    change n ≤ K*M at hres
    omega
  have hbig : 2*B < M := by
    by_contra! h
    have hk := Nat.mul_le_mul_left K h
    change n ≤ K*M at hres
    omega
  have hD : (4*(r+1))^2 < M := by
    change B < M
    omega
  have hd := jointHit_long L P u hu h6 hD
  dsimp only at hd
  obtain ⟨hdpos,hdl,hd1,herr⟩ := hd
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hnpos
  have hMR : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hKR : 0 < (K:ℝ) := by exact_mod_cast hK
  have hrel : (n:ℝ) ≤ (K:ℝ)*(M:ℝ) := by exact_mod_cast hres
  have hhA : (A:ℝ)^2 ≤ n := by exact_mod_cast hnA
  have hAs : (A:ℝ) ≤ Real.sqrt n := by
    have hsq := Real.sq_sqrt hnR.le
    have hnon := Real.sqrt_nonneg (n:ℝ)
    by_contra! hc
    nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < (A:ℝ)+Real.sqrt n by linarith)]
  have hAx : (A:ℝ) ≤ n := by
    nlinarith [mul_nonneg (show 0 ≤ (A:ℝ) from zero_le_one.trans hA1)
      (sub_nonneg.mpr hA1)]
  have hbigR : 2*((4*(r+1):ℕ):ℝ)^2 < (M:ℝ) := by
    exact_mod_cast hbig
  let d := freq (fun f : Fin (r+1) × Fin 4 → Fin M => Function.Injective f)
  change 0 < d at hdpos
  change 1-((4*(r+1):ℕ):ℝ)^2/M ≤ d at hdl
  have hdhalf : (1/2:ℝ) ≤ d := by
    have hrat : ((4*(r+1):ℕ):ℝ)^2/(M:ℝ) ≤ 1/2 :=
      (div_le_iff₀ hMR).2 (by linarith)
    linarith
  apply scaled_error_algebra r hnR hMR hKR hrel hdpos hdhalf hd1
    (A:ℝ) hA1 hAs hAx (by linarith [hdl]) herr
  exact hAη

#print axioms uniform_long_scaled

end FiniteGroupBirthday.Latin.LongGapAsymptotics
