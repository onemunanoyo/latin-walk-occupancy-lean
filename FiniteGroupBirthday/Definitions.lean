import Mathlib

namespace FiniteGroupBirthday

variable {G : Type*} [Group G] [DecidableEq G]

/-- The ordered partial product; at k = 0 this returns the identity. -/
def prefixProduct {n : ℕ} (σ : Fin n ≃ G) (k : ℕ) : G :=
  (((List.ofFn fun i : Fin n => σ i).take k).prod)

/-- Count distinct nonempty partial products. The intended range is m ≤ n. -/
def distinctCount {n : ℕ} (σ : Fin n ≃ G) (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).image (prefixProduct σ)).card

def deficit {n : ℕ} (σ : Fin n ≃ G) (m : ℕ) : ℕ :=
  m - distinctCount σ m

/-- Left and right multiplication are injective, without commutativity. -/
theorem exclusive_solution (u v x y : G)
    (hx : u * x * v = 1) (hy : u * y * v = 1) : x = y := by
  exact mul_left_cancel (mul_right_cancel (hx.trans hy.symm))

#print axioms exclusive_solution
end FiniteGroupBirthday
