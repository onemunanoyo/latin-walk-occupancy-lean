import FiniteGroupBirthday.Latin.ActualHitBounds
import FiniteGroupBirthday.Latin.SiteLimit
import FiniteGroupBirthday.Latin.GroupTransport

/-! # Main occupancy and range theorems

The actual walk, not an assumed independent occupancy experiment, is connected
through the finite-exposure hit estimates to mixed moments and the empirical
occupancy law. The last two corollaries expose the raw Latin schedule contract
and the range estimate for arbitrary finite groups. -/

namespace FiniteGroupBirthday.Latin

/-- Uniform convergence of the whole occupancy histogram, including the terminal time. -/
theorem uniformOccupancy : UniformOccupancyClaim :=
  SiteLimit.uniformOccupancy_of_mixed ActualHitBounds.uniformMixedMoments

/-- Equivalent formulation directly on finite Latin transition tables. -/
theorem rawUniformOccupancy : Contract.RawUniformClaim :=
  Contract.rawUniform_iff.mpr uniformOccupancy

/-- Uniform mean-square convergence of the normalized range path. -/
theorem uniformRangeL2 : Contract.UniformRangeL2Claim :=
  Contract.rangeL2_of_occupancy uniformOccupancy

/-- In particular, the full positive-prefix range in every finite group
converges in mean square to the fraction one minus exp(-1).
No commutativity assumption is needed. -/
theorem finiteGroupRangeL2 (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
      N ≤ Fintype.card G → Transport.groupMeanRangeSquare G ≤ ε :=
  Transport.groupRangeL2_of_uniform uniformOccupancy ε hε

#print axioms uniformOccupancy
#print axioms rawUniformOccupancy
#print axioms uniformRangeL2
#print axioms finiteGroupRangeL2

end FiniteGroupBirthday.Latin
