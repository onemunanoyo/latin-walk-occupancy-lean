# Audit map

Start with the full statement rather than the name of a proposition. This project samples each permutation of `Fin n` exactly once; it does not assume independent states or independent colors. The initial state is excluded; the endpoint is included.

| Mathematical step | Formal source | Check |
|---|---|---|
| Model, raw contract, finite group transport | [Statement](FiniteGroupBirthday/Latin/Statement.lean), [Contract](FiniteGroupBirthday/Latin/Contract.lean), [GroupTransport](FiniteGroupBirthday/Latin/GroupTransport.lean) | Quantifiers, probability space, positive times, maximum inside expectation, group multiplication order |
| Counting and reservoir variance | [Bridge](FiniteGroupBirthday/Latin/Bridge.lean), [BridgeVariance](FiniteGroupBirthday/Latin/BridgeVariance.lean), [BridgeError](FiniteGroupBirthday/Latin/BridgeError.lean) | Each missing color is forced by bijectivity; variance and four-slot smoothing do not assume independent endpoints |
| Exact conditioning and joint hits | [ConditionalReservoir](FiniteGroupBirthday/Latin/ConditionalReservoir.lean), [ExposureLaw](FiniteGroupBirthday/Latin/ExposureLaw.lean), [PathFactorization](FiniteGroupBirthday/Latin/PathFactorization.lean), [DuplicatePivots](FiniteGroupBirthday/Latin/DuplicatePivots.lean), [PivotPlan](FiniteGroupBirthday/Latin/PivotPlan.lean) | Completion fibers, suffix reservoir, relative rare-event duplicate correction, short gaps |
| Mixed moments and empirical law | [ActualHitBounds](FiniteGroupBirthday/Latin/ActualHitBounds.lean), [SiteLimit](FiniteGroupBirthday/Latin/SiteLimit.lean), [OccupancyReduction](FiniteGroupBirthday/Latin/OccupancyReduction.lean), [TV](FiniteGroupBirthday/Latin/TV.lean) | One-/two-site atoms, concentration, scalar TV identity and endpoint interpolation |
| Final occupancy and group corollary | [MainTheorem](FiniteGroupBirthday/Latin/MainTheorem.lean) | Four proved declarations, not merely specifications |
| Maximum load | [ExtremeLowerLimit](FiniteGroupBirthday/Latin/Stronger/ExtremeLowerLimit.lean), [ExtremeUpperLimit](FiniteGroupBirthday/Latin/Stronger/ExtremeUpperLimit.lean), [ExtremeMain](FiniteGroupBirthday/Latin/Stronger/ExtremeMain.lean) | Growing-order bound, upper-tail split, attained max over sites, both tails, normalization |
| Finite-bin product law | [FiniteBins](FiniteGroupBirthday/Latin/Stronger/FiniteBins.lean), [FiniteBinsInterior](FiniteGroupBirthday/Latin/Stronger/FiniteBinsInterior.lean), [FiniteBinsAtoms](FiniteGroupBirthday/Latin/Stronger/FiniteBinsAtoms.lean), [FiniteBinsSuffix](FiniteGroupBirthday/Latin/Stronger/FiniteBinsSuffix.lean), [FiniteBinsMain](FiniteGroupBirthday/Latin/Stronger/FiniteBinsMain.lean) | Fixed d>0, arbitrary deterministic assignments, actual bin fractions, full-time empirical sum |

## Seven declarations replayed

- `FiniteGroupBirthday.Latin.uniformOccupancy`
- `FiniteGroupBirthday.Latin.rawUniformOccupancy`
- `FiniteGroupBirthday.Latin.uniformRangeL2`
- `FiniteGroupBirthday.Latin.finiteGroupRangeL2`
- `FiniteGroupBirthday.Latin.Stronger.maximumLoad_attained`
- `FiniteGroupBirthday.Latin.Stronger.extremeClaim`
- `FiniteGroupBirthday.Latin.Stronger.FiniteBins.empirical_product_poisson`

The previous complete build at the pinned source snapshot passed, including all seven final dependency prints. A fresh run in this repository should match the contents recorded in SOURCE-BLOBS.txt and use the pinned manifest. No appeal to an external mathematical axiom is intended. Human review of the precise claims and prose arguments remains distinct from the kernel check.

## Scope exclusions

The paper's supporting arbitrary-real-density fixed-site limit is not a separately exported Lean theorem, although the checked rational-interior atom results support the principal empirical laws. The vector TV identity is an ordinary mathematical equivalence, not a separate machine-exported theorem. The maximum is an in-probability leading-scale result, not an L² or second-order result. There is no full-time prescribed-site Poisson claim (a constant abelian table has a deterministic terminal sum); no growing-bin theorem, adaptive-schedule theorem, or early birthday theorem is asserted here.
