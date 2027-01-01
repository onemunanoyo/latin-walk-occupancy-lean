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
| Fixed real interior density | [RealInterior](FiniteGroupBirthday/Latin/Stronger/RealInterior.lean) | Literal raw contract, exact floor prefix, distinct prescribed sites, actual permutations, uniform joint atoms |
| Vector probability and TV | [FiniteBinsProbability](FiniteGroupBirthday/Latin/Stronger/FiniteBinsProbability.lean), [FiniteBinsTV](FiniteGroupBirthday/Latin/Stronger/FiniteBinsTV.lean) | Both laws normalized over all count vectors; event supremum attained, exact identity and uniform convergence |
| Stronger-law relabeling and group transport | [ExtremeTransport](FiniteGroupBirthday/Latin/Stronger/ExtremeTransport.lean), [FiniteBinsTransport](FiniteGroupBirthday/Latin/Stronger/FiniteBinsTransport.lean) | Actual finite state/color labels, arbitrary finite groups, exact path counts and full time ordering |

## Seventeen principal declarations replayed

- `FiniteGroupBirthday.Latin.uniformOccupancy`
- `FiniteGroupBirthday.Latin.rawUniformOccupancy`
- `FiniteGroupBirthday.Latin.uniformRangeL2`
- `FiniteGroupBirthday.Latin.finiteGroupRangeL2`
- `FiniteGroupBirthday.Latin.Stronger.maximumLoad_attained`
- `FiniteGroupBirthday.Latin.Stronger.extremeClaim`
- `FiniteGroupBirthday.Latin.Stronger.FiniteBins.empirical_product_poisson`
- `FiniteGroupBirthday.Latin.Stronger.RealInterior.fixedSiteAtom_real`
- `FiniteGroupBirthday.Latin.Stronger.ExtremeTransport.labeled_extreme`
- `FiniteGroupBirthday.Latin.Stronger.ExtremeTransport.group_extreme`
- `FiniteGroupBirthday.Latin.Stronger.FiniteBinsTransport.labeled_bins`
- `FiniteGroupBirthday.Latin.Stronger.FiniteBinsTransport.group_bins`
- `FiniteGroupBirthday.Latin.Stronger.FiniteBins.cell_hasSum`
- `FiniteGroupBirthday.Latin.Stronger.FiniteBins.productMass_hasSum`
- `FiniteGroupBirthday.Latin.Stronger.FiniteBins.binTV_greatest`
- `FiniteGroupBirthday.Latin.Stronger.FiniteBins.binTV_eq_eventSup`
- `FiniteGroupBirthday.Latin.Stronger.FiniteBins.empirical_eventSup_product_poisson`

## Seven supporting declarations replayed

- `FiniteGroupBirthday.Latin.Stronger.RealInterior.uniform_cut_moment`
- `FiniteGroupBirthday.Latin.Stronger.RealInterior.atom_on_paths`
- `FiniteGroupBirthday.Latin.Stronger.ExtremeTransport.maximum_encode`
- `FiniteGroupBirthday.Latin.Stronger.ExtremeTransport.maximum_group`
- `FiniteGroupBirthday.Latin.Stronger.FiniteBinsTransport.visits_path_eq`
- `FiniteGroupBirthday.Latin.Stronger.FiniteBinsTransport.labeled_error_encode`
- `FiniteGroupBirthday.Latin.Stronger.FiniteBinsTransport.group_error_encode`

The extended pinned source snapshot passed 8094 build jobs and all 24 dependency prints. Only `Classical.choice`, `propext`, and `Quot.sound` were reported. A fresh run in this repository checks SOURCE-BLOBS.txt, the pinned manifest, and the exact set of fully qualified names. Human review of the precise claims and prose arguments remains distinct from the kernel check.

## Scope exclusions

The arbitrary-real-density fixed-site joint atom contract, vector TV event-supremum identity, and separately named finite-label and finite-group transports are now exported and checked. The maximum is an in-probability leading-scale result, not an L² or second-order result. There is no full-time prescribed-site Poisson claim (a constant abelian table has a deterministic terminal sum); no growing-bin theorem, adaptive-schedule theorem, or early birthday theorem is asserted here.
