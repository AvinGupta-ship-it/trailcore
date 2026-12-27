import Lean
import Trailcore.BEleven
import Trailcore.BFiveToNine
import Trailcore.BOneToFour
import Trailcore.BTen
import Trailcore.BTwelve
import Trailcore.Blocks
import Trailcore.Broadcast
import Trailcore.Clause
import Trailcore.Closure
import Trailcore.Configurations
import Trailcore.Consecutive
import Trailcore.Core
import Trailcore.Cores
import Trailcore.CoresSix
import Trailcore.Criteria
import Trailcore.Dichotomy
import Trailcore.Edges
import Trailcore.Examples
import Trailcore.Excluded
import Trailcore.FailRules
import Trailcore.FailureOne
import Trailcore.FailureTwo
import Trailcore.Failures
import Trailcore.Gaps
import Trailcore.Hitting
import Trailcore.Hole
import Trailcore.Improve
import Trailcore.Infinite
import Trailcore.Konig
import Trailcore.Lift
import Trailcore.ListBlock
import Trailcore.Map
import Trailcore.Masks
import Trailcore.Minors
import Trailcore.Necessity
import Trailcore.NoRerouting
import Trailcore.NoReroutingB
import Trailcore.Obstruction
import Trailcore.Orderable
import Trailcore.Path
import Trailcore.Polymatroid
import Trailcore.Product
import Trailcore.Proper
import Trailcore.RankFive
import Trailcore.Realise
import Trailcore.Reductions
import Trailcore.Reroute
import Trailcore.Rerouting
import Trailcore.Rules
import Trailcore.Sat
import Trailcore.SelfDual
import Trailcore.Separated
import Trailcore.Slots
import Trailcore.SmallRank
import Trailcore.Systems
import Trailcore.Tests
import Trailcore.Transducer
import Trailcore.TwoColour
import Trailcore.TwoTypes
import Trailcore.Typed
import Trailcore.Weights
import Trailcore.XTen

/-!
# Audit of the main statements

`#audit` and `#audit_library` fail if a statement depends on an axiom other than the three standard ones; in particular they
fail if a proof is incomplete. `docs/formalisation.md` explains which statement of the text each name belongs to.
-/

open Lean Elab Command

elab "#audit " names:ident* : command => do
  for name in names do
    let constant ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
    let axioms ← collectAxioms constant
    for a in axioms do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwErrorAt name "{constant} depends on the axiom {a}"
  logInfo m!"{names.size} statements depend only on propext, Classical.choice and Quot.sound"

/-- The same test for every declaration of the library. -/
elab "#audit_library" : command => do
  let env ← getEnv
  let mut number : Nat := 0
  for (constant, _) in env.constants.map₁ do
    let some i := env.getModuleIdxFor? constant | continue
    unless env.header.moduleNames[i.toNat]!.getRoot == `Trailcore do continue
    for a in ← collectAxioms constant do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwError "{constant} depends on the axiom {a}"
    number := number + 1
  logInfo m!"{number} declarations depend only on propext, Classical.choice and Quot.sound"

#audit_library

namespace Trailcore

#audit konig_edge_colouring sbro_iff_reducible konigN_of_two exists_matroid_of_konig Reroutable.exists_system
  exists_unsolvable realise Konig.minor Konig.dual Konig.sum IsTrailCore.isRerouting gluing_colourable
  Reroutable.konig Reroutable.common_cover SBRO.common_cover isTrailCore_of_selfDual SelfDualDominated.konig
  SBRO.konig IsTrailCore.exists_matroid_of_six selfDual_classification AG_exceptional AGU_exceptional
  D168_exceptional D182_exceptional basesAG_spec basesAGU_spec basesD168_spec basesD182_spec
  AG_minor AGU_minor D168_minor D182_minor
  not_konigN_of_unseparated MK4_not_konigN MJ_not_konigN classification classification_of_exclusion
  no_minor_of_konig excludedMinor_rank_le_four MK4_excluded MJ_excluded O₁_properties O₂_properties
  X10_konig_not_sbro X10_excluded sbro_of_konig_of_card_le_nine basesX10_eq exists_excludedMinor
  IsSparsePaving.konig exists_konig_not_sbro weight_theorem isRigid_of_line step_of_end IsRigid.not_konigN
  IsRigid.sum_le no_gap step_of_edge KonigN.polymatroid exists_matroid_of_konigN linear_system box_of_konigN
  konigN_box holeSystem_not_konigN exists_lift konig_of_lift exists_broadcaster IsSplitFamily.exists_clause
  isSplitFamily_splits two_colour_dichotomy graph_reduction triple_reduction not_rigidBound weight_reduction
  F1_excluded F2_excluded F3_excluded F4_excluded B1_excluded B2_excluded B3_excluded B4_excluded B5_excluded
  B6_excluded B7_excluded B8_excluded B9_excluded B10_excluded B11_excluded B12_excluded B1_no_invalid B2_no_invalid
  B3_no_invalid B4_no_invalid B5_no_invalid B6_no_invalid B7_no_invalid B8_no_invalid B9_no_invalid B1_no_core
  B2_no_core B3_no_core B4_no_core B5_no_core B6_no_core B7_no_core B8_no_core B9_no_core B5_baseOrderable
  B6_baseOrderable B7_baseOrderable B8_baseOrderable B9_baseOrderable exists_split_transversal
  BaseOrderable.split_transversal IsRerouting.prod IsRerouting.exists_proper IsRerouting.sUnion
  exists_largest_rerouting B1_no_rerouting B2_no_rerouting B3_no_rerouting B4_no_rerouting B5_no_rerouting
  B6_no_rerouting B7_no_rerouting B8_no_rerouting B9_no_rerouting B10_properties B11_properties B12_properties
  B10_no_core B11_no_core B12_no_core basesB11_eq splitsB11_eq konig_of_criticalList exists_smaller_gluing relation_unique relationImages_spec relation_gluing

end Trailcore
