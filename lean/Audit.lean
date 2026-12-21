import OneEdge
import Lean.Util.CollectAxioms

/-!
Audit entry points from the compiled library. The result includes both
directions of sharpness, not just the inequality for a certificate.
-/
open Lean

#check OneEdge.Repair.measured
#check OneEdge.feasible_iff
#check OneEdge.sharp
#check OneEdge.sharp_overall
#check OneEdge.shared_trace
#check OneEdge.spectrum
#check OneEdge.hundred
#check OneEdge.hundred_scores

#check OneEdge.alternative_iff
#check OneEdge.Repair.none_before
#check OneEdge.perfect_missing_bound
#check OneEdge.degree_bound
#check OneEdge.degree_sharp
#check OneEdge.saturation
#check OneEdge.disjoint_bound
#check OneEdge.disjoint_sharp
#check OneEdge.hundred_unanimous
#check OneEdge.hundred_disjoint

#check OneEdge.joint_bound
#check OneEdge.joint_shared
#check OneEdge.joint_iff
#check OneEdge.joint_spectrum
#check OneEdge.joint_sharp
#check OneEdge.joint_peak
#check OneEdge.no_alternative_above
#check OneEdge.hundred_frontier
#check OneEdge.hundred_incompatible

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [
    ``SampledDA.S03_proof, ``OneEdge.unused_keeps, ``OneEdge.Repair.measured,
    ``OneEdge.Repair.upper, ``OneEdge.choose_budget, ``OneEdge.force_cycle,
    ``OneEdge.attain, ``OneEdge.feasible_iff, ``OneEdge.sharp, ``OneEdge.sharp_overall,
    ``OneEdge.select_blockers, ``OneEdge.shared_trace, ``OneEdge.spectrum,
    ``OneEdge.hundred, ``OneEdge.hundred_scores,
    ``OneEdge.alternative_iff, ``OneEdge.Repair.none_before, ``OneEdge.perfect_missing_bound,
    ``OneEdge.degree_bound, ``OneEdge.saturation, ``OneEdge.force_hidden, ``OneEdge.hidden_repair,
    ``OneEdge.Squares.distinct, ``OneEdge.Squares.many, ``OneEdge.degree_sharp,
    ``OneEdge.disjoint_bound, ``OneEdge.Shifts.disjoint, ``OneEdge.disjoint_sharp,
    ``OneEdge.hundred_unanimous, ``OneEdge.hundred_disjoint,
    ``OneEdge.Frontier.layers_exist,
    ``OneEdge.Frontier.eligible_card,
    ``OneEdge.Frontier.choose_graph,
    ``OneEdge.Frontier.force_layers,
    ``OneEdge.joint_bound,
    ``OneEdge.joint_shared,
    ``OneEdge.joint_iff,
    ``OneEdge.joint_spectrum,
    ``OneEdge.joint_sharp,
    ``OneEdge.joint_peak,
    ``OneEdge.no_alternative_above,
    ``OneEdge.hundred_frontier,
    ``OneEdge.hundred_incompatible]
  for name in targets do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    logInfo m!"{name}: {axioms}"
