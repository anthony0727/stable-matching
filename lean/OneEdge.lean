module

public import OneEdge.Comparison
public import OneEdge.Companion
public import OneEdge.Frontier

/-!
# One blocking pair, one extra edge

See OneEdge/Sharp.lean for the parameter range and the fixed-budget
and overall maxima. OneEdge/Comparison.lean proves that a single set
of allowed ranks can realize the entire interval of scores. For the second
paper, see OneEdge/Companion.lean. OneEdge/Frontier.lean gives the
joint trade-off and realizes the entire interval for each budget.
-/

@[expose] public section
namespace OneEdge

/-- At 100 per side the perfect-case maximum is 9,702. With one lost
match the maximum is 9,703. Both are attained with unique stable outcomes. -/
theorem hundred :
    IsGreatest {b | ∃ h, b ∈ scores 100 h 0} 9702 ∧
    9702 ∈ uniqueScores 100 200 0 ∧
    IsGreatest {b | ∃ h, b ∈ scores 100 h 1} 9703 ∧
    9703 ∈ uniqueScores 100 199 1 := by
  have hp := sharp_overall (n := 100) (L := 0) (by decide) (by decide)
  have hl := sharp_overall (n := 100) (L := 1) (by decide) (by decide)
  exact ⟨hp.1,hp.2,hl⟩

theorem hundred_scores :
    scores 100 200 0 = Set.Icc 0 9702 ∧ uniqueScores 100 200 0 = Set.Icc 0 9702 :=
  spectrum (by decide) (by unfold Feasible; decide)

open SampledDA Finset

set_option maxRecDepth 4096 in
/-- One fixed 100 × 100 market. Before: no unanimous alternative. After:
exactly 2^50, and even the two people who just got each other prefer
each one. These are exactly the perfect matchings of the missing graph. -/
theorem hundred_unanimous :
    ∃ (p : Profile 100) (G : Graph 100) (e : Pair 100) (f g : Assignment 100),
      Repair p G e f g ∧ Perfect g ∧ UniqueStable p G f ∧ UniqueStable p (insert e G) g ∧
      e ∉ G ∧ e ∈ matched g ∧ G.card = 9799 ∧ (insert e G).card = 9800 ∧
      TwoMissing (insert e G) ∧ blocking p g = (insert e G)ᶜ ∧ (blocking p g).card = 200 ∧
      alternatives p f = ∅ ∧ (alternatives p g).card = 2^50 ∧
      (alternatives p g).card = 1125899906842624 ∧
      (∀ a, a ∈ alternatives p g ↔ StableOn p univ a ∧ EveryonePrefers p a g) ∧
      (∀ a, a ∈ alternatives p g ↔
        Perfect a ∧ Function.Injective a ∧ Disjoint (matched a) (insert e G)) := by
  obtain ⟨p,G,e,f,g,r,hg,hu,hv,he,hm,cG,cH,ht,hb,cb,ha,ca⟩ :=
    degree_sharp (n := 100) (by decide) (by decide)
  exact ⟨p,G,e,f,g,r,hg,hu,hv,he,hm,cG,cH,ht,hb,cb,ha,ca,
    ca.trans (by decide), fun _ => alternative_iff hv.1 hg, saturation hv.1 ht.sparse ca⟩

/-- A different optimization: no couple may be shared, with no degree limit. -/
theorem hundred_disjoint : IsGreatest (disjointSizes 100) 48 :=
  disjoint_sharp (by decide)

/-- Same question, now with at least d disjoint unanimous alternatives.
The budget can vary. The maximum for d = 1 is already attained at h = 200. -/
theorem hundred_frontier :
    IsGreatest {b | ∃ h, b ∈ jointScores 100 h 1} 9510 ∧
    IsGreatest {b | ∃ h, b ∈ jointScores 100 h 2} 9417 ∧
    IsGreatest {b | ∃ h, b ∈ jointScores 100 h 48} 7301 ∧
    jointScores 100 200 1 = Set.Icc 100 9510 := by
  exact ⟨(joint_peak (n := 100) (d := 1) (by decide) (by decide)).1,
    (joint_peak (n := 100) (d := 2) (by decide) (by decide)).1,
    (joint_peak (n := 100) (d := 48) (by decide) (by decide)).1,
    joint_spectrum (by decide) (by unfold jointFeasible; decide)⟩

/-- The unconstrained peak of 9,702 is incompatible with even one
unanimous alternative. The exclusion begins at 9,511. -/
theorem hundred_incompatible {p : Profile 100} {G : Graph 100} {e : Pair 100}
    {f g : Assignment 100} (r : Repair p G e f g) (hg : Perfect g)
    (h : 9510 < (blocking p g).card) : alternatives p g = ∅ :=
  no_alternative_above r hg h

end OneEdge
