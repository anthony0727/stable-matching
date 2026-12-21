module

public import OneEdge.DisjointUpper
public import OneEdge.FrontierBudget
public import OneEdge.FrontierForce
public import OneEdge.FrontierShifts

/-!
# Blocking pairs versus unanimous alternatives

Require at least d ≥ 1 pairwise edge-disjoint unanimous alternatives.
The attainable blocker counts form an exact interval. One allowed graph,
one set of allowed ranks and one family of d alternatives work throughout.
-/

@[expose] public section

open SampledDA Finset Classical
noncomputable section
namespace OneEdge

variable {n d h b : ℕ}

/-- Scores under the extra requirement. We do not assume that the new
edge is used, that either outcome is unique, or any bound on degrees. -/
def jointScores (n h d : ℕ) : Set ℕ :=
  {b | ∃ (p : Profile n) (G : Graph n) (e : Pair n) (f g : Assignment n)
      (A : Finset (Assignment n)),
    Repair p G e f g ∧ Perfect g ∧ DisjointAlts p g A ∧ d ≤ A.card ∧
      (insert e G).card = h ∧ (blocking p g).card = b}

open Frontier in
/-- Choose the graphs, both outcomes, the allowed ranks and d specific
alternatives BEFORE choosing b. Only forbidden options may move. -/
theorem joint_shared (hd : 1 ≤ d) (hf : jointFeasible n h d) :
    ∃ (p : Profile n) (G : Graph n) (e : Pair n) (f g : Assignment n)
        (A : Finset (Assignment n)),
      (insert e G).card = h ∧ A.card = d ∧ e ∈ matched g ∧ Perfect g ∧
      Repair p G e f g ∧ UniqueStable p G f ∧ UniqueStable p (insert e G) g ∧
      DisjointAlts p g A ∧ (blocking p g).card = jointMax n h d ∧
      ∀ b, n*d ≤ b → b ≤ jointMax n h d →
        ∃ p' : Profile n, SameRanks p p' (insert e G) ∧ SameSteps p p' (insert e G) ∧
          Repair p' G e f g ∧ UniqueStable p' G f ∧ UniqueStable p' (insert e G) g ∧
          DisjointAlts p' g A ∧ (blocking p' g).card = b := by
  have hn := hf.1
  obtain ⟨D,A,hD,hA,hAlt⟩ := layers_exist hd hn
  obtain ⟨W,H,hw,hw',hsize,hbase,hH,hdis⟩ := choose_graph hf D hD
  have ha : 0 < d+2 := by omega
  have hb : d+2 < n := by omega
  let e := gate ha hb
  have he : e ∈ matched (rotate n n 0) := gate_used ha hb
  have heH : e ∈ H := hbase (mem_union_right _ he)
  obtain ⟨F,hF⟩ := force_layers ha (by omega) D H hbase
  have realize (B : Graph n) (h₁ : D.edges ⊆ B) (h₂ : B ⊆ W) :
      SameRanks (F W) (F B) H ∧
      Repair (F B) (H.erase e) e (diagonal n) (rotate n n 0) ∧
      UniqueStable (F B) (H.erase e) (diagonal n) ∧
      UniqueStable (F B) H (rotate n n 0) ∧
      DisjointAlts (F B) (rotate n n 0) A ∧
      blocking (F B) (rotate n n 0) = B := by
    obtain ⟨hs,hu,hv,hb₀,hb₁,hall⟩ :=
      hF B h₁ (h₂.trans hw') (Disjoint.mono_left h₂ hdis)
    have hv' : UniqueStable (F B) (insert e (H.erase e)) (rotate n n 0) := by
      rwa [insert_erase heH]
    exact ⟨hs W hdis,⟨hu.outcome,hv'.outcome,fun i => ⟨i,rfl⟩,hb₀⟩,
      hu,hv,hAlt _ _ hall,hb₁⟩
  obtain ⟨_,r,hu,hv,ha₀,hb₀⟩ := realize W hw (Subset.refl _)
  refine ⟨F W,H.erase e,e,diagonal n,rotate n n 0,A,?_⟩
  rw [insert_erase heH]
  refine ⟨hH,hA,he,fun i => ⟨_,Split.rotate_adv i⟩,r,hu,hv,ha₀,by rw [hb₀,hsize],?_⟩
  intro b hlo hhi
  obtain ⟨B,h₁,h₂,hc⟩ := exists_subsuperset_card_eq hw (hD.le.trans hlo) (hhi.trans hsize.ge)
  obtain ⟨hs,r',hu',hv',ha',hb'⟩ := realize B h₁ h₂
  exact ⟨F B,hs,hs.steps,r',hu',hv',ha',by rw [hb',hc]⟩

/-- Complete characterization, including infeasible triples. -/
theorem joint_iff (hd : 1 ≤ d) :
    b ∈ jointScores n h d ↔
      jointFeasible n h d ∧ n*d ≤ b ∧ b ≤ jointMax n h d := by
  constructor
  · rintro ⟨_,_,_,_,_,_,r,hg,ha,hle,rfl,rfl⟩
    exact joint_bound r hg ha hd hle
  · rintro ⟨hf,hlo,hhi⟩
    obtain ⟨_,G,e,f,g,A,hh,hA,_,hg,_,_,_,_,_,hobs⟩ := joint_shared hd hf
    obtain ⟨p,_,_,r,_,_,ha,hb⟩ := hobs b hlo hhi
    exact ⟨p,G,e,f,g,A,r,hg,ha,hA.ge,hh,hb⟩

theorem joint_spectrum (hd : 1 ≤ d) (hf : jointFeasible n h d) :
    jointScores n h d = Set.Icc (n*d) (jointMax n h d) := by
  ext b
  rw [joint_iff hd, and_iff_right hf, Set.mem_Icc]

theorem joint_sharp (hd : 1 ≤ d) (hf : jointFeasible n h d) :
    IsGreatest (jointScores n h d) (jointMax n h d) := by
  obtain ⟨p,G,e,f,g,A,hh,hA,_,hg,r,_,_,ha,hb,_⟩ := joint_shared hd hf
  exact ⟨⟨p,G,e,f,g,A,r,hg,ha,hA.ge,hh,hb⟩, fun _ h' => ((joint_iff hd).mp h').2.2⟩

theorem joint_peak (hd : 1 ≤ d) (hn : 2*d+4 ≤ n) :
    IsGreatest {b | ∃ h, b ∈ jointScores n h d} (jointCap n d) ∧
    jointCap n d ∈ jointScores n (2*n) d := by
  have hf : jointFeasible n (2*n) d := by
    have ht := Nat.mul_le_mul_left n (show d+2 ≤ n by omega)
    rw [Nat.mul_add] at ht
    exact ⟨hn,le_rfl,by omega⟩
  have hcap : jointMax n (2*n) d = jointCap n d := by
    have hh : (n-1)^2 + 2*n = n*n+1 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
      rw [hk, show 1+k-1 = k by omega]; ring
    have hprod := Nat.mul_le_mul (by omega : 1 ≤ d+2) (by omega : 1 ≤ n-d-2)
    unfold jointMax jointCap
    omega
  have hmax := (joint_sharp hd hf).1
  rw [hcap] at hmax
  refine ⟨⟨⟨_,hmax⟩,?_⟩,hmax⟩
  rintro _ ⟨_,hb⟩
  exact (((joint_iff hd).mp hb).2.2).trans (min_le_right _ _)

/-- Above the first threshold there cannot even be a single unanimous
alternative. This is about joint feasibility in the very same market. -/
theorem no_alternative_above {p : Profile n} {G : Graph n} {e : Pair n}
    {f g : Assignment n} (r : Repair p G e f g) (hg : Perfect g)
    (h : jointCap n 1 < (blocking p g).card) : alternatives p g = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hs : DisjointAlts p g {a} := by
    simp [DisjointAlts, mem_alternatives.mp ha]
  have hb := joint_bound r hg hs (le_refl 1) (by simp)
  exact h.not_ge (hb.2.2.trans (min_le_right _ _))

end OneEdge
