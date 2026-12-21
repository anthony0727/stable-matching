module

public import OneEdge.Unanimity
public import OneEdge.Split
public import OneEdge.Squares
public import OneEdge.DisjointUpper
public import OneEdge.Shifts

/-!
# Unanimous improvements after one edge insertion

Theorem 1: see `degree_bound` for the upper bound and `degree_sharp`
for attainment with unique restricted outcomes. Theorem 2:
`disjoint_sharp` includes both directions, for every n ≥ 2.
-/

@[expose] public section

open Finset SampledDA Classical
noncomputable section
namespace OneEdge

variable {n : ℕ}

/-- Turn the two uniqueness proofs into actual runs on graphs differing
by one edge. All compatible alternatives use this very same profile. -/
theorem hidden_repair (hn : 2 ≤ n) (D : Hidden n) :
    ∃ (p : Profile n) (G : Graph n) (e : Pair n) (f g : Assignment n),
      Repair p G e f g ∧ Perfect g ∧ UniqueStable p G f ∧ UniqueStable p (insert e G) g ∧
      e ∉ G ∧ e ∈ matched g ∧ insert e G = D.edgesᶜ ∧ blocking p g = D.edges ∧
      (∀ s, Compatible D s → Unanimous p g (toAssignment s)) := by
  obtain ⟨p, he, hd, hr, hb, hc, ha⟩ := force_hidden hn D
  let e := pivot hn
  let H := D.edgesᶜ
  have eq : insert e (H.erase e) = H := insert_erase he
  have hu : UniqueStable p (insert e (H.erase e)) (rotate n n 0) := eq.symm ▸ hr
  have hm : e ∈ matched (rotate n n 0) := by
    have hp : (e.1,e.2) = pivot hn := rfl
    exact mem_matched.mpr ((Split.rotate_adv e.1).trans (congrArg some (Split.pivot_spec hn hp).1))
  exact ⟨p,H.erase e,e,diagonal n,rotate n n 0,
    ⟨hd.outcome, hu.outcome, fun i => ⟨i,rfl⟩, hb⟩, fun i => ⟨_,Split.rotate_adv i⟩,
    hd,hu,notMem_erase _ _,hm,eq,hc,ha⟩

/-- Theorem 1, attainment. For the upper bound, `degree_bound` needs only
stability on the enlarged graph and at most two missing partners per person. -/
theorem degree_sharp (hn : 12 ≤ n) (hd : 4 ∣ n) :
    ∃ (p : Profile n) (G : Graph n) (e : Pair n) (f g : Assignment n),
      Repair p G e f g ∧ Perfect g ∧ UniqueStable p G f ∧ UniqueStable p (insert e G) g ∧
      e ∉ G ∧ e ∈ matched g ∧ G.card = n*n-2*n-1 ∧ (insert e G).card = n*n-2*n ∧
      TwoMissing (insert e G) ∧ blocking p g = (insert e G)ᶜ ∧ (blocking p g).card = 2*n ∧
      alternatives p f = ∅ ∧ (alternatives p g).card = 2^(n/2) := by
  have hn' : 2 ≤ n := by omega
  obtain ⟨p,G,e,f,g,r,hg,hu,hv,he,hm,hH,hb,ha⟩ :=
    hidden_repair hn' (Squares.squares hn hd)
  have ht : TwoMissing (insert e G) := hH.symm ▸ Squares.two_missing hn hd
  have size : (insert e G).card = n*n-2*n := by
    rw [hH, card_compl, Squares.size, Fintype.card_prod, Fintype.card_fin]
  refine ⟨p,G,e,f,g,r,hg,hu,hv,he,hm,?_,size,ht,?_,?_,r.none_before hn',?_⟩
  · rw [card_insert_of_notMem he] at size
    omega
  · rw [hH,compl_compl,hb]
  · rw [hb, Squares.size]
  · exact Nat.le_antisymm (degree_bound hv.1 ht.sparse) (Squares.many hn hd ha)

/-- Family sizes when no pair may occur in two alternatives. There is
no degree restriction here, nor any uniqueness assumption in the bound. -/
def disjointSizes (n : ℕ) : Set ℕ :=
  {d | ∃ (p : Profile n) (G : Graph n) (e : Pair n) (f g : Assignment n)
      (A : Finset (Assignment n)),
    Repair p G e f g ∧ Perfect g ∧ DisjointAlts p g A ∧ A.card = d}

/-- Theorem 2. Natural subtraction gives zero for n = 2, 3, 4, 5.
In those cases the family of backward shifts is empty. -/
theorem disjoint_sharp (hn : 2 ≤ n) : IsGreatest (disjointSizes n) (n/2-2) := by
  constructor
  · obtain ⟨p,G,e,f,g,r,hg,_,_,_,_,_,_,ha⟩ := hidden_repair hn (Shifts.shifts n)
    exact ⟨p,G,e,f,g,Shifts.family n,r,hg,Shifts.disjoint ha,Shifts.size⟩
  · rintro _ ⟨_,_,_,_,_,_,r,hg,ha,rfl⟩
    exact disjoint_bound r hg ha

end OneEdge
