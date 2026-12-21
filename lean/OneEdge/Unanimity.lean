module

public import OneEdge.Degree

/-!
# What the exponential count means

For a perfect benchmark, the definition by blocking edges is equivalent
to a strict improvement for each proposer and for each receiver. We also
show that when the degree bound is attained, *every* perfect matching
of the missing graph is fully stable.
-/

@[expose] public section

open Finset SampledDA Classical
noncomputable section
namespace OneEdge

variable {n : ℕ} {p : Profile n} {G H : Graph n} {f g a : Assignment n} {e : Pair n}

/-- Compare the partners in a and g directly, for each person on both sides. -/
def EveryonePrefers (p : Profile n) (a g : Assignment n) : Prop :=
  (∀ i, ∃ j k, a i = some j ∧ g i = some k ∧ p.mrank i j < p.mrank i k) ∧
  (∀ j, ∃ i k, a i = some j ∧ g k = some j ∧ p.wrank j i < p.wrank j k)

theorem alternative_iff (hs : StableOn p H g) (hp : Perfect g) :
    a ∈ alternatives p g ↔ StableOn p univ a ∧ EveryonePrefers p a g := by
  rw [mem_alternatives]
  constructor
  · rintro ⟨hf, ha, hb⟩
    refine ⟨ha, ?_, ?_⟩
    · intro i
      obtain ⟨j,hj⟩ := hf i
      obtain ⟨k,hk⟩ := hp i
      have h : Blocks p g (i,j) := mem_blocking.mp (hb (mem_matched.mpr hj))
      exact ⟨j,k,hj,hk,h.1 k hk⟩
    · intro j
      obtain ⟨i,hi⟩ := all_cols ha hf j
      obtain ⟨k,hk⟩ := all_cols hs hp j
      have h : Blocks p g (i,j) := mem_blocking.mp (hb (mem_matched.mpr hi))
      exact ⟨i,k,hi,hk,h.2 k hk⟩
  · rintro ⟨ha,hm,hw⟩
    refine ⟨fun i => ?_,ha,?_⟩
    · obtain ⟨j,_,hj,_⟩ := hm i
      exact ⟨j,hj⟩
    rintro ⟨i,j⟩ hij
    have hij' : a i = some j := mem_matched.mp hij
    apply mem_blocking.mpr
    constructor
    · intro k hk
      obtain ⟨r,s,hr,hs',hlt⟩ := hm i
      rwa [Option.some.inj (hr.symm.trans hij'), Option.some.inj (hs'.symm.trans hk)] at hlt
    · intro k hk
      obtain ⟨r,s,hr,hs',hlt⟩ := hw j
      rwa [ha.2.1 r i j hr hij', hs.2.1 s k j hs' hk] at hlt

/-- Before admission a unanimous improvement would require n blockers, not one. -/
theorem Repair.none_before (r : Repair p G e f g) (hn : 2 ≤ n) :
    alternatives p f = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hp,_,h⟩ := mem_alternatives.mp ha
  have hc := card_le_card h
  rw [perfect_card hp, r.sole, card_singleton] at hc
  omega

/-- At equality no perfect matching of forbidden pairs can be left over. -/
theorem saturation (hs : StableOn p H g) (hd : Sparse H)
    (hc : (alternatives p g).card = 2^(n/2)) (a : Assignment n) :
    a ∈ alternatives p g ↔ Perfect a ∧ Function.Injective a ∧ Disjoint (matched a) H := by
  have incl : ∀ b ∈ alternatives p g, Perfect b ∧ Function.Injective b ∧ Disjoint (matched b) H := by
    intro b hb
    obtain ⟨hp, st, h⟩ := mem_alternatives.mp hb
    refine ⟨hp, ?_, disjoint_left.mpr (fun q hq hH => hs.2.2 q hH (mem_blocking.mp (h hq)))⟩
    intro i k he
    obtain ⟨j,hj⟩ := hp k
    exact st.2.1 i k j (he.trans hj) hj
  refine ⟨incl a, fun ha => ?_⟩
  by_contra h
  have hb := perfect_missing_bound hd (insert a (alternatives p g)) (by
    intro b h'
    rcases mem_insert.mp h' with rfl | h'
    · exact ha
    · exact incl b h')
  rw [card_insert_of_notMem h, hc] at hb
  omega

end OneEdge
