module

public import OneEdge.Sharp

/-!
# One set of allowed lists, every possible score

Keep the ranks of all allowed pairs and a chosen subset of the later
blockers. Move all other options to the end of both endpoints' lists.
Even the admissible proposal steps are unchanged. Two singles, if present,
must still block. This is the only obstruction to selecting the subset.
-/

@[expose] public section

open SampledDA Finset Classical
noncomputable section
namespace OneEdge

variable {n h L : ℕ} {p p' : Profile n} {G H K : Graph n} {f : Assignment n}

/-- We preserve the actual rank numbers on the enlarged graph, not just
the relative order of the options available to each agent. -/
def SameRanks (p p' : Profile n) (H : Graph n) : Prop :=
  ∀ i j, (i,j) ∈ H →
    p'.mrank i j = p.mrank i j ∧ p'.wrank j i = p.wrank j i

/-- Matching nondeterministic proposal orders are allowed: for either graph
and any set of proposals made so far the possible next steps coincide. -/
def SameSteps (p p' : Profile n) (H : Graph n) : Prop :=
  ∀ G ⊆ H, ∀ P ⊆ G, ∀ Q, Step p G P Q ↔ Step p' G P Q

namespace SameRanks

theorem symm (hs : SameRanks p p' H) : SameRanks p' p H :=
  fun i j h => ⟨(hs i j h).1.symm,(hs i j h).2.symm⟩

private theorem holds (hs : SameRanks p p' H) {P : Graph n} (hp : P ⊆ H)
    (j i : Fin n) (hh : Holds p P j i) : Holds p' P j i := by
  refine ⟨hh.1, fun k hk => ?_⟩
  rw [(hs _ _ (hp hh.1)).2,(hs _ _ (hp hk)).2]
  exact hh.2 k hk

private theorem step (hs : SameRanks p p' H) (hg : G ⊆ H) {P Q : Graph n}
    (hp : P ⊆ G) (st : Step p G P Q) : Step p' G P Q := by
  obtain ⟨i,j,free,hgij,hpij,best,he⟩ := st
  refine ⟨i,j,fun w h => free w (hs.symm.holds (hp.trans hg) w i h),
    hgij,hpij,fun k hk hpk => ?_,he⟩
  rw [(hs _ _ (hg hgij)).1,(hs _ _ (hg hk)).1]
  exact best _ hk hpk

theorem steps (hs : SameRanks p p' H) : SameSteps p p' H :=
  fun _ hg _ hp _ => ⟨hs.step hg hp, hs.symm.step hg hp⟩

private theorem blocks (hs : SameRanks p p' H)
    (hf : ∀ i j, f i = some j → (i,j) ∈ H) {q : Pair n} (hq : q ∈ H)
    (hb : Blocks p f q) : Blocks p' f q := by
  constructor
  · intro j hj
    rw [(hs _ _ hq).1,(hs _ _ (hf _ _ hj)).1]
    exact hb.1 _ hj
  · intro i hi
    rw [(hs _ _ hq).2,(hs _ _ (hf _ _ hi)).2]
    exact hb.2 _ hi

private theorem stable (hs : SameRanks p p' H) (hg : G ⊆ H) (hf : StableOn p G f) :
    StableOn p' G f :=
  ⟨hf.1,hf.2.1,fun q hq hb => hf.2.2 q hq
    (hs.symm.blocks (fun _ _ h => hg (hf.1 _ _ h)) (hg hq) hb)⟩

theorem unique (hs : SameRanks p p' H) (hg : G ⊆ H) (hf : UniqueStable p G f) :
    UniqueStable p' G f :=
  ⟨hs.stable hg hf.1,fun g h => hf.2 g (hs.symm.stable hg h)⟩

end SameRanks

private def lowerRank (r : Fin n → ℕ) (keep : Fin n → Prop) (i : Fin n) :=
  if keep i then r i else univ.sup r + 1 + r i

private theorem lower_inj {r : Fin n → ℕ} (hr : Function.Injective r)
    (keep : Fin n → Prop) : Function.Injective (lowerRank r keep) := by
  intro i j h
  have hi : r i ≤ univ.sup r := le_sup (mem_univ _)
  have hj : r j ≤ univ.sup r := le_sup (mem_univ _)
  apply hr
  unfold lowerRank at h
  split_ifs at h <;> omega

private theorem lower_lt {r : Fin n → ℕ} {keep : Fin n → Prop} {i j : Fin n}
    (hi : keep i) (hj : ¬keep j) : lowerRank r keep i < lowerRank r keep j := by
  have : r i ≤ univ.sup r := le_sup (mem_univ _)
  simp only [lowerRank, ite_eq_left hi, ite_eq_right hj]
  omega

private def relegate (p : Profile n) (K : Graph n) : Profile n where
  mrank i := lowerRank (p.mrank i) (fun j => (i,j) ∈ K)
  wrank j := lowerRank (p.wrank j) (fun i => (i,j) ∈ K)
  minj i := lower_inj (p.minj i) _
  winj j := lower_inj (p.winj j) _

private theorem retained (p : Profile n) (K : Graph n) : SameRanks p (relegate p K) K := by
  intro i j h
  simp [relegate, lowerRank, h]

/-- Pairs in which both endpoints are unmatched. -/
def singles (f : Assignment n) : Graph n :=
  ((matched f).image Prod.fst)ᶜ ×ˢ ((matched f).image Prod.snd)ᶜ

private theorem forced (p : Profile n) (f : Assignment n) : singles f ⊆ blocking p f := by
  intro q h
  obtain ⟨hi,hj⟩ := mem_product.mp h
  exact mem_blocking.mpr ⟨fun j he => (mem_compl.mp hi
    (mem_image.mpr ⟨(q.1,j),mem_matched.mpr he,rfl⟩)).elim,
    fun i he => (mem_compl.mp hj (mem_image.mpr ⟨(i,q.2),mem_matched.mpr he,rfl⟩)).elim⟩

theorem singles_card (hs : StableOn p H f) (hl : (matched f).card + L = n)
    (hL : L ≤ 1) : (singles f).card = L := by
  rw [singles,card_product,card_compl,card_compl,Fintype.card_fin,
    card_image_of_injOn (row_inj f),card_image_of_injOn (col_inj hs)]
  rw [show n - (matched f).card = L by omega]
  rcases (show L = 0 ∨ L = 1 by omega) with rfl|rfl <;> rfl

/-- For a fixed assignment, moving all nonretained partners to the bottom
removes exactly the nonretained blockers, except pairs of singles. -/
private theorem relegate_blocks (hf : ∀ i j, f i = some j → (i,j) ∈ K)
    (p : Profile n) :
    blocking (relegate p K) f = (blocking p f ∩ K) ∪ singles f := by
  ext q
  have hs := retained p K
  constructor
  · intro hb
    by_cases hq : q ∈ K
    · exact mem_union_left _ (mem_inter.mpr
        ⟨mem_blocking.mpr (hs.symm.blocks hf hq (mem_blocking.mp hb)), hq⟩)
    have h := mem_blocking.mp hb
    apply mem_union_right
    refine mem_product.mpr ⟨mem_compl.mpr ?_,mem_compl.mpr ?_⟩
    · intro hi
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hi
      have he := mem_matched.mp hij
      exact lt_asymm (h.1 _ he)
        (lower_lt (keep := fun k => (q.1,k) ∈ K) (hf _ _ he) hq)
    · intro hj
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hj
      have he := mem_matched.mp hij
      exact lt_asymm (h.2 _ he)
        (lower_lt (keep := fun k => (k,q.2) ∈ K) (hf _ _ he) hq)
  · intro hb
    rcases mem_union.mp hb with h|h
    · exact mem_blocking.mpr (hs.blocks hf (mem_inter.mp h).2
        (mem_blocking.mp (mem_inter.mp h).1))
    · exact forced _ _ h

/-- Every subset of the later blockers that contains all pairs of singles
can be the *exact* blocker set, without changing the allowed ranks. -/
theorem select_blockers {e : Pair n} {g : Assignment n} {D : Graph n}
    (r : Repair p G e f g) (hu : UniqueStable p G f)
    (hv : UniqueStable p (insert e G) g)
    (hlo : singles g ⊆ D) (hhi : D ⊆ blocking p g) :
    ∃ p' : Profile n, SameRanks p p' (insert e G) ∧ SameSteps p p' (insert e G) ∧
      Repair p' G e f g ∧ UniqueStable p' G f ∧ UniqueStable p' (insert e G) g ∧
      blocking p' g = D := by
  let K := insert e G ∪ D
  have sub : insert e G ⊆ K := subset_union_left
  have sub' : G ⊆ insert e G := subset_insert _ _
  have hs : SameRanks p (relegate p K) (insert e G) :=
    fun i j h => retained p K i j (sub h)
  have hu' := hs.unique sub' hu
  have hv' := hs.unique (Subset.refl _) hv
  refine ⟨_,hs,hs.steps,⟨hu'.outcome,hv'.outcome,r.full,?_⟩,hu',hv',?_⟩
  · rw [relegate_blocks (fun i j h => sub (sub' (hu.1.1 i j h)))]
    have hf : blocking p f ⊆ K := by
      rw [r.sole]
      exact singleton_subset_iff.mpr (sub (mem_insert_self _ _))
    rw [inter_eq_left.mpr hf, union_eq_left.mpr (forced p f), r.sole]
  · rw [relegate_blocks (fun i j h => sub (hv.1.1 i j h))]
    have he : blocking p g ∩ K = D := by
      ext q
      constructor
      · intro h
        obtain ⟨hb,hk⟩ := mem_inter.mp h
        exact (mem_union.mp hk).resolve_left (disjoint_left.mp r.forbidden hb)
      · exact fun h => mem_inter.mpr ⟨hhi h,mem_union_right _ h⟩
    rw [he,union_eq_left.mpr hlo]

/-- A single pair of allowed lists and a single pair of assignments work
for *all* scores in the sharp interval, not just for its two endpoints. -/
theorem shared_trace (hn : 2 ≤ n) (hf : Feasible n h L) :
    ∃ (p : Profile n) (G : Graph n) (e : Pair n) (f g : Assignment n),
      (insert e G).card = h ∧ (matched g).card + L = n ∧
      Repair p G e f g ∧ UniqueStable p G f ∧ UniqueStable p (insert e G) g ∧
      (blocking p g).card = bound n h L ∧
      ∀ b, L ≤ b → b ≤ bound n h L →
        ∃ p' : Profile n, SameRanks p p' (insert e G) ∧ SameSteps p p' (insert e G) ∧
          Repair p' G e f g ∧ UniqueStable p' G f ∧ UniqueStable p' (insert e G) g ∧
          (blocking p' g).card = b := by
  obtain ⟨p,G,e,f,g,r,hsize,hl,hb,hu,hv⟩ := attain hn hf
  refine ⟨p,G,e,f,g,hsize,hl,r,hu,hv,hb,?_⟩
  intro b hlo hhi
  have hs := singles_card hv.1 hl hf.1
  obtain ⟨D,hD₁,hD₂,hd⟩ := exists_subsuperset_card_eq (forced p g)
    (hs.le.trans hlo) (hhi.trans hb.ge)
  obtain ⟨p',hr,hst,r',hu',hv',he⟩ := select_blockers r hu hv hD₁ hD₂
  exact ⟨p',hr,hst,r',hu',hv',by rw [he,hd]⟩

/-- All and only the scores in the closed interval occur. -/
theorem spectrum (hn : 2 ≤ n) (hf : Feasible n h L) :
    scores n h L = Set.Icc L (bound n h L) ∧
    uniqueScores n h L = Set.Icc L (bound n h L) := by
  have hsub : scores n h L ⊆ Set.Icc L (bound n h L) := by
    intro b hb
    refine ⟨?_,(score_le hn hb).2⟩
    obtain ⟨p,G,e,f,g,r,_,hl,rfl⟩ := hb
    exact (singles_card r.after.stable hl hf.1).ge.trans (card_le_card (forced p g))
  have hsup : Set.Icc L (bound n h L) ⊆ uniqueScores n h L := by
    obtain ⟨_,G,e,f,g,hsize,hl,_,_,_,_,all⟩ := shared_trace hn hf
    rintro b ⟨hlo,hhi⟩
    obtain ⟨p',_,_,r,hu,hv,hb⟩ := all b hlo hhi
    exact ⟨p',G,e,f,g,r,hsize,hl,hb,hu,hv⟩
  exact ⟨Set.Subset.antisymm hsub (hsup.trans unique_subset),
    Set.Subset.antisymm (unique_subset.trans hsub) hsup⟩

end OneEdge
