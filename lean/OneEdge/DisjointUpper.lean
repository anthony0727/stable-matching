module

public import OneEdge.FrontierBase

/-!
# Edge-disjoint unanimous alternatives: the upper bound

The old matching puts at least one nonloser on each edge, but a unanimous
alternative puts at most one there. Equality forces the same partition for
both matchings. On each side a winner away from the inserted edge needs
one distinct losing partner per alternative, plus the old and new partners.
This gives a lower bound on the area of the winner rectangle, which
contains no later blocker and meets the two matchings only at the new edge.
-/

@[expose] public section
open SampledDA Finset Classical
noncomputable section
namespace OneEdge
namespace DisjointUpper

variable {n : ℕ} {p : Profile n} {G : Graph n} {e : Pair n}
  {f g a : Assignment n} {A : Finset (Assignment n)}

private theorem onto {π : Pair n → Fin n} (hf : Perfect f)
    (hi : Set.InjOn π ↑(matched f)) (i : Fin n) : ∃ q ∈ matched f, π q = i :=
  surjOn_of_injOn_of_card_le π (t := univ) (fun _ _ => mem_univ _) hi
    (by simp [perfect_card hf]) (mem_univ i)

private theorem partner (hf : Perfect f) (hs : StableOn p G f) (j : Fin n) :
    ∃ i, (i,j) ∈ matched f := by
  obtain ⟨⟨i,k⟩, h, hk⟩ := onto hf (col_inj hs) j
  change k = j at hk
  exact ⟨i, hk ▸ h⟩

private theorem count {π : Pair n → Fin n} (hf : Perfect f)
    (hi : Set.InjOn π ↑(matched f)) (S : Finset (Fin n)) :
    ((matched f).filter fun q => π q ∈ S).card = S.card := by
  apply card_bij (fun q _ => π q)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ h _ h' => hi (mem_filter.mp h).1 (mem_filter.mp h').1
  · intro i h
    obtain ⟨q,hq,rfl⟩ := onto hf hi i
    exact ⟨q,mem_filter.mpr ⟨hq,h⟩,rfl⟩

/-- In the old matching every losing receiver has a nonlosing proposer.
In an alternative every nonlosing proposer has a losing receiver. Since
both matchings are perfect, both implications are equivalences. -/
private theorem balance (r : Repair p G e f g) (hu : Unanimous p g a)
    (X Y : Finset (Fin n))
    (ho : ∀ q ∈ matched f, q.2 ∉ Y → q.1 ∈ X)
    (ha : ∀ q ∈ matched a, q.1 ∈ X → q.2 ∉ Y) :
    X.card = Yᶜ.card ∧ (∀ q ∈ matched f, q.1 ∈ X ↔ q.2 ∉ Y) ∧
      (∀ q ∈ matched a, q.1 ∈ X ↔ q.2 ∉ Y) := by
  let L (u : Assignment n) := (matched u).filter fun q => q.1 ∈ X
  let R (u : Assignment n) := (matched u).filter fun q => q.2 ∈ Yᶜ
  have old : R f ⊆ L f := by
    intro q h
    obtain ⟨hq,hy⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hq,ho q hq (mem_compl.mp hy)⟩
  have alt : L a ⊆ R a := by
    intro q h
    obtain ⟨hq,hx⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hq,mem_compl.mpr (ha q hq hx)⟩
  have lf : (L f).card = X.card := count r.full (row_inj f) X
  have rf : (R f).card = Yᶜ.card := count r.full (col_inj r.before.stable) _
  have la : (L a).card = X.card := count hu.1 (row_inj a) X
  have ra : (R a).card = Yᶜ.card := count hu.1 (col_inj hu.2.1) _
  have eq : X.card = Yᶜ.card := by
    have := card_le_card old
    have := card_le_card alt
    omega
  have exact_one (u : Assignment n) (h : L u = R u) (q : Pair n) (hq : q ∈ matched u) :
      q.1 ∈ X ↔ q.2 ∉ Y := by
    simpa only [L, R, mem_filter, hq, true_and, mem_compl] using
      (show q ∈ L u ↔ q ∈ R u by rw [h])
  exact ⟨eq, exact_one f (eq_of_subset_of_card_le old (by omega)).symm,
    exact_one a (eq_of_subset_of_card_le alt (by omega))⟩

/-- `X` and `Y` are the two sets of winners. In the later outcome the
inserted pair is the only edge joining two winners. -/
private structure Groups (p : Profile n) (e : Pair n) (f g : Assignment n)
    (X Y : Finset (Fin n)) : Prop where
  size : X.card + Y.card = n
  old : ∀ q ∈ matched f, q.1 ∈ X ↔ q.2 ∉ Y
  alt : ∀ a, Unanimous p g a → ∀ q ∈ matched a, q.1 ∈ X ↔ q.2 ∉ Y
  safe : Disjoint (blocking p g) (X ×ˢ Y)
  changed : Disjoint (matched f) (matched g)
  left : e.1 ∈ X
  right : e.2 ∈ Y
  cross : ∀ q ∈ matched g, q.1 ∈ X → q.2 ∈ Y → q = e

private theorem groups (r : Repair p G e f g) (hu : Unanimous p g a) :
    ∃ X Y, Groups p e f g X Y := by
  -- Start with weak improvements; the count will rule out ties.
  let X := univ.filter fun i => ∃ k, g i = some k ∧
    ∀ j, f i = some j → p.mrank i k ≤ p.mrank i j
  let Y := univ.filter fun j => ∃ k, g k = some j ∧
    ∀ i, f i = some j → p.wrank j k ≤ p.wrank j i
  have covered : ∀ q ∈ matched f, q.2 ∉ Y → q.1 ∈ X := by
    intro q hq hy
    by_contra hx
    apply r.after.stable.2.2 q (r.sub (mem_union_left _ hq))
    have hf := mem_matched.mp hq
    constructor
    · intro j hj
      by_contra! h
      refine hx (mem_filter.mpr ⟨mem_univ _,j,hj,fun k hk => ?_⟩)
      rwa [← Option.some.inj (hf.symm.trans hk)]
    · intro i hi
      by_contra! h
      refine hy (mem_filter.mpr ⟨mem_univ _,i,hi,fun k hk => ?_⟩)
      rwa [← r.before.stable.2.1 _ _ _ hf hk]
  have sole (q : Pair n) (h : Blocks p f q) : q = e :=
    mem_singleton.mp (r.sole ▸ mem_blocking.mpr h)
  have safe : Disjoint (blocking p g) (X ×ˢ Y) := by
    apply disjoint_left.mpr
    intro q hq hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨k,hk,hm⟩ := (mem_filter.mp hx).2
    obtain ⟨l,hl,hw⟩ := (mem_filter.mp hy).2
    have hb := mem_blocking.mp hq
    have he := sole q ⟨fun j hj => lt_of_lt_of_le (hb.1 k hk) (hm j hj),
      fun i hi => lt_of_lt_of_le (hb.2 l hl) (hw i hi)⟩
    exact r.after.stable.2.2 q (mem_insert.mpr (.inl he)) hb
  have split (u : Assignment n) (h : Unanimous p g u) :=
    balance r h X Y covered fun _ hq hx hy =>
      disjoint_left.mp safe (h.2.2 hq) (mem_product.mpr ⟨hx,hy⟩)
  obtain ⟨size,old,-⟩ := split a hu
  have changed : Disjoint (matched f) (matched g) := by
    apply disjoint_left.mpr
    intro q hf hg
    have h := mem_matched.mp hf
    have hx : q.1 ∈ X := mem_filter.mpr ⟨mem_univ _,_,mem_matched.mp hg,fun j hj =>
      le_of_eq (congrArg _ (Option.some.inj (h.symm.trans hj)))⟩
    exact (old q hf).mp hx (mem_filter.mpr ⟨mem_univ _,_,mem_matched.mp hg,fun i hi =>
      le_of_eq (congrArg _ (r.before.stable.2.1 _ _ _ h hi))⟩)
  have he : e ∈ matched g := by
    by_contra hn
    have keep := unused_keeps r.before r.after r.full r.sole hn
    obtain ⟨j,hj⟩ := r.full e.1
    exact disjoint_left.mp changed (show (e.1,j) ∈ matched f from mem_matched.mpr hj)
      (mem_matched.mpr (keep.trans hj))
  refine ⟨X,Y,?_,old,fun u h => (split u h).2.2,safe,changed,?_,?_,?_⟩
  · rw [size, card_compl_add_card, Fintype.card_fin]
  · exact mem_filter.mpr ⟨mem_univ _,_,mem_matched.mp he,fun _ h => (r.blocking_edge.1 _ h).le⟩
  · exact mem_filter.mpr ⟨mem_univ _,_,mem_matched.mp he,fun _ h => (r.blocking_edge.2 _ h).le⟩
  intro q hq hx hy
  obtain ⟨k,hk,hm⟩ := (mem_filter.mp hx).2
  obtain ⟨l,hl,hw⟩ := (mem_filter.mp hy).2
  have ek := Option.some.inj (hk.symm.trans (mem_matched.mp hq))
  have el := r.after.stable.2.1 _ _ _ hl (mem_matched.mp hq)
  subst k l
  apply sole
  constructor
  · intro j hj
    refine lt_of_le_of_ne (hm j hj) fun heq => disjoint_left.mp changed ?_ hq
    exact mem_matched.mpr (by rw [p.minj _ heq]; exact hj)
  · intro i hi
    refine lt_of_le_of_ne (hw i hi) fun heq => disjoint_left.mp changed ?_ hq
    exact mem_matched.mpr (by rw [p.winj _ heq]; exact hi)

private theorem avoid (r : Repair p G e f g) (hu : Unanimous p g a) {q : Pair n}
    (h : q ∈ matched a) : q ∉ matched f ∪ matched g :=
  fun h' => disjoint_left.mp r.forbidden (hu.2.2 h) (r.sub h')

/-- Fix one row or column `q`. If the old, new and alternative partners
are all outside `S`, that complement must have room for all of them. -/
private theorem room (r : Repair p G e f g) (ha : DisjointAlts p g A)
    (hd : Disjoint (matched f) (matched g)) (S : Finset (Fin n)) (q : Fin n → Pair n)
    (i j : Fin n) (hf : q i ∈ matched f) (hg : q j ∈ matched g)
    (hi : i ∉ S) (hj : j ∉ S) (h : ∀ a ∈ A, ∃ k, q k ∈ matched a ∧ k ∉ S) :
    A.card + 2 ≤ Sᶜ.card := by
  have ne : j ≠ i := fun he => disjoint_left.mp hd hf (he ▸ hg)
  let T := (Sᶜ.erase i).erase j
  have key : ∀ a : A, ∃ k : T, q k ∈ matched a := by
    intro a
    obtain ⟨k,hk,hs⟩ := h a a.property
    have hn := avoid r (ha.1 a a.property) hk
    have hki : k ≠ i := fun he => hn (mem_union_left _ (he.symm ▸ hf))
    have hkj : k ≠ j := fun he => hn (mem_union_right _ (he.symm ▸ hg))
    exact ⟨⟨k,mem_erase.mpr ⟨hkj,mem_erase.mpr ⟨hki,mem_compl.mpr hs⟩⟩⟩,hk⟩
  choose t ht using key
  have hc : A.card ≤ T.card := by
    apply card_le_card_of_injective (f := t)
    intro a b he
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (ha.2 a a.property b b.property hn) (ht a) (he.symm ▸ ht b)
  have h₁ := card_erase_add_one (mem_compl.mpr hi)
  have h₂ : T.card + 1 = (Sᶜ.erase i).card :=
    card_erase_add_one (mem_erase.mpr ⟨ne,mem_compl.mpr hj⟩)
  omega

/-- Each winning group has the size of the opposite losing group, which
must accommodate the partners of a winner away from the inserted edge. -/
private theorem groups_with_room (r : Repair p G e f g) (hg : Perfect g)
    (ha : DisjointAlts p g A) (hne : A.Nonempty) :
    ∃ X Y, Groups p e f g X Y ∧ A.card + 2 ≤ X.card ∧ A.card + 2 ≤ Y.card := by
  obtain ⟨a,ha'⟩ := hne
  have hu := ha.1 a ha'
  obtain ⟨X,Y,h⟩ := groups r hu
  -- The old partner of e.1 must get a different winning proposer in a.
  have hY : A.card + 2 ≤ Yᶜ.card := by
    obtain ⟨t,hft⟩ := r.full e.1
    have ht : t ∉ Y := (h.old (e.1,t) (mem_matched.mpr hft)).mp h.left
    obtain ⟨i,hit⟩ := partner hu.1 hu.2.1 t
    have hi : i ∈ X := (h.alt a hu _ hit).mpr ht
    have ne : i ≠ e.1 := by
      intro he
      subst i
      exact avoid r hu hit (mem_union_left _ (mem_matched.mpr hft))
    obtain ⟨j,hj⟩ := r.full i
    obtain ⟨k,hk⟩ := hg i
    refine room r ha h.changed Y (fun l => (i,l)) j k (mem_matched.mpr hj)
      (mem_matched.mpr hk) ((h.old (i,j) (mem_matched.mpr hj)).mp hi) ?_ ?_
    · exact fun hy => ne (congrArg Prod.fst (h.cross (i,k) (mem_matched.mpr hk) hi hy))
    · intro b hb
      have hu' := ha.1 b hb
      obtain ⟨l,hl⟩ := hu'.1 i
      exact ⟨l,mem_matched.mpr hl,(h.alt b hu' (i,l) (mem_matched.mpr hl)).mp hi⟩
  -- Symmetrically, the old partner of e.2 gets a different winning receiver.
  have hX : A.card + 2 ≤ Xᶜ.card := by
    obtain ⟨t,hft⟩ := partner r.full r.before.stable e.2
    have ht : t ∉ X := fun hx => (h.old _ hft).mp hx h.right
    obtain ⟨j,htj⟩ := hu.1 t
    have hj : j ∈ Y := by
      by_contra hy
      exact ht ((h.alt a hu (t,j) (mem_matched.mpr htj)).mpr hy)
    have ne : j ≠ e.2 := by
      intro he
      subst j
      exact avoid r hu (mem_matched.mpr htj) (mem_union_left _ hft)
    obtain ⟨i,hi⟩ := partner r.full r.before.stable j
    obtain ⟨k,hk⟩ := partner hg r.after.stable j
    refine room r ha h.changed X (fun l => (l,j)) i k hi hk
      (fun hx => (h.old _ hi).mp hx hj) ?_ ?_
    · exact fun hx => ne (congrArg Prod.snd (h.cross _ hk hx hj))
    · intro b hb
      have hu' := ha.1 b hb
      obtain ⟨l,hl⟩ := partner hu'.1 hu'.2.1 j
      exact ⟨l,hl,fun hx => (h.alt b hu' _ hl).mp hx hj⟩
  rw [card_compl, Fintype.card_fin] at hX hY
  have := h.size
  exact ⟨X,Y,h,by omega,by omega⟩

/-- The alternative edges count separately, even across assignments. -/
private theorem alternatives_card (ha : DisjointAlts p g A) :
    (A.biUnion matched).card = n * A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A hn ih =>
    have hu := ha.1 a (mem_insert_self _ _)
    have hA : DisjointAlts p g A :=
      ⟨fun b hb => ha.1 b (mem_insert_of_mem hb), fun b hb c hc =>
        ha.2 b (mem_insert_of_mem hb) c (mem_insert_of_mem hc)⟩
    have hd : Disjoint (matched a) (A.biUnion matched) := by
      refine (disjoint_biUnion_right _ _ _).mpr fun b hb => ?_
      exact ha.2 a (mem_insert_self _ _) b (mem_insert_of_mem hb) (fun he => hn (he ▸ hb))
    rw [biUnion_insert, card_union_of_disjoint hd, perfect_card hu.1, ih hA,
      card_insert_of_notMem hn, Nat.mul_succ, add_comm]

private theorem disjoint_total {B K : Graph n} (h : Disjoint B K) :
    B.card + K.card ≤ n*n := by
  rw [← card_union_of_disjoint h]
  simpa [Pair] using card_le_univ (B ∪ K)

/-- The matchings use `2*n` allowed pairs. The winner rectangle excludes
its whole area from the blockers, with at most one pair already counted. -/
private theorem exclusions (r : Repair p G e f g) (hg : Perfect g)
    {X Y : Finset (Fin n)} (h : Groups p e f g X Y) :
    2*n ≤ (insert e G).card ∧
    (blocking p g).card + 2*n + X.card * Y.card ≤ n*n + 1 := by
  let U := matched f ∪ matched g
  have hU : U.card = 2*n := by
    unfold U
    rw [card_union_of_disjoint h.changed, perfect_card r.full, perfect_card hg, two_mul]
  refine ⟨by rw [← hU]; exact card_le_card r.sub, ?_⟩
  have hover : U ∩ (X ×ˢ Y) ⊆ {e} := by
    intro q hq
    obtain ⟨hu,hr⟩ := mem_inter.mp hq
    obtain ⟨hx,hy⟩ := mem_product.mp hr
    rcases mem_union.mp hu with hf | hg'
    · exact ((h.old _ hf).mp hx hy).elim
    · exact mem_singleton.mpr (h.cross _ hg' hx hy)
  have hi := card_le_card hover
  rw [card_singleton] at hi
  have hall := card_union_add_card_inter U (X ×ˢ Y)
  rw [hU, card_product] at hall
  have hcap : (blocking p g).card + (U ∪ (X ×ˢ Y)).card ≤ n*n :=
    disjoint_total (disjoint_union_right.mpr ⟨r.forbidden.mono_right r.sub,h.safe⟩)
  omega

private theorem rectangle_bound {x y n d b : ℕ} (hs : x + y = n)
    (hx : d + 2 ≤ x) (hy : d + 2 ≤ y) (hb : b + 2*n + x*y ≤ n*n + 1) :
    b ≤ jointCap n d := by
  have area : (d+2)*(n-d-2) ≤ x*y := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hy
    rw [show n-d-2 = d+2+u+v by omega]
    nlinarith only [Nat.zero_le (u*v)]
  have sq : (n-1)^2 + 2*n = n*n + 1 := by
    cases n with
    | zero => omega
    | succ k => rw [Nat.succ_sub_one]; ring
  unfold jointCap
  omega

end DisjointUpper
open DisjointUpper

/-- Sharp upper bound for pairwise edge-disjoint unanimous alternatives,
with no restriction on the number of allowed pairs. -/
theorem disjoint_bound {n : ℕ} {p : Profile n} {G : Graph n} {e : Pair n}
    {f g : Assignment n} {A : Finset (Assignment n)}
    (r : Repair p G e f g) (hg : Perfect g) (ha : DisjointAlts p g A) :
    A.card ≤ n/2-2 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨X,Y,h,hx,hy⟩ := groups_with_room r hg ha hne
  have := h.size
  omega

/-- Feasibility and both blocker bounds with at least `d` edge-disjoint
unanimous alternatives. Neither restricted matching need be unique. -/
theorem joint_bound {n d : ℕ} {p : Profile n} {G : Graph n} {e : Pair n}
    {f g : Assignment n} {A : Finset (Assignment n)}
    (r : Repair p G e f g) (hg : Perfect g) (ha : DisjointAlts p g A)
    (hd : 1 ≤ d) (hle : d ≤ A.card) :
    jointFeasible n (insert e G).card d ∧ n*d ≤ (blocking p g).card ∧
    (blocking p g).card ≤ jointMax n (insert e G).card d := by
  obtain ⟨X,Y,h,hx,hy⟩ := groups_with_room r hg ha (card_pos.mp (hd.trans hle))
  obtain ⟨hbase,hcount⟩ := exclusions r hg h
  have hlo : n*d ≤ (blocking p g).card := by
    refine (Nat.mul_le_mul_left n hle).trans ?_
    rw [← alternatives_card ha]
    exact card_le_card (biUnion_subset.mpr fun a ha' => (ha.1 a ha').2.2)
  have hmiss := disjoint_total r.forbidden
  have hs := h.size
  refine ⟨⟨by omega,hbase,by omega⟩,hlo,le_min (Nat.le_sub_of_add_le hmiss) ?_⟩
  exact rectangle_bound hs (by omega) (by omega) hcount

end OneEdge
