module

public import OneEdge.Unused
public import OneEdge.Limits

/-!
# Counting nonlosers

Use two rectangles: X × Y is the set of pairs of nonlosers; the only
part of this rectangle needed outside the two matchings is its area
minus its overlap with their union. All calculations use finite sets.
-/

@[expose] public section
open SampledDA Finset Classical
noncomputable section

namespace OneEdge

variable {n : ℕ} {p : Profile n} {G : Graph n} {e : Pair n} {f g : Assignment n}

/-- The two outcomes come from runs, not just arbitrary stable matchings. -/
structure Repair (p : Profile n) (G : Graph n) (e : Pair n) (f g : Assignment n) : Prop where
  before : Outcome p G f
  after : Outcome p (insert e G) g
  full : Perfect f
  sole : blocking p f = {e}

theorem perfect_card (hf : Perfect f) : (matched f).card = n := by
  suffices (matched f).card = (univ : Finset (Fin n)).card by simpa using this
  apply card_bij (fun q _ => q.1)
  · exact fun _ _ => mem_univ _
  · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl rfl'
    change i = k at rfl'
    subst k
    simp only [mem_matched] at hij hkl
    exact Prod.ext rfl (Option.some.inj (hij.symm.trans hkl))
  · intro i _
    obtain ⟨j, hj⟩ := hf i
    exact ⟨(i,j), mem_matched.mpr hj, rfl⟩

theorem row_inj (f : Assignment n) : Set.InjOn (Prod.fst : Pair n → Fin n) (matched f : Set (Pair n)) := by
  rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl hik
  change i = k at hik
  subst k
  exact Prod.ext rfl (Option.some.inj ((mem_matched.mp hij).symm.trans (mem_matched.mp hkl)))

theorem col_inj (hf : StableOn p G f) : Set.InjOn (Prod.snd : Pair n → Fin n) (matched f : Set (Pair n)) := by
  rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl hjl
  change j = l at hjl
  subst l
  exact Prod.ext (hf.2.1 i k j (mem_matched.mp hij) (mem_matched.mp hkl)) rfl

theorem all_cols (hf : StableOn p G f) (hp : Perfect f) (j : Fin n) :
    ∃ i, f i = some j := by
  have he : (matched f).image Prod.snd = univ :=
    eq_univ_of_card _ (by rw [card_image_of_injOn (col_inj hf), perfect_card hp, Fintype.card_fin])
  obtain ⟨⟨i,k⟩, hik, heq⟩ := mem_image.mp (he.symm ▸ mem_univ j :
    j ∈ (matched f).image Prod.snd)
  change k = j at heq
  subst k
  exact ⟨i, mem_matched.mp hik⟩

/-- A row or column in the given set is occupied exactly once. -/
private theorem filter_card {ι : Type} {s : Graph n} {π : Pair n → ι}
    (hinj : Set.InjOn π ↑s) (a : Finset ι)
    (hs : ∀ i ∈ a, ∃ q ∈ s, π q = i) :
    (s.filter fun q => π q ∈ a).card = a.card := by
  apply card_bij (fun q _ => π q)
  · exact fun q hq => (mem_filter.mp hq).2
  · exact fun _ h _ h' => hinj (mem_filter.mp h).1 (mem_filter.mp h').1
  · intro i hi
    obtain ⟨q, hq, rfl⟩ := hs i hi
    exact ⟨q, mem_filter.mpr ⟨hq, hi⟩, rfl⟩

/-- Rows occupied by proposers who get at least as good a partner. -/
private def rows (p : Profile n) (f g : Assignment n) : Finset (Fin n) :=
  univ.filter fun i => ∃ k, g i = some k ∧
    ∀ j, f i = some j → p.mrank i k ≤ p.mrank i j

/-- Columns occupied by receivers who get at least as good a partner. -/
private def cols (p : Profile n) (f g : Assignment n) : Finset (Fin n) :=
  univ.filter fun j => ∃ k, g k = some j ∧
    ∀ i, f i = some j → p.wrank j k ≤ p.wrank j i

private theorem in_rows {i : Fin n} : i ∈ rows p f g ↔ ∃ k, g i = some k ∧
    ∀ j, f i = some j → p.mrank i k ≤ p.mrank i j := by simp [rows]

private theorem in_cols {j : Fin n} : j ∈ cols p f g ↔ ∃ k, g k = some j ∧
    ∀ i, f i = some j → p.wrank j k ≤ p.wrank j i := by simp [cols]

namespace Repair

variable (r : Repair p G e f g)
include r

theorem fresh : e ∉ G := by
  intro h
  exact r.before.stable.2.2 e h (mem_blocking.mp (r.sole.symm ▸ mem_singleton_self e))

theorem blocking_edge : Blocks p f e :=
  mem_blocking.mp (by rw [r.sole]; exact mem_singleton_self _)

theorem sub : matched f ∪ matched g ⊆ insert e G := by
  intro q h
  rcases mem_union.mp h with h|h
  · exact mem_insert_of_mem (r.before.stable.1 _ _ (mem_matched.mp h))
  · exact r.after.stable.1 _ _ (mem_matched.mp h)

private theorem common_rect :
    matched f ∩ matched g ⊆ (rows p f g ×ˢ cols p f g) := by
  rintro ⟨i,j⟩ hij
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hij
  have hi : f i = some j := mem_matched.mp h₁
  have hj : g i = some j := mem_matched.mp h₂
  refine mem_product.mpr ⟨in_rows.mpr ⟨j, hj, ?_⟩, in_cols.mpr ⟨i, hj, ?_⟩⟩
  · intro k hk
    rw [Option.some.inj (hi.symm.trans hk)]
  · intro k hk
    rw [r.before.stable.2.1 i k j hi hk]

private theorem old_covered (q : Pair n) (hq : q ∈ matched f) :
    q.1 ∈ rows p f g ∨ q.2 ∈ cols p f g := by
  have hf := mem_matched.mp hq
  have ha := r.after.stable.2.2 q (r.sub (mem_union_left _ hq))
  by_contra! h
  apply ha
  constructor
  · intro j hj
    by_contra! he
    apply h.1
    refine in_rows.mpr ⟨_, hj, fun k hk => ?_⟩
    rwa [← Option.some.inj (hf.symm.trans hk)]
  · intro i hi
    by_contra! he
    apply h.2
    refine in_cols.mpr ⟨_, hi, fun k hk => ?_⟩
    rwa [← r.before.stable.2.1 _ _ _ hf hk]

private theorem rect_safe : Disjoint (blocking p g) (rows p f g ×ˢ cols p f g) := by
  apply disjoint_left.mpr
  intro q hb hq
  obtain ⟨hr,hc⟩ := mem_product.mp hq
  obtain ⟨k,hk,hm⟩ := in_rows.mp hr
  obtain ⟨l,hl,hw⟩ := in_cols.mp hc
  have h := mem_blocking.mp hb
  have old : q ∈ blocking p f := mem_blocking.mpr ⟨
    fun j hj => lt_of_lt_of_le (h.1 k hk) (hm j hj),
    fun i hi => lt_of_lt_of_le (h.2 l hl) (hw i hi)⟩
  rw [r.sole, mem_singleton] at old
  subst q
  exact r.after.stable.2.2 _ (mem_insert_self _ _) h

private theorem new_rect :
    matched g ∩ (rows p f g ×ˢ cols p f g) ⊆ insert e (matched f ∩ matched g) := by
  intro q hq
  obtain ⟨hg, hrc⟩ := mem_inter.mp hq
  by_cases hf : q ∈ matched f
  · exact mem_insert_of_mem (mem_inter.mpr ⟨hf,hg⟩)
  obtain ⟨hr,hc⟩ := mem_product.mp hrc
  obtain ⟨k,hk,hm⟩ := in_rows.mp hr
  obtain ⟨l,hl,hw⟩ := in_cols.mp hc
  have ek := Option.some.inj (hk.symm.trans (mem_matched.mp hg))
  have el := r.after.stable.2.1 _ _ _ hl (mem_matched.mp hg)
  subst k l
  have old : q ∈ blocking p f := by
    apply mem_blocking.mpr
    constructor
    · intro j hj
      exact lt_of_le_of_ne (hm j hj) fun he =>
        hf (mem_matched.mpr (by rw [p.minj _ he]; exact hj))
    · intro i hi
      exact lt_of_le_of_ne (hw i hi) fun he =>
        hf (mem_matched.mpr (by rw [p.winj _ he]; exact hi))
  rw [r.sole, mem_singleton] at old
  exact mem_insert.mpr (.inl old)


/- Inclusion-exclusion on the two projections of a matching. -/
omit r in
private theorem split_count {u : Assignment n} (hs : StableOn p G u)
    {X Y : Finset (Fin n)} (hx : ∀ i ∈ X, ∃ j, u i = some j)
    (hy : ∀ j ∈ Y, ∃ i, u i = some j) :
    ((matched u).filter fun q => q.1 ∈ X ∨ q.2 ∈ Y).card +
    (matched u ∩ (X ×ˢ Y)).card = X.card + Y.card := by
  have hm := filter_card (row_inj u) X (by
    intro i hi
    obtain ⟨j,hj⟩ := hx i hi
    exact ⟨(i,j),mem_matched.mpr hj,rfl⟩)
  have hw := filter_card (col_inj hs) Y (by
    intro j hj
    obtain ⟨i,hi⟩ := hy j hj
    exact ⟨(i,j),mem_matched.mpr hi,rfl⟩)
  rw [← hm, ← hw]
  refine Eq.trans ?_ (card_union_add_card_inter _ _)
  congr 2
  · ext; simp; tauto
  · ext; simp; tauto

private theorem old_count :
    n + (matched f ∩ (rows p f g ×ˢ cols p f g)).card =
    (rows p f g).card + (cols p f g).card := by
  have eq := split_count r.before.stable (X := rows p f g) (Y := cols p f g)
    (fun i _ => r.full i) (fun j _ => all_cols r.before.stable r.full j)
  rwa [filter_true_of_mem r.old_covered, perfect_card r.full] at eq

private theorem new_count :
    (rows p f g).card + (cols p f g).card ≤
    (matched g).card + (matched g ∩ (rows p f g ×ˢ cols p f g)).card := by
  have eq := split_count r.after.stable (X := rows p f g) (Y := cols p f g)
    (fun i hi => by obtain ⟨k,hk,_⟩ := in_rows.mp hi; exact ⟨_,hk⟩)
    (fun j hj => by obtain ⟨k,hk,_⟩ := in_cols.mp hj; exact ⟨_,hk⟩)
  rw [← eq]
  exact Nat.add_le_add_right (card_le_card (filter_subset _ _)) _

private theorem used_in_rect (he : e ∈ matched g) :
    e ∈ rows p f g ×ˢ cols p f g :=
  mem_product.mpr ⟨in_rows.mpr ⟨_,mem_matched.mp he,
    fun _ h => (r.blocking_edge.1 _ h).le⟩, in_cols.mpr ⟨_,mem_matched.mp he,
    fun _ h => (r.blocking_edge.2 _ h).le⟩⟩

private theorem used_counts (he : e ∈ matched g) :
    (matched f ∩ matched g).card + 1 ≤ (rows p f g).card ∧
    (matched f ∩ matched g).card + 1 ≤ (cols p f g).card := by
  have hn : e ∉ matched f ∩ matched g := fun h =>
    r.fresh (r.before.stable.1 _ _ (mem_matched.mp (mem_inter.mp h).1))
  rw [← card_insert_of_notMem hn]
  have hs : insert e (matched f ∩ matched g) ⊆ matched g :=
    insert_subset he inter_subset_right
  have hr : insert e (matched f ∩ matched g) ⊆ rows p f g ×ˢ cols p f g :=
    insert_subset (r.used_in_rect he) r.common_rect
  constructor
  · rw [← card_image_of_injOn ((row_inj g).mono (show
      (↑(insert e (matched f ∩ matched g)) : Set (Pair n)) ⊆ ↑(matched g) from hs))]
    exact card_le_card (image_subset_iff.mpr fun _ h => (mem_product.mp (hr h)).1)
  · rw [← card_image_of_injOn ((col_inj r.after.stable).mono (show
      (↑(insert e (matched f ∩ matched g)) : Set (Pair n)) ⊆ ↑(matched g) from hs))]
    exact card_le_card (image_subset_iff.mpr fun _ h => (mem_product.mp (hr h)).2)

/-- Without the inserted pair, the later matching is also stable on the old graph.
Optimality of the original output rules out any strictly improving proposer. -/
private theorem unused_rows (he : e ∉ matched g) :
    (rows p f g).card ≤ (matched f ∩ matched g).card := by
  have hg : StableOn p G g := by
    refine ⟨fun i j h => ?_, r.after.stable.2.1, fun q h =>
      r.after.stable.2.2 q (mem_insert_of_mem h)⟩
    rcases mem_insert.mp (r.after.stable.1 i j h) with h' | h'
    · exact (he (h' ▸ (show (i,j) ∈ matched g from mem_matched.mpr h))).elim
    · exact h'
  have sub : rows p f g ⊆ (matched f ∩ matched g).image Prod.fst := by
    intro i hi
    obtain ⟨j,hj,hbest⟩ := in_rows.mp hi
    obtain ⟨k,hk,hopt⟩ := r.before.optimal hg hj
    have hkj := p.minj i (le_antisymm hopt (hbest k hk))
    subst k
    exact mem_image.mpr ⟨(i,j),mem_inter.mpr ⟨mem_matched.mpr hk,mem_matched.mpr hj⟩,rfl⟩
  exact (card_le_card sub).trans card_image_le

private theorem common_lt : (matched f ∩ matched g).card < n := by
  have h : matched f ∩ matched g ⊂ matched f := by
    refine ⟨inter_subset_left, fun sub => ?_⟩
    have eq : f = g := by
      funext i
      obtain ⟨j, hj⟩ := r.full i
      have hg : (i,j) ∈ matched g := (mem_inter.mp (sub (mem_matched.mpr hj))).2
      exact hj.trans (mem_matched.mp hg).symm
    exact r.after.stable.2.2 e (mem_insert_self _ _) (eq ▸ r.blocking_edge)
  simpa only [perfect_card r.full] using card_lt_card h

private theorem used_common_le (he : e ∈ matched g) :
    (matched f ∩ matched g).card + 2 ≤ n := by
  obtain ⟨j,hj⟩ := r.full e.1
  obtain ⟨i,hi⟩ := all_cols r.before.stable r.full e.2
  have h1 : j ≠ e.2 := by
    intro h
    subst j
    exact r.fresh (r.before.stable.1 _ _ hj)
  have h2 : i ≠ e.1 := by
    intro h
    subst i
    exact r.fresh (r.before.stable.1 _ _ hi)
  have ha : (e.1,j) ∉ matched f ∩ matched g := fun h =>
    h1 (Option.some.inj ((mem_matched.mp (mem_inter.mp h).2).symm.trans (mem_matched.mp he)))
  have hb : (i,e.2) ∉ insert (e.1,j) (matched f ∩ matched g) := by
    intro h
    rcases mem_insert.mp h with h|h
    · exact h2 (congrArg Prod.fst h)
    · exact h2 (r.after.stable.2.1 _ _ _ (mem_matched.mp (mem_inter.mp h).2) (mem_matched.mp he))
  have sub : insert (i,e.2) (insert (e.1,j) (matched f ∩ matched g)) ⊆ matched f :=
    insert_subset (mem_matched.mpr hi) (insert_subset (mem_matched.mpr hj) inter_subset_left)
  have h := card_le_card sub
  rwa [card_insert_of_notMem hb, card_insert_of_notMem ha, perfect_card r.full] at h

private theorem full_graph_perfect (hc : (insert e G).card = n*n) :
    (matched g).card = n := by
  have hall := eq_univ_of_card (insert e G) (by simpa [Pair] using hc)
  apply perfect_card
  intro i
  by_contra h
  have rows_lt : (matched g).card < n := by
    have hs : (matched g).image Prod.fst ⊂ univ :=
      ⟨subset_univ _, fun hs => by
        obtain ⟨q,hq,rfl⟩ := mem_image.mp (hs (mem_univ i))
        exact h ⟨q.2,mem_matched.mp hq⟩⟩
    simpa [card_image_of_injOn (row_inj g)] using card_lt_card hs
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show ((matched g).image Prod.snd).card < (univ : Finset (Fin n)).card by
      rw [card_image_of_injOn (col_inj r.after.stable)]; simpa using rows_lt)
  apply r.after.stable.2.2 (i,j) (by rw [hall]; exact mem_univ _)
  exact ⟨fun k hk => (h ⟨k,hk⟩).elim, fun k hk =>
    (hj (mem_image.mpr ⟨(k,j),mem_matched.mpr hk,rfl⟩)).elim⟩

omit r in
private theorem pair_cap (s : Graph n) : s.card ≤ n*n := by
  simpa [Pair] using card_le_univ s

theorem forbidden : Disjoint (blocking p g) (insert e G) :=
  disjoint_left.mpr fun q hb hq => r.after.stable.2.2 q hq (mem_blocking.mp hb)

private theorem forbidden_count :
    (blocking p g).card + (insert e G).card ≤ n*n := by
  rw [← card_union_of_disjoint r.forbidden]
  exact pair_cap _

private theorem exclusions :
    (blocking p g).card + n + (matched g).card +
      (rows p f g).card * (cols p f g).card ≤
    n*n + (matched f ∩ (rows p f g ×ˢ cols p f g)).card +
      (matched g ∩ (rows p f g ×ˢ cols p f g)).card := by
  let U := matched f
  let V := matched g
  let R := rows p f g ×ˢ cols p f g
  have h₁ : Disjoint (blocking p g) (U ∪ V ∪ R) :=
    disjoint_union_right.mpr ⟨r.forbidden.mono_right r.sub,r.rect_safe⟩
  have h₂ : (blocking p g).card + (U ∪ V ∪ R).card ≤ n*n := by
    rw [← card_union_of_disjoint h₁]
    exact pair_cap _
  have h₃ : U ∩ R ∩ (V ∩ R) = U ∩ V := by
    ext q
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h =>
      ⟨⟨h.1, r.common_rect (mem_inter.mpr h)⟩,⟨h.2, r.common_rect (mem_inter.mpr h)⟩⟩⟩
  have h₄ : (U ∩ R) ∪ (V ∩ R) = (U ∪ V) ∩ R := by
    ext; simp only [mem_inter, mem_union]; tauto
  have hover := card_union_add_card_inter (U ∩ R) (V ∩ R)
  rw [h₃, h₄] at hover
  have hun := card_union_add_card_inter U V
  have hall := card_union_add_card_inter (U ∪ V) R
  have hU : U.card = n := perfect_card r.full
  have hR : R.card = (rows p f g).card * (cols p f g).card := card_product _ _
  change (blocking p g).card + n + V.card + (rows p f g).card * (cols p f g).card ≤
    n*n + (U ∩ R).card + (V ∩ R).card
  omega

/-- For every qualifying insertion the parameters are feasible and the
number of full-market blockers does not exceed the claimed bound. -/
theorem upper (hn : 2 ≤ n) {L : ℕ} (hl : (matched g).card + L = n) :
    Feasible n (insert e G).card L ∧
    (blocking p g).card ≤ bound n (insert e G).card L := by
  have hU := card_union_add_card_inter (matched f) (matched g)
  rw [perfect_card r.full] at hU
  have hsub := card_le_card r.sub
  have hco : matched f ∩ matched g ⊆ matched f ∩ (rows p f g ×ˢ cols p f g) :=
    fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,r.common_rect h⟩
  refine count_bound hn hl r.forbidden_count r.full_graph_perfect
    (q := (matched f ∩ matched g).card) (by omega) r.old_count r.new_count
    (card_le_card hco) ((card_le_card r.new_rect).trans (card_insert_le _ _))
    r.exclusions ?_
  by_cases he : e ∈ matched g
  · exact .inl ⟨(r.used_counts he).1,(r.used_counts he).2,r.used_common_le he⟩
  · right
    refine ⟨r.unused_rows he, by simpa using card_le_univ (cols p f g),
      card_le_card ?_, ?_, r.common_lt, ?_⟩
    · intro q h
      rcases mem_insert.mp (r.new_rect h) with heq|h'
      · exact (he (heq ▸ (mem_inter.mp h).1)).elim
      · exact h'
    · obtain ⟨j,hj⟩ := r.full e.1
      have hkeep := unused_keeps r.before r.after r.full r.sole he
      exact card_pos.mpr ⟨(e.1,j),mem_inter.mpr ⟨mem_matched.mpr hj,
        mem_matched.mpr (hkeep.trans hj)⟩⟩
    · have hne : e ∉ matched f ∪ matched g := by
        intro h
        rcases mem_union.mp h with h|h
        · exact r.fresh (r.before.stable.1 _ _ (mem_matched.mp h))
        · exact he h
      have hstrict := card_le_card (insert_subset (mem_insert_self e G) r.sub)
      rw [card_insert_of_notMem hne] at hstrict
      omega

end Repair
end OneEdge
