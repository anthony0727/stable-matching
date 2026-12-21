module

public import OneEdge.FrontierBase

/-!
# Forcing a rotation with layers and extra blockers

The cut need not bisect the market. The two forcing orders work on any
allowed graph between the base pairs and the complement of the desired
blockers. Applying them also to that complement rules out all other
full-market blockers, including pairs omitted from the allowed graph.
-/

@[expose] public section
open Finset SampledDA Classical
noncomputable section
namespace OneEdge.Frontier
namespace Force

open Split (adv adv_cases adv_ne adv_inj rotate_adv depth score score_lt score_inj tier_le
  unique_of_forced)

variable {n a : ℕ} {D : Layers n a} {B G : Graph n} {i j : Fin n}

/-! ## Forcing orders at an arbitrary cut -/

private theorem gate_spec {ha : 0 < a} {hb : a < n} (he : (i,j) = gate ha hb) :
    adv i = j ∧ i.val < a ∧ a ≤ j.val := by
  simp only [gate, Prod.mk.injEq, Fin.ext_iff] at he
  have := adv_cases i
  omega

private theorem before_step {ha : 0 < a} {hb : a < n}
    (h : adv i = j) (he : (i,j) ≠ gate ha hb) :
    (i.val < a → depth a j < depth a i) ∧ (a ≤ j.val → depth a i < depth a j) := by
  simp only [ne_eq, gate, Prod.mk.injEq, Fin.ext_iff] at he
  have := adv_cases i
  unfold depth
  omega

-- At the wraparound the receiver at zero must be reached before the last row.
private theorem after_step (ha : 0 < a) (hab : 2*a ≤ n) (h : adv i = j) :
    (a ≤ j.val → depth (a-1) i < depth (a-1) j) ∧
    (j.val < a → depth (a-1) j < depth (a-1) i) := by
  have := adv_cases i
  unfold depth
  omega

private theorem diag_mem (hbase : basePairs n n 0 ⊆ G) (i : Fin n) : (i,i) ∈ G :=
  hbase (mem_union_left _ (mem_matched.mpr rfl))

private theorem adv_mem (hbase : basePairs n n 0 ⊆ G) (i : Fin n) : (i,adv i) ∈ G :=
  hbase (mem_union_right _ (mem_matched.mpr (rotate_adv i)))

/-! ## One family of strict profiles -/

/-- A loser puts the diagonal first. The two ends of a layer edge read
its level in opposite directions. Extra blockers come after all layers but
before the rotation, which winners prefer to the diagonal. -/
private def tier (D : Layers n a) (B : Graph n) (i j : Fin n) (win : Prop) : ℕ :=
  if (i,j) ∈ B then
    if (i,j) ∈ D.edges then (if win then D.level i j else n - D.level i j) else n + 1
  else if i = j then (if win then n + 3 else 0)
  else if adv i = j then n + 2 else n + 4

private def profile (D : Layers n a) (B : Graph n) : Profile n where
  mrank i j := score (tier D B i j (i.val < a)) j
  wrank j i := score (tier D B i j (a ≤ j.val)) i
  minj _ _ _ h := score_inj h
  winj _ _ _ h := score_inj h

private theorem same_ranks (D : Layers n a) {C : Graph n} (hc : Disjoint C G)
    (hb : Disjoint B G) : SameRanks (profile D C) (profile D B) G := by
  intro i j h
  simp only [profile, tier, ite_eq_right (disjoint_right.mp hc h),
    ite_eq_right (disjoint_right.mp hb h), and_self]

private theorem tier_layer (hd : D.edges ⊆ B) (h : (i,j) ∈ D.edges) (win : Prop) :
    tier D B i j win = if win then D.level i j else n - D.level i j := by
  rw [tier, ite_eq_left (hd h), ite_eq_left h]

private theorem tier_in (D : Layers n a) (h : (i,j) ∈ B) (win : Prop) :
    tier D B i j win < n + 2 ∧ (¬ win → 0 < tier D B i j win) := by
  rw [tier, ite_eq_left h]
  by_cases hd : (i,j) ∈ D.edges
  · have := D.small i j hd
    rw [ite_eq_left hd]
    exact ⟨by split <;> omega, fun hw => by rw [ite_eq_right hw]; omega⟩
  rw [ite_eq_right hd]
  omega

private theorem tier_diag (hb : basePairs n n 0 ⊆ Bᶜ) (i : Fin n) (win : Prop) :
    tier D B i i win = if win then n + 3 else 0 := by
  rw [tier, ite_eq_right (mem_compl.mp (diag_mem hb i)), ite_eq_left rfl]

private theorem tier_adv (hn : 2 ≤ n) (hb : basePairs n n 0 ⊆ Bᶜ) (i : Fin n) (win : Prop) :
    tier D B i (adv i) win = n + 2 := by
  rw [tier, ite_eq_right (mem_compl.mp (adv_mem hb i)), ite_eq_right (adv_ne hn i).symm,
    ite_eq_left rfl]

private theorem prefer_diag (hb : basePairs n n 0 ⊆ Bᶜ) (h : (i,j) ∈ Bᶜ) (hne : i ≠ j)
    {win : Prop} (hw : win → adv i ≠ j) (k : Fin n) :
    tier D B k k win < tier D B i j win := by
  rw [tier_diag hb, tier, ite_eq_right (mem_compl.mp h), ite_eq_right hne]
  by_cases hw' : win
  · rw [ite_eq_left hw', ite_eq_right (hw hw')]
    omega
  rw [ite_eq_right hw']
  split <;> omega

private theorem prefer_adv (h : (i,j) ∈ Bᶜ) (hne : adv i ≠ j) {win : Prop}
    (hl : ¬ win → i ≠ j) : n + 2 < tier D B i j win := by
  rw [tier, ite_eq_right (mem_compl.mp h), ite_eq_right hne]
  by_cases hw : win
  · rw [ite_eq_left hw]
    split <;> omega
  rw [ite_eq_right (hl hw)]
  omega

/-! ## Restricted stability, allowing arbitrary fillers outside the base -/

private theorem force_pair {g : Assignment n} (hg : StableOn (profile D B) G g)
    (h : (i,j) ∈ G)
    (hm : ∀ k, g i = some k → k ≠ j → tier D B i j (i.val < a) < tier D B i k (i.val < a))
    (hw : ∀ k, g k = some j → k ≠ i → tier D B i j (a ≤ j.val) < tier D B k j (a ≤ j.val)) :
    g i = some j := by
  by_contra hne
  apply hg.2.2 _ h
  exact ⟨fun k hk => score_lt (hm k hk (fun he => hne (he ▸ hk))),
    fun k hk => score_lt (hw k hk (fun he => hne (he ▸ hk)))⟩

private theorem unique_diag (ha : 0 < a) (hab : 2*a ≤ n) (D : Layers n a)
    (hbase : basePairs n n 0 ⊆ G) (hG : G ⊆ Bᶜ) :
    UniqueStable (profile D B) (G.erase (gate ha (by omega : a < n))) (diagonal n) := by
  apply unique_of_forced
  intro g hg
  funext i
  change g i = some i
  induction i using (measure (depth a)).wf.induction with
  | h i ih =>
    have he : (i,i) ≠ gate ha (by omega : a < n) :=
      fun h => adv_ne (by omega) i (gate_spec h).1
    apply force_pair hg (mem_erase.mpr ⟨he, diag_mem hbase i⟩)
    · intro k hk hki
      obtain ⟨hne, hmem⟩ := mem_erase.mp (hg.1 _ _ hk)
      apply prefer_diag (hbase.trans hG) (hG hmem) hki.symm
      intro hw hstep
      have hlt := (before_step hstep hne).1 hw
      exact hki (hg.2.1 _ _ _ (ih k hlt) hk)
    · intro k hk hki
      obtain ⟨hne, hmem⟩ := mem_erase.mp (hg.1 _ _ hk)
      apply prefer_diag (hbase.trans hG) (hG hmem) hki
      intro hw hstep
      have hlt := (before_step hstep hne).2 hw
      exact hki (Option.some.inj ((ih k hlt).symm.trans hk))

private theorem unique_rotate (ha : 0 < a) (hab : 2*a ≤ n) (D : Layers n a)
    (hbase : basePairs n n 0 ⊆ G) (hG : G ⊆ Bᶜ) :
    UniqueStable (profile D B) G (rotate n n 0) := by
  have hn : 2 ≤ n := by omega
  apply unique_of_forced
  intro g hg
  funext i
  rw [rotate_adv]
  induction i using (measure (depth (a-1))).wf.induction with
  | h i ih =>
    apply force_pair hg (adv_mem hbase i)
    · intro k hk hki
      rw [tier_adv hn (hbase.trans hG)]
      apply prefer_adv (hG (hg.1 _ _ hk)) hki.symm
      rintro hl rfl
      obtain ⟨u, hu⟩ := Finite.surjective_of_injective adv_inj i
      have hlt := (after_step ha hab hu).1 (le_of_not_gt hl)
      have hgu := ih u hlt
      rw [hu] at hgu
      exact (adv_ne hn u) (hu.trans (hg.2.1 _ _ _ hk hgu))
    · intro k hk hki
      rw [tier_adv hn (hbase.trans hG)]
      apply prefer_adv (hG (hg.1 _ _ hk)) (fun he => hki (adv_inj he))
      rintro hl rfl
      have hlt := (after_step ha hab (i := i) rfl).2 (lt_of_not_ge hl)
      exact adv_ne hn _ (Option.some.inj ((ih _ hlt).symm.trans hk))

/-! ## Full-market blockers -/

private theorem block_diag (ha : 0 < a) (hab : 2*a ≤ n) (hb : basePairs n n 0 ⊆ Bᶜ)
    (hel : B ⊆ eligible n a)
    (hs : StableOn (profile D B) (Bᶜ.erase (gate ha (by omega : a < n))) (diagonal n)) :
    blocking (profile D B) (diagonal n) = {gate ha (by omega : a < n)} := by
  have hn : 2 ≤ n := by omega
  ext ⟨i,j⟩
  rw [mem_blocking, mem_singleton]
  constructor
  · intro hblock
    by_contra he
    by_cases h : (i,j) ∈ B
    · -- Even an extra blocker has at least one loser, who puts the diagonal first.
      have hlose : a ≤ i.val ∨ j.val < a := (mem_filter.mp (hel h)).2.2
      simp only [Blocks] at hblock
      rcases hlose with hi | hj
      · apply lt_asymm (hblock.1 i rfl)
        apply score_lt
        rw [tier_diag hb, ite_eq_right (not_lt.mpr hi)]
        exact (tier_in D h _).2 (not_lt.mpr hi)
      · apply lt_asymm (hblock.2 j rfl)
        apply score_lt
        rw [tier_diag hb, ite_eq_right (not_le.mpr hj)]
        exact (tier_in D h _).2 (not_le.mpr hj)
    exact hs.2.2 _ (mem_erase.mpr ⟨he, mem_compl.mpr h⟩) hblock
  · intro he
    obtain ⟨rfl, hi, hj⟩ := gate_spec he
    simp only [Blocks, diagonal, Option.some.injEq, forall_eq, forall_eq']
    constructor
    · apply score_lt
      rw [tier_adv hn hb, tier_diag hb, ite_eq_left hi]
      omega
    · apply score_lt
      rw [tier_adv hn hb, tier_diag hb, ite_eq_left hj]
      omega

private theorem block_rotate (hn : 2 ≤ n) (hb : basePairs n n 0 ⊆ Bᶜ)
    (hs : StableOn (profile D B) Bᶜ (rotate n n 0)) :
    blocking (profile D B) (rotate n n 0) = B := by
  ext ⟨i,j⟩
  rw [mem_blocking]
  constructor
  · intro hblock
    by_contra h
    exact hs.2.2 _ (mem_compl.mpr h) hblock
  · intro h
    simp only [Blocks, rotate_adv, Option.some.injEq]
    constructor <;> rintro k rfl <;> apply score_lt <;> rw [tier_adv hn hb] <;>
      exact (tier_in D h _).1

/-! ## The extra blockers leave coherent selections stable -/

private theorem no_block (hd : D.edges ⊆ B) {s : Fin n → Fin n} (hs : Coherent D s)
    (i k : Fin n) : ¬ Blocks (profile D B) (toAssignment s) (i, s k) := by
  intro hb
  simp only [Blocks] at hb
  have hm := tier_le (hb.1 (s i) rfl)
  have hw := tier_le (hb.2 k rfl)
  have hi := hs.2.1 i
  have hk := hs.2.1 k
  have hsmall := D.small i (s i) hi
  have hsmall' := D.small k (s k) hk
  rw [tier_layer hd hi] at hm
  rw [tier_layer hd hk] at hw
  by_cases h : (i, s k) ∈ D.edges
  · obtain ⟨heq, htie⟩ := hs.2.2 i k h
    have hsame := D.same i (s k) h
    have hbound := D.small i (s k) h
    rw [tier_layer hd h] at hm hw
    have he : D.level i (s k) = D.level i (s i) := by
      split_ifs at hm hw <;> omega
    obtain rfl := htie he
    exact (lt_irrefl _) (hb.1 (s i) rfl)
  · -- Only a loser's diagonal beats a layer; its other endpoint is a winner.
    rw [tier, ite_eq_right h] at hm hw
    split_ifs at hm hw <;> omega

private theorem unanimous (hd : D.edges ⊆ B) (hb : blocking (profile D B) (rotate n n 0) = B)
    (s : Fin n → Fin n) (hs : Coherent D s) :
    Unanimous (profile D B) (rotate n n 0) (toAssignment s) := by
  refine ⟨fun i => ⟨s i, rfl⟩, ⟨fun _ _ _ => mem_univ _, ?_, ?_⟩, ?_⟩
  · intro i k j hi hk
    exact hs.1 (Option.some.inj (hi.trans hk.symm))
  · rintro ⟨i,j⟩ _
    obtain ⟨k, rfl⟩ := Finite.surjective_of_injective hs.1 j
    exact no_block hd hs i k
  · rw [hb]
    rintro ⟨i,j⟩ h
    have he : s i = j := Option.some.inj (mem_matched.mp h)
    rw [← he]
    exact hd (hs.2.1 i)

end Force

open Force in
/-- Vary all extra blockers without changing allowed ranks, the two unique
restricted outcomes, or the unanimous alternatives supplied by the layers. -/
theorem force_layers {n a : ℕ} (ha : 0 < a) (hab : 2*a ≤ n)
    (D : Layers n a) (H : Graph n) (hbase : basePairs n n 0 ⊆ H) :
    ∃ F : Graph n → Profile n, ∀ B : Graph n, D.edges ⊆ B → B ⊆ eligible n a → Disjoint B H →
      (∀ C : Graph n, Disjoint C H → SameRanks (F C) (F B) H) ∧
      UniqueStable (F B) (H.erase (gate ha (by omega : a < n))) (diagonal n) ∧
      UniqueStable (F B) H (rotate n n 0) ∧
      blocking (F B) (diagonal n) = {gate ha (by omega : a < n)} ∧
      blocking (F B) (rotate n n 0) = B ∧
      (∀ s, Coherent D s → Unanimous (F B) (rotate n n 0) (toAssignment s)) := by
  refine ⟨profile D, ?_⟩
  intro B hd hel hdis
  have hH : H ⊆ Bᶜ := fun _ h => mem_compl.mpr (disjoint_right.mp hdis h)
  have hb := hbase.trans hH
  have hdiag := unique_diag ha hab D hb (Subset.refl _)
  have hrot := unique_rotate ha hab D hb (Subset.refl _)
  have hr := block_rotate (by omega) hb hrot.1
  exact ⟨fun _ hc => same_ranks D hc hdis, unique_diag ha hab D hbase hH,
    unique_rotate ha hab D hbase hH, block_diag ha hab hb hel hdiag.1, hr, unanimous hd hr⟩

end OneEdge.Frontier
