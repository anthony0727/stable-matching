module

public import OneEdge.Cycle

/-!
# Forcing the two matchings

On allowed edges, successively remove mutual first choices. The forbidden
marked edges can be ranked above the rotation for both endpoints without
blocking the diagonal, because one endpoint is a loser.
-/

@[expose] public section

open SampledDA Finset Classical
noncomputable section
namespace OneEdge

variable {n t L : ℕ} {H : Graph n} {i j k a b : Fin n}

/-! ## Strict preferences -/

private def score (r : ℕ) (i : Fin n) : ℕ := r * n + i.val

private theorem score_lt {r s : ℕ} {i j : Fin n} (h : r < s) : score r i < score s j := by
  have hmul := Nat.mul_le_mul_right n (show r + 1 ≤ s from h)
  rw [Nat.succ_mul] at hmul
  unfold score
  omega

private theorem score_inj {r s : ℕ} (h : score r i = score s j) : i = j := by
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · exact ((score_lt hlt).ne h).elim
  · exact Fin.ext (Nat.add_left_cancel h)
  · exact ((score_lt hgt).ne h.symm).elim

/-- A loser puts the diagonal first. Everyone puts the forbidden marked pairs
above the rotation, and nonlosers put a changed rotation edge above the diagonal. -/
private def tier (t L : ℕ) (H : Graph n) (i j : Fin n) (loser : Prop) : ℕ :=
  if i = j then (if loser then 0 else 3)
  else if (i, j) ∈ marked n t L \ H then 1
  else if rotate n t L i = some j then 2 else 4

private def cycleProfile (t L : ℕ) (H : Graph n) : Profile n where
  mrank i j := score (tier t L H i j (0 < i.val ∧ i.val < t)) j
  wrank j i := score (tier t L H i j (j.val = 0)) i
  minj _ _ _ h := score_inj h
  winj _ _ _ h := score_inj h

private theorem allowed_tier (h : (i, j) ∈ H) (loser : Prop) :
    tier t L H i j loser =
      if i = j then (if loser then 0 else 3)
      else if rotate n t L i = some j then 2 else 4 := by
  simp only [tier, ite_eq_right (notMem_sdiff_of_mem_right h)]

/-! ## Facts about the rotation -/

private theorem rot_cases (h : rotate n t L i = some j) :
    (t ≤ i.val ∧ j = i) ∨ (i.val + 1 < t ∧ j.val = i.val + 1) ∨
      (i.val + 1 = t ∧ L = 0 ∧ j.val = 0) := by
  unfold rotate at h
  split_ifs at h <;> cases h <;> simp <;> omega

private theorem rot_none (htn : t ≤ n) (hl : L ≤ 1) (h : rotate n t L i = none) :
    i.val + 1 = t ∧ L = 1 := by
  unfold rotate at h
  split_ifs at h <;> cases h <;> omega

private theorem rot_inj (hi : rotate n t L i = some j) (hk : rotate n t L k = some j) :
    i = k := by
  have := rot_cases hi
  have := rot_cases hk
  omega

private theorem rot_first (ht : 2 ≤ t) (ha : a.val = 0) (hb : b.val = 1) :
    rotate n t L a = some b := by
  have ha' : a.val + 1 < n := by omega
  rw [rotate, ite_eq_left (by omega), ite_eq_left (by omega), dite_eq_left ha']
  exact congrArg some (Fin.ext (by simp [ha, hb]))

private theorem rot_prev (hj : 0 < j.val) (hjt : j.val < t) :
    ∃ k, k < j ∧ rotate n t L k = some j := by
  let k : Fin n := ⟨j.val - 1, by omega⟩
  have hk : k.val + 1 = j.val := by dsimp [k]; omega
  refine ⟨k, by omega, ?_⟩
  rw [rotate, ite_eq_left (by omega), ite_eq_left (by omega), dite_eq_left (by omega)]
  exact congrArg some (Fin.ext hk)

private theorem rot_hit (hj : 0 < j.val) : ∃ i, rotate n t L i = some j := by
  by_cases hjt : j.val < t
  · obtain ⟨i, _, hi⟩ := rot_prev (L := L) hj hjt
    exact ⟨i, hi⟩
  · exact ⟨j, by rw [rotate, ite_eq_right hjt]⟩

private theorem mem_diag (hbase : basePairs n t L ⊆ H) (i : Fin n) : (i, i) ∈ H :=
  hbase (mem_union.mpr (.inl (mem_matched.mpr rfl)))

private theorem mem_rot (hbase : basePairs n t L ⊆ H) (h : rotate n t L i = some j) :
    (i, j) ∈ H :=
  hbase (mem_union.mpr (.inr (mem_matched.mpr h)))

/-! ## Forced edges on the two allowed graphs -/

/-- If each endpoint would prefer this edge to any different current partner,
stability forces the edge, even when a current partner is absent. -/
private theorem force_pair {p : Profile n} {G : Graph n} {g : Assignment n}
    (hg : StableOn p G g) (h : (i, j) ∈ G)
    (hm : ∀ k, g i = some k → k ≠ j → p.mrank i j < p.mrank i k)
    (hw : ∀ k, g k = some j → k ≠ i → p.wrank j i < p.wrank j k) :
    g i = some j := by
  by_contra hne
  apply hg.2.2 _ h
  exact ⟨fun k hk => hm k hk (fun he => hne (he ▸ hk)),
    fun k hk => hw k hk (fun he => hne (he ▸ hk))⟩

private theorem unique_of_forced {p : Profile n} {G : Graph n} {f : Assignment n}
    (hf : ∀ g, StableOn p G g → g = f) : UniqueStable p G f := by
  obtain ⟨g, hg⟩ := outcome_exists p G
  exact ⟨hf g hg.stable ▸ hg.stable, hf⟩

private theorem unique_diag (ht : 2 ≤ t) (ha : a.val = 0) (hb : b.val = 1)
    (hbase : basePairs n t L ⊆ H) :
    UniqueStable (cycleProfile t L H) (H.erase (a, b)) (diagonal n) := by
  apply unique_of_forced
  intro g hg
  funext i
  change g i = some i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hii := mem_diag hbase i
    have he : (i, i) ≠ (a, b) := by simp only [ne_eq, Prod.mk.injEq]; omega
    apply force_pair hg (mem_erase.mpr ⟨he, hii⟩)
    · intro k hk hki
      obtain ⟨hne, hmem⟩ := mem_erase.mp (hg.1 _ _ hk)
      simp only [ne_eq, Prod.mk.injEq] at hne
      apply score_lt
      rw [allowed_tier hii, allowed_tier hmem]
      -- Only proposer zero could prefer a rotation edge, and that edge was erased.
      by_cases hr : rotate n t L i = some k
      · have := rot_cases hr
        split_ifs <;> omega
      · split_ifs <;> omega
    · intro k hk hki
      have hmem := (mem_erase.mp (hg.1 _ _ hk)).2
      have hprev : ¬ k < i := fun hlt => hki (Option.some.inj ((ih k hlt).symm.trans hk))
      apply score_lt
      rw [allowed_tier hii, allowed_tier hmem]
      -- A preferred predecessor would already have its diagonal partner.
      by_cases hr : rotate n t L k = some i
      · have := rot_cases hr
        split_ifs <;> omega
      · split_ifs <;> omega

private theorem force_rot_pairs (ht : 2 ≤ t) (htn : t ≤ n)
    (hbase : basePairs n t L ⊆ H) {g : Assignment n}
    (hg : StableOn (cycleProfile t L H) H g) (i : Fin n) :
    ∀ j, rotate n t L i = some j → g i = some j := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro j hr
    have hij := mem_rot hbase hr
    apply force_pair hg hij
    · intro k hk hkj
      have hnot : rotate n t L i ≠ some k := fun h => hkj (Option.some.inj (h.symm.trans hr))
      -- A losing proposer's diagonal receiver has been taken by the preceding row.
      have hprev : ¬ (i = k ∧ 0 < i.val ∧ i.val < t) := by
        rintro ⟨rfl, hpos, hlt⟩
        obtain ⟨u, hu, hrot⟩ := rot_prev (L := L) hpos hlt
        exact hu.ne (hg.2.1 _ _ _ (ih u hu i hrot) hk)
      apply score_lt
      rw [allowed_tier hij, allowed_tier (hg.1 _ _ hk)]
      split_ifs <;> omega
    · intro k hk hki
      have hnot : rotate n t L k ≠ some j := fun h => hki (rot_inj h hr)
      -- For the wraparound receiver, row zero has already been forced to one.
      have hfirst : ¬ (k = j ∧ j.val = 0) := by
        rintro ⟨rfl, hk0⟩
        let b : Fin n := ⟨1, by omega⟩
        have hb : b.val = 1 := rfl
        have hgb := ih k (by omega) b (rot_first ht hk0 hb)
        have := Option.some.inj (hk.symm.trans hgb)
        omega
      apply score_lt
      rw [allowed_tier hij, allowed_tier (hg.1 _ _ hk)]
      split_ifs <;> omega

private theorem unique_rot (ht : 2 ≤ t) (htn : t ≤ n) (hl : L ≤ 1)
    (hbase : basePairs n t L ⊆ H) (hgap : GapOK t L H) :
    UniqueStable (cycleProfile t L H) H (rotate n t L) := by
  apply unique_of_forced
  intro g hg
  have hforced := force_rot_pairs ht htn hbase hg
  funext i
  cases hr : rotate n t L i with
  | some j => exact hforced i j hr
  | none =>
    -- All positive receivers are taken, and the gap excludes the only remaining edge.
    obtain ⟨hi, hL⟩ := rot_none htn hl hr
    cases hgi : g i with
    | none => rfl
    | some j =>
      exfalso
      by_cases hj : j.val = 0
      · exact hgap i j hL hi hj (hg.1 _ _ hgi)
      obtain ⟨k, hk⟩ := rot_hit (t := t) (L := L) (Nat.pos_of_ne_zero hj)
      have hki := hg.2.1 _ _ _ (hforced k j hk) hgi
      subst k
      rw [hr] at hk
      contradiction

/-! ## Blocking pairs in the full product -/

private theorem forbidden_tier (hbase : basePairs n t L ⊆ H) (h : (i, j) ∉ H)
    (loser : Prop) : tier t L H i j loser =
      if (0 < i.val ∧ i.val < t) ∨ j.val = 0 then 1 else 4 := by
  have hne : i ≠ j := by rintro rfl; exact h (mem_diag hbase _)
  have hnot : rotate n t L i ≠ some j := fun hr => h (mem_rot hbase hr)
  have hnb : (i, j) ∉ basePairs n t L := fun hm => h (hbase hm)
  simp [tier, hne, hnot, marked, hnb, h]

private theorem block_diag (ht : 2 ≤ t) (ha : a.val = 0) (hb : b.val = 1)
    (hbase : basePairs n t L ⊆ H)
    (hs : StableOn (cycleProfile t L H) (H.erase (a, b)) (diagonal n)) :
    blocking (cycleProfile t L H) (diagonal n) = {(a, b)} := by
  ext ⟨i, j⟩
  rw [mem_blocking, mem_singleton]
  constructor
  · intro hblock
    by_contra hne
    by_cases hij : (i, j) ∈ H
    · exact hs.2.2 _ (mem_erase.mpr ⟨hne, hij⟩) hblock
    simp only [Blocks] at hblock
    -- Outside H a loser prefers the diagonal; if neither loses, the edge ranks last.
    by_cases hj : j.val = 0
    · apply lt_asymm (hblock.2 j rfl)
      apply score_lt
      rw [allowed_tier (mem_diag hbase j), forbidden_tier hbase hij]
      split_ifs <;> omega
    · apply lt_asymm (hblock.1 i rfl)
      apply score_lt
      rw [allowed_tier (mem_diag hbase i), forbidden_tier hbase hij]
      split_ifs <;> omega
  · intro he
    rw [he]
    have hr := rot_first (L := L) ht ha hb
    have hab := mem_rot hbase hr
    simp only [Blocks, diagonal, Option.some.injEq, forall_eq, forall_eq']
    constructor
    · apply score_lt
      rw [allowed_tier hab, allowed_tier (mem_diag hbase a)]
      split_ifs <;> omega
    · apply score_lt
      rw [allowed_tier hab, allowed_tier (mem_diag hbase b)]
      split_ifs <;> omega

private theorem block_rot (ht : 2 ≤ t) (htn : t ≤ n) (hl : L ≤ 1)
    (hbase : basePairs n t L ⊆ H)
    (hs : StableOn (cycleProfile t L H) H (rotate n t L)) :
    blocking (cycleProfile t L H) (rotate n t L) = marked n t L \ H := by
  ext ⟨i, j⟩
  rw [mem_blocking, mem_sdiff]
  constructor
  · intro hblock
    have hij : (i, j) ∉ H := fun h => hs.2.2 _ h hblock
    refine ⟨mem_filter.mpr ⟨mem_univ _, fun hm => hij (hbase hm), ?_⟩, hij⟩
    change (0 < i.val ∧ i.val < t) ∨ j.val = 0
    by_contra hne
    simp only [Blocks] at hblock
    -- An unmarked forbidden edge has a matched proposer who ranks it last.
    cases hr : rotate n t L i with
    | none => have := rot_none htn hl hr; omega
    | some k =>
      apply lt_asymm (hblock.1 k hr)
      apply score_lt
      rw [allowed_tier (mem_rot hbase hr), forbidden_tier hbase hij]
      split_ifs <;> omega
  · rintro ⟨hm, hij⟩
    have hlose : (0 < i.val ∧ i.val < t) ∨ j.val = 0 := (mem_filter.mp hm).2.2
    simp only [Blocks]
    constructor
    · intro k hr
      have := rot_cases hr
      apply score_lt
      rw [forbidden_tier hbase hij, allowed_tier (mem_rot hbase hr)]
      split_ifs <;> omega
    · intro k hr
      have := rot_cases hr
      apply score_lt
      rw [forbidden_tier hbase hij, allowed_tier (mem_rot hbase hr)]
      split_ifs <;> omega

/-- One profile forces the diagonal before insertion and the rotation afterwards,
with exactly the prescribed full-market blockers. -/
theorem force_cycle {n t L : ℕ} {H : Graph n}
    (ht : 2 ≤ t) (htn : t ≤ n) (hl : L ≤ 1)
    (hbase : basePairs n t L ⊆ H) (hgap : GapOK t L H) :
    ∃ (p : Profile n) (e : Pair n), e ∈ H ∧
      UniqueStable p (H.erase e) (diagonal n) ∧
      UniqueStable p H (rotate n t L) ∧
      blocking p (diagonal n) = {e} ∧
      blocking p (rotate n t L) = marked n t L \ H := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have ha : a.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have hd := unique_diag ht ha hb hbase
  have hr := unique_rot ht htn hl hbase hgap
  exact ⟨cycleProfile t L H, (a, b), mem_rot hbase (rot_first ht ha hb), hd, hr,
    block_diag ht ha hb hbase hd.1, block_rot ht htn hl hbase hr.1⟩

end OneEdge
