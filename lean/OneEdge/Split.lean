module

public import OneEdge.Alts

/-!
# Forcing a split rotation with hidden alternatives

On the two halves, opposite sides win from the rotation. For both restricted
markets the mutual first choices spread outwards from the cut. On the full
market the two endpoints of a hidden edge read its level in opposite orders.
-/

@[expose] public section
open Finset SampledDA Classical
noncomputable section
namespace OneEdge
namespace Split

variable {n : ℕ} {D : Hidden n} {i j k : Fin n}

/-! ## The cyclic successor and the two forcing orders -/

def adv (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

theorem rotate_adv (i : Fin n) : rotate n n 0 i = some (adv i) := by
  unfold rotate adv
  rw [ite_eq_left i.isLt, ite_eq_left (rfl : 0 = 0)]
  split_ifs <;> rfl

theorem adv_cases (i : Fin n) :
    (adv i).val = i.val + 1 ∨ (i.val + 1 = n ∧ (adv i).val = 0) := by
  unfold adv
  split <;> simp
  omega

theorem adv_ne (hn : 2 ≤ n) (i : Fin n) : adv i ≠ i := by
  have := adv_cases i
  omega

theorem adv_inj : Function.Injective (adv (n := n)) := by
  intro i j h
  have := adv_cases i
  have := adv_cases j
  omega

theorem pivot_spec (hn : 2 ≤ n) (he : (i, j) = pivot hn) :
    adv i = j ∧ i.val < n / 2 ∧ n / 2 ≤ j.val := by
  simp only [pivot, Prod.mk.injEq, Fin.ext_iff] at he
  have := adv_cases i
  omega

theorem diag_mem (D : Hidden n) (i : Fin n) : (i, i) ∈ D.edgesᶜ :=
  mem_compl.mpr fun h => disjoint_left.mp D.avoid h (mem_union.mpr (.inl (mem_matched.mpr rfl)))

theorem adv_mem (D : Hidden n) (i : Fin n) : (i, adv i) ∈ D.edgesᶜ :=
  mem_compl.mpr fun h => disjoint_left.mp D.avoid h
    (mem_union.mpr (.inr (mem_matched.mpr (rotate_adv i))))

/-- Distance of a row from a starting row of the forcing chain. -/
def depth (c : ℕ) (i : Fin n) : ℕ := c - i.val + (i.val - c)

/-- For the diagonal, a winner's preferred rotation partner is already
claimed by a closer diagonal pair, unless this is the erased edge. -/
theorem before_step (hn : 2 ≤ n) (h : adv i = j) (he : (i, j) ≠ pivot hn) :
    (i.val < n / 2 → depth (n / 2) j < depth (n / 2) i) ∧
    (n / 2 ≤ j.val → depth (n / 2) i < depth (n / 2) j) := by
  simp only [ne_eq, pivot, Prod.mk.injEq, Fin.ext_iff] at he
  have := adv_cases i
  unfold depth
  omega

/-- For the rotation, a loser's diagonal partner is already taken by a
closer rotation pair. This includes the receiver at zero on the last step. -/
theorem after_step (hn : 2 ≤ n) (h : adv i = j) :
    (n / 2 ≤ j.val → depth (n / 2 - 1) i < depth (n / 2 - 1) j) ∧
    (j.val < n / 2 → depth (n / 2 - 1) j < depth (n / 2 - 1) i) := by
  have := adv_cases i
  unfold depth
  omega

/-! ## A single strict profile -/

def score (r : ℕ) (i : Fin n) : ℕ := r * n + i.val

theorem score_lt {r s : ℕ} (h : r < s) : score r i < score s j := by
  have hmul := Nat.mul_le_mul_right n (show r + 1 ≤ s from h)
  rw [Nat.succ_mul] at hmul
  unfold score
  omega

theorem score_inj {r s : ℕ} (h : score r i = score s j) : i = j := by
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · exact ((score_lt hlt).ne h).elim
  · exact Fin.ext (Nat.add_left_cancel h)
  · exact ((score_lt hgt).ne h.symm).elim

theorem tier_le {r s : ℕ} (h : score r i < score s j) : r ≤ s :=
  le_of_not_gt fun h' => lt_asymm h (score_lt h')

/-- Winners rank hidden levels upwards, then rotation, then diagonal.
Losers put the diagonal first and read the hidden levels downwards. -/
def tier (D : Hidden n) (i j : Fin n) (win : Prop) : ℕ :=
  if (i, j) ∈ D.edges then (if win then D.level i j else n - D.level i j)
  else if i = j then (if win then n + 2 else 0)
  else if adv i = j then n + 1 else n + 3

def profile (D : Hidden n) : Profile n where
  mrank i j := score (tier D i j (i.val < n / 2)) j
  wrank j i := score (tier D i j (n / 2 ≤ j.val)) i
  minj _ _ _ h := score_inj h
  winj _ _ _ h := score_inj h

theorem tier_hidden (h : (i, j) ∈ D.edges) (win : Prop) :
    tier D i j win = if win then D.level i j else n - D.level i j := by
  rw [tier, ite_eq_left h]

theorem hidden_lt (h : (i, j) ∈ D.edges) (win : Prop) : tier D i j win < n + 1 := by
  have := D.small i j h
  rw [tier_hidden h]
  split <;> omega

theorem tier_diag (D : Hidden n) (i : Fin n) (win : Prop) :
    tier D i i win = if win then n + 2 else 0 := by
  rw [tier, ite_eq_right (mem_compl.mp (diag_mem D i)), ite_eq_left rfl]

theorem tier_adv (hn : 2 ≤ n) (D : Hidden n) (i : Fin n) (win : Prop) :
    tier D i (adv i) win = n + 1 := by
  rw [tier, ite_eq_right (mem_compl.mp (adv_mem D i)), ite_eq_right (adv_ne hn i).symm, ite_eq_left rfl]

theorem prefer_diag (h : (i, j) ∈ D.edgesᶜ) (hne : i ≠ j) {win : Prop}
    (hw : win → adv i ≠ j) (k : Fin n) : tier D k k win < tier D i j win := by
  rw [tier_diag, tier, ite_eq_right (mem_compl.mp h), ite_eq_right hne]
  by_cases hw' : win
  · rw [ite_eq_left hw', ite_eq_right (hw hw')]
    omega
  rw [ite_eq_right hw']
  split <;> omega

theorem prefer_adv (h : (i, j) ∈ D.edgesᶜ) (hne : adv i ≠ j) {win : Prop}
    (hl : ¬ win → i ≠ j) : n + 1 < tier D i j win := by
  rw [tier, ite_eq_right (mem_compl.mp h), ite_eq_right hne]
  by_cases hw : win
  · rw [ite_eq_left hw]
    split <;> omega
  rw [ite_eq_right (hl hw)]
  omega

/-! ## The restricted matchings, even allowing singles -/

theorem force_pair {G : Graph n} {g : Assignment n} (hg : StableOn (profile D) G g)
    (h : (i, j) ∈ G)
    (hm : ∀ k, g i = some k → k ≠ j → tier D i j (i.val < n / 2) < tier D i k (i.val < n / 2))
    (hw : ∀ k, g k = some j → k ≠ i → tier D i j (n / 2 ≤ j.val) < tier D k j (n / 2 ≤ j.val)) :
    g i = some j := by
  by_contra hne
  apply hg.2.2 _ h
  exact ⟨fun k hk => score_lt (hm k hk (fun he => hne (he ▸ hk))),
    fun k hk => score_lt (hw k hk (fun he => hne (he ▸ hk)))⟩

theorem unique_of_forced {p : Profile n} {G : Graph n} {f : Assignment n}
    (hf : ∀ g, StableOn p G g → g = f) : UniqueStable p G f := by
  obtain ⟨g, hg⟩ := outcome_exists p G
  exact ⟨hf g hg.stable ▸ hg.stable, hf⟩

theorem unique_diag (hn : 2 ≤ n) (D : Hidden n) :
    UniqueStable (profile D) (D.edgesᶜ.erase (pivot hn)) (diagonal n) := by
  apply unique_of_forced
  intro g hg
  funext i
  change g i = some i
  induction i using (measure (depth (n / 2))).wf.induction with
  | h i ih =>
    have he : (i, i) ≠ pivot hn := fun h => adv_ne hn i (pivot_spec hn h).1
    apply force_pair hg (mem_erase.mpr ⟨he, diag_mem D i⟩)
    · intro k hk hki
      obtain ⟨hne, hmem⟩ := mem_erase.mp (hg.1 _ _ hk)
      apply prefer_diag hmem hki.symm
      intro hw hstep
      have hlt := (before_step hn hstep hne).1 hw
      exact hki (hg.2.1 _ _ _ (ih k hlt) hk)
    · intro k hk hki
      obtain ⟨hne, hmem⟩ := mem_erase.mp (hg.1 _ _ hk)
      apply prefer_diag hmem hki
      intro hw hstep
      have hlt := (before_step hn hstep hne).2 hw
      exact hki (Option.some.inj ((ih k hlt).symm.trans hk))

theorem unique_rotate (hn : 2 ≤ n) (D : Hidden n) :
    UniqueStable (profile D) D.edgesᶜ (rotate n n 0) := by
  apply unique_of_forced
  intro g hg
  funext i
  rw [rotate_adv]
  induction i using (measure (depth (n / 2 - 1))).wf.induction with
  | h i ih =>
    apply force_pair hg (adv_mem D i)
    · intro k hk hki
      rw [tier_adv hn]
      apply prefer_adv (hg.1 _ _ hk) hki.symm
      rintro hl rfl
      obtain ⟨u, hu⟩ := Finite.surjective_of_injective adv_inj i
      have hlt := (after_step hn hu).1 (le_of_not_gt hl)
      have hgu := ih u hlt
      rw [hu] at hgu
      exact (adv_ne hn u) (hu.trans (hg.2.1 _ _ _ hk hgu))
    · intro k hk hki
      rw [tier_adv hn]
      apply prefer_adv (hg.1 _ _ hk) (fun he => hki (adv_inj he))
      rintro hl rfl
      have hlt := (after_step hn (i := i) rfl).2 (lt_of_not_ge hl)
      exact adv_ne hn _ (Option.some.inj ((ih _ hlt).symm.trans hk))

/-! ## Full-market blocking pairs -/

theorem block_diag (hn : 2 ≤ n) (D : Hidden n)
    (hs : StableOn (profile D) (D.edgesᶜ.erase (pivot hn)) (diagonal n)) :
    blocking (profile D) (diagonal n) = {pivot hn} := by
  ext ⟨i, j⟩
  rw [mem_blocking, mem_singleton]
  constructor
  · intro hb
    by_contra he
    by_cases h : (i, j) ∈ D.edges
    · -- A hidden edge has a loser, who puts the diagonal first.
      have hsame := D.same i j h
      have hsmall := D.small i j h
      simp only [Blocks] at hb
      by_cases hi : i.val < n / 2
      · have hj : ¬ n / 2 ≤ j.val := not_le.mpr (hsame.mp hi)
        apply lt_asymm (hb.2 j rfl)
        apply score_lt
        rw [tier_diag, tier_hidden h, ite_eq_right hj, ite_eq_right hj]
        omega
      · apply lt_asymm (hb.1 i rfl)
        apply score_lt
        rw [tier_diag, tier_hidden h, ite_eq_right hi, ite_eq_right hi]
        omega
    exact hs.2.2 _ (mem_erase.mpr ⟨he, mem_compl.mpr h⟩) hb
  · intro he
    obtain ⟨rfl, hi, hj⟩ := pivot_spec hn he
    simp only [Blocks, diagonal, Option.some.injEq, forall_eq, forall_eq']
    constructor
    · apply score_lt
      rw [tier_adv hn, tier_diag, ite_eq_left hi]
      omega
    · apply score_lt
      rw [tier_adv hn, tier_diag, ite_eq_left hj]
      omega

theorem block_rotate (hn : 2 ≤ n) (D : Hidden n)
    (hs : StableOn (profile D) D.edgesᶜ (rotate n n 0)) :
    blocking (profile D) (rotate n n 0) = D.edges := by
  ext ⟨i, j⟩
  rw [mem_blocking]
  constructor
  · intro hb
    by_contra h
    exact hs.2.2 _ (mem_compl.mpr h) hb
  · intro h
    simp only [Blocks, rotate_adv, Option.some.injEq]
    constructor
    · rintro k rfl
      apply score_lt
      rw [tier_adv hn]
      exact hidden_lt h _
    · rintro k rfl
      apply score_lt
      rw [tier_adv hn]
      exact hidden_lt h _

/-! ## All compatible selections are unanimous alternatives -/

theorem no_block {s : Fin n → Fin n} (hs : Compatible D s) (i k : Fin n) :
    ¬ Blocks (profile D) (toAssignment s) (i, s k) := by
  intro hb
  simp only [Blocks] at hb
  have hm := tier_le (hb.1 (s i) rfl)
  have hw := tier_le (hb.2 k rfl)
  have hi := hs.2.1 i
  have hk := hs.2.1 k
  by_cases h : (i, s k) ∈ D.edges
  · -- Opposite orders force a blocking level to equal the chosen level.
    obtain ⟨heq, htie⟩ := hs.2.2 i k h
    have hsame := D.same i (s k) h
    have hsmall := D.small i (s k) h
    have hsmall' := D.small i (s i) hi
    rw [tier_hidden h, tier_hidden hi] at hm
    rw [tier_hidden h, tier_hidden hk] at hw
    have he : D.level i (s k) = D.level i (s i) := by
      split_ifs at hm hw <;> omega
    obtain rfl := htie he
    exact (lt_irrefl _) (hb.1 (s i) rfl)
  · -- The only visible edge above a hidden partner is a loser's diagonal;
    -- the other endpoint of that edge is a winner.
    have hmi := hidden_lt hi (i.val < n / 2)
    have hwk := hidden_lt hk (n / 2 ≤ (s k).val)
    rw [tier, ite_eq_right h] at hm hw
    split_ifs at hm hw <;> omega

theorem unanimous (D : Hidden n) (hb : blocking (profile D) (rotate n n 0) = D.edges)
    (s : Fin n → Fin n) (hs : Compatible D s) :
    Unanimous (profile D) (rotate n n 0) (toAssignment s) := by
  refine ⟨fun i => ⟨s i, rfl⟩, ⟨fun _ _ _ => mem_univ _, ?_, ?_⟩, ?_⟩
  · intro i k j hi hk
    exact hs.1 (Option.some.inj (hi.trans hk.symm))
  · rintro ⟨i, j⟩ _
    obtain ⟨k, rfl⟩ := Finite.surjective_of_injective hs.1 j
    exact no_block hs i k
  · rw [hb]
    rintro ⟨i, j⟩ h
    have he : s i = j := Option.some.inj (mem_matched.mp h)
    rw [← he]
    exact hs.2.1 i

end Split

open Split in
/-- The same two forcing chains work for any hidden graph and level order
satisfying `Hidden`. Every compatible selection is stable on the full market. -/
theorem force_hidden {n : ℕ} (hn : 2 ≤ n) (D : Hidden n) :
    ∃ p : Profile n, let H := D.edgesᶜ; let e := pivot hn
      e ∈ H ∧ UniqueStable p (H.erase e) (diagonal n) ∧
      UniqueStable p H (rotate n n 0) ∧
      blocking p (diagonal n) = {e} ∧ blocking p (rotate n n 0) = D.edges ∧
      (∀ s, Compatible D s → Unanimous p (rotate n n 0) (toAssignment s)) := by
  have hd := unique_diag hn D
  have hr := unique_rotate hn D
  have hb := block_rotate hn D hr.1
  refine ⟨profile D, ?_, hd, hr, block_diag hn D hd.1, hb, unanimous D hb⟩
  generalize he : pivot hn = e
  obtain ⟨i, j⟩ := e
  rw [← (pivot_spec hn he.symm).1]
  exact adv_mem D i

end OneEdge
