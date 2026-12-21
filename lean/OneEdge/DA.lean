module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

/-!
# Deferred acceptance on a finite graph

Deterministic part extracted from the author's SampledDA project:
SampledDA.lean, Blueprint.lean (StableOn and S03), and Targets/S03.lean.
Ranks are injective natural numbers. An unmatched agent accepts any partner.
A run records a set of proposals, not a choice of tie-breaking order.
-/

@[expose] public section

open Finset

noncomputable section

-- Statements here use `if`, `Finset.filter` and `Finset.sum` over arbitrary predicates.
set_option linter.style.openClassical false

open Classical

namespace SampledDA

variable {M W : Type*}

/-- Strict preferences as rank functions: a lower rank is better. -/
structure Market (M W : Type*) where
  mrank : M → W → ℕ
  wrank : W → M → ℕ
  minj : ∀ m, Function.Injective (mrank m)
  winj : ∀ w, Function.Injective (wrank w)

/-! ## Deferred acceptance on a set `G` of sampled pairs

The state of a run is the set `P` of proposals made so far. -/

section Definitions

variable (mk : Market M W) (G : Finset (M × W))

/-- `w` holds `m`: he has proposed to her and none of her proposers is better. -/
def Holds (P : Finset (M × W)) (w : W) (m : M) : Prop :=
  (m, w) ∈ P ∧ ∀ m', (m', w) ∈ P → mk.wrank w m ≤ mk.wrank w m'

/-- No woman holds `m`. -/
def Free (P : Finset (M × W)) (m : M) : Prop := ∀ w, ¬ Holds mk P w m

/-- One proposal: a free man proposes to the best sampled woman he has not proposed to. -/
def Step (P P' : Finset (M × W)) : Prop :=
  ∃ m w, Free mk P m ∧ (m, w) ∈ G ∧ (m, w) ∉ P ∧
    (∀ w', (m, w') ∈ G → (m, w') ∉ P → mk.mrank m w ≤ mk.mrank m w') ∧
    P' = insert (m, w) P

/-- `Run k P`: the state `P` is reached from the empty state by exactly `k` proposals. -/
inductive Run : ℕ → Finset (M × W) → Prop
  | zero : Run 0 ∅
  | step {k : ℕ} {P P' : Finset (M × W)} : Run k P → Step mk G P P' → Run (k + 1) P'

/-- No further proposal is possible. -/
def Terminal (P : Finset (M × W)) : Prop := ¬ ∃ P', Step mk G P P'

/-- The partner of `m`: the woman holding him, if any. -/
def wife (P : Finset (M × W)) (m : M) : Option W :=
  if h : ∃ w, Holds mk P w m then some h.choose else none

/-- Invariants of the proposal set. -/
structure Inv (P : Finset (M × W)) : Prop where
  sub : P ⊆ G
  closed : ∀ m w w', (m, w) ∈ P → (m, w') ∈ G → mk.mrank m w' < mk.mrank m w → (m, w') ∈ P
  last : ∀ m w w', Holds mk P w m → (m, w') ∈ P → mk.mrank m w' ≤ mk.mrank m w

/-- `(m, w)` blocks the partial matching `f`: each of them is unmatched or strictly prefers
the other to the current partner. -/
def Blocks (f : M → Option W) (q : M × W) : Prop :=
  (∀ w', f q.1 = some w' → mk.mrank q.1 q.2 < mk.mrank q.1 w') ∧
  (∀ m', f m' = some q.2 → mk.wrank q.2 q.1 < mk.wrank q.2 m')

end Definitions

section Run

variable {mk : Market M W} {G : Finset (M × W)} {P P' : Finset (M × W)}

theorem Holds.man_unique {w : W} {m m' : M} (h : Holds mk P w m) (h' : Holds mk P w m') :
    m = m' :=
  mk.winj w (le_antisymm (h.2 m' h'.1) (h'.2 m h.1))

theorem Inv.woman_unique (hI : Inv mk G P) {w w' : W} {m : M}
    (h : Holds mk P w m) (h' : Holds mk P w' m) : w = w' :=
  mk.minj m (le_antisymm (hI.last m w' w h' h.1) (hI.last m w w' h h'.1))

/-- A woman with a proposer holds someone. -/
theorem exists_holds (mk : Market M W) {m : M} {w : W} (h : (m, w) ∈ P) :
    ∃ m', Holds mk P w m' := by
  have hne : (P.filter fun q => q.2 = w).Nonempty := ⟨(m, w), by simp [h]⟩
  obtain ⟨⟨a, b⟩, hq, hmin⟩ :=
    Finset.exists_min_image _ (fun q : M × W => mk.wrank w q.1) hne
  simp only [Finset.mem_filter] at hq
  obtain ⟨hq1, rfl⟩ := hq
  exact ⟨a, hq1, fun m' hm' => hmin (m', b) (by simp [hm'])⟩

theorem wife_of_holds (hI : Inv mk G P) {w : W} {m : M} (h : Holds mk P w m) :
    wife mk P m = some w := by
  have hex : ∃ w, Holds mk P w m := ⟨w, h⟩
  rw [wife, dite_eq_left hex]
  exact congrArg some (hI.woman_unique hex.choose_spec h)

theorem holds_of_wife {w : W} {m : M} (h : wife mk P m = some w) : Holds mk P w m := by
  by_cases hex : ∃ w, Holds mk P w m
  · rw [wife, dite_eq_left hex] at h
    obtain rfl := Option.some.inj h
    exact hex.choose_spec
  · rw [wife, dite_eq_right hex] at h
    cases h

/-- The output is a matching: no woman is the partner of two men. -/
theorem wife_injective {m m' : M} {w : W} (h : wife mk P m = some w)
    (h' : wife mk P m' = some w) : m = m' :=
  (holds_of_wife h).man_unique (holds_of_wife h')

theorem inv_empty (mk : Market M W) (G : Finset (M × W)) : Inv mk G ∅ :=
  ⟨by simp, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp [Holds] at h⟩

theorem Step.inv (hI : Inv mk G P) (hs : Step mk G P P') : Inv mk G P' := by
  obtain ⟨m, w, hfree, hG, hnP, hbest, rfl⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hG
    · exact hI.sub hq
  · intro m1 w1 w' h1 hG' hlt
    rcases Finset.mem_insert.mp h1 with heq | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      by_contra hcon
      have hnot : _ ∉ P := fun h => hcon (Finset.mem_insert_of_mem h)
      have := hbest w' hG' hnot
      omega
    · exact Finset.mem_insert_of_mem (hI.closed m1 w1 w' h1 hG' hlt)
  · intro m1 w1 w' hold hmem
    by_cases hm : m1 = m
    · subst hm
      have hw1 : w1 = w := by
        by_contra hne
        refine hfree w1 ⟨?_, fun m' hm' => hold.2 m' (Finset.mem_insert_of_mem hm')⟩
        rcases Finset.mem_insert.mp hold.1 with heq | h
        · exact absurd (Prod.mk.inj heq).2 hne
        · exact h
      subst hw1
      rcases Finset.mem_insert.mp hmem with heq | h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj heq
        exact le_rfl
      · by_contra hcon
        exact hnP (hI.closed _ _ _ h hG (not_le.mp hcon))
    · have hold' : Holds mk P w1 m1 := by
        refine ⟨?_, fun m' hm' => hold.2 m' (Finset.mem_insert_of_mem hm')⟩
        rcases Finset.mem_insert.mp hold.1 with heq | h
        · exact absurd (Prod.mk.inj heq).1 hm
        · exact h
      have hmem' : (m1, w') ∈ P := by
        rcases Finset.mem_insert.mp hmem with heq | h
        · exact absurd (Prod.mk.inj heq).1 hm
        · exact h
      exact hI.last m1 w1 w' hold' hmem'

theorem Step.card (hs : Step mk G P P') : P'.card = P.card + 1 := by
  obtain ⟨m, w, -, -, hnP, -, rfl⟩ := hs
  rw [Finset.card_insert_eq_ite, ite_eq_right hnP]

theorem Run.inv {k : ℕ} (h : Run mk G k P) : Inv mk G P := by
  induction h with
  | zero => exact inv_empty mk G
  | step _ hs ih => exact Step.inv ih hs

theorem Run.card {k : ℕ} (h : Run mk G k P) : P.card = k := by
  induction h with
  | zero => simp
  | step _ hs ih => rw [Step.card hs, ih]

/-- A run makes at most `|G|` proposals. -/
theorem Run.length_le {k : ℕ} (h : Run mk G k P) : k ≤ G.card := by
  rw [← h.card]
  exact Finset.card_le_card h.inv.sub

/-- A free man with an unused sampled pair can propose. -/
theorem exists_step {m : M} {w : W} (hfree : Free mk P m) (hG : (m, w) ∈ G)
    (hP : (m, w) ∉ P) : ∃ P', Step mk G P P' := by
  have hne : ((G \ P).filter fun q => q.1 = m).Nonempty := ⟨(m, w), by simp [hG, hP]⟩
  obtain ⟨⟨a, b⟩, hq, hmin⟩ :=
    Finset.exists_min_image _ (fun q : M × W => mk.mrank m q.2) hne
  simp only [Finset.mem_filter, Finset.mem_sdiff] at hq
  obtain ⟨⟨hqG, hqP⟩, rfl⟩ := hq
  exact ⟨_, a, b, hfree, hqG, hqP,
    fun w' hG' hP' => hmin (a, w') (by simp [hG', hP']), rfl⟩

/-- Deferred acceptance on `G` halts, after at most `|G|` proposals. -/
theorem exists_run_terminal (mk : Market M W) (G : Finset (M × W)) :
    ∃ k P, k ≤ G.card ∧ Run mk G k P ∧ Terminal mk G P := by
  by_contra hno
  have key : ∀ k, ∃ P, Run mk G k P := by
    intro k
    induction k with
    | zero => exact ⟨∅, Run.zero⟩
    | succ k ih =>
      obtain ⟨P, hP⟩ := ih
      by_cases hs : ∃ P', Step mk G P P'
      · obtain ⟨P', hstep⟩ := hs
        exact ⟨P', Run.step hP hstep⟩
      · exact absurd ⟨k, P, hP.length_le, hP, hs⟩ hno
  obtain ⟨P, hP⟩ := key (G.card + 1)
  have := hP.length_le
  omega

/-- When a run halts, no sampled pair blocks its matching. -/
theorem no_blocking_in_sample (hI : Inv mk G P) (ht : Terminal mk G P) {q : M × W}
    (hq : q ∈ G) : ¬ Blocks mk (wife mk P) q := by
  obtain ⟨m, w⟩ := q
  rintro ⟨hm, hw⟩
  dsimp only at hm hw
  by_cases hP : (m, w) ∈ P
  · obtain ⟨m', hm'⟩ := exists_holds mk hP
    have h1 := hw m' (wife_of_holds hI hm')
    have h2 := hm'.2 m hP
    omega
  · by_cases hfree : Free mk P m
    · exact ht (exists_step hfree hq hP)
    · simp only [Free, not_forall, not_not] at hfree
      obtain ⟨w0, hw0⟩ := hfree
      exact hP (hI.closed m w0 w hw0.1 hq (hm w0 (wife_of_holds hI hw0)))

/-- A matched pair is sampled. -/
theorem wife_mem (hI : Inv mk G P) {m : M} {w : W} (h : wife mk P m = some w) : (m, w) ∈ G :=
  hI.sub (holds_of_wife h).1

end Run

/-! ## Blocking pairs -/

section Blocking

variable [Fintype M] [Fintype W]

/-- The blocking pairs of `f`, counted against the full preferences. -/
def blocking (mk : Market M W) (f : M → Option W) : Finset (M × W) := univ.filter (Blocks mk f)

/-- The pairs matched by `f`. -/
def matched (f : M → Option W) : Finset (M × W) := univ.filter fun q => f q.1 = some q.2

end Blocking

/-- `f` is a matching inside `G` that no pair of `G` blocks. -/
def StableOn {M W : Type*} (mk : Market M W) (G : Finset (M × W)) (f : M → Option W) : Prop :=
  (∀ m w, f m = some w → (m, w) ∈ G) ∧
  (∀ m m' w, f m = some w → f m' = some w → m = m') ∧
  (∀ q ∈ G, ¬ Blocks mk f q)

/-- **S03.** Man-optimality on any set `G` of allowed pairs: a man matched in some matching
stable on `G` is matched by every halting run, to a woman he likes at least as much. -/
def S03 : Prop :=
  ∀ (M W : Type) [Fintype M] [Fintype W] (mk : Market M W) (G : Finset (M × W)) (k : ℕ)
    (P : Finset (M × W)) (f : M → Option W),
    Run mk G k P → Terminal mk G P → StableOn mk G f →
      ∀ m w', f m = some w' → ∃ w, wife mk P m = some w ∧ mk.mrank m w ≤ mk.mrank m w'

/-- **No stable partner rejects.** Let `f` be stable on `G`. Along a run on `G`, a man who has
proposed to his partner in `f` is still held by her. -/
theorem Run.holds_of_stableOn {M W : Type*} {mk : Market M W} {G : Finset (M × W)}
    {f : M → Option W} (hf : StableOn mk G f) {k : ℕ} {P : Finset (M × W)}
    (h : Run mk G k P) : ∀ m w, f m = some w → (m, w) ∈ P → Holds mk P w m := by
  obtain ⟨hfG, hfinj, hfstable⟩ := hf
  induction h with
  | zero =>
    intro m w _ hmem
    simp at hmem
  | @step k P P' hrun hs ih =>
    have hI : Inv mk G P := hrun.inv
    obtain ⟨m0, w0, hfree, hG0, hnP, hbest, rfl⟩ := hs
    intro m w hfm hmem
    refine ⟨hmem, ?_⟩
    intro m' hm'
    by_contra hlt
    rw [not_le] at hlt
    -- `hlt : wrank w m' < wrank w m`: the woman `w = f m` prefers `m'`, who proposed to her
    have hne : m' ≠ m := by
      rintro rfl
      exact lt_irrefl _ hlt
    -- in both cases the pair `(m', w)` is in `G` and blocks `f`
    have hw : ∀ m'', f m'' = some w → mk.wrank w m' < mk.wrank w m'' := by
      intro m'' hfm''
      obtain rfl : m'' = m := hfinj m'' m w hfm'' hfm
      exact hlt
    have hstrict : ∀ w'', f m' = some w'' → mk.mrank m' w ≤ mk.mrank m' w'' →
        mk.mrank m' w < mk.mrank m' w'' := by
      intro w'' hfm' hle
      refine lt_of_le_of_ne hle fun heq => hne ?_
      obtain rfl : w = w'' := mk.minj m' heq
      exact hfinj m' m w hfm' hfm
    rcases Finset.mem_insert.mp hmem with heq | hmemP
    · -- the new proposal is `m` to `w = f m`, and `m'` proposed to `w` earlier
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hm'P : (m', w) ∈ P := by
        rcases Finset.mem_insert.mp hm' with heq' | h
        · exact absurd (Prod.mk.inj heq').1 hne
        · exact h
      refine hfstable (m', w) (hI.sub hm'P) ⟨fun w'' hfm' => hstrict w'' hfm' ?_, hw⟩
      -- otherwise `m'` proposed to `f m'` before `w`, is still held by her, yet went on
      by_contra hcon
      rw [not_le] at hcon
      have hP'' : (m', w'') ∈ P := hI.closed m' w w'' hm'P (hfG m' w'' hfm') hcon
      have hlast := hI.last m' w'' w (ih m' w'' hfm' hP'') hm'P
      omega
    · -- `w` held `m` before the new proposal
      have hhold := ih m w hfm hmemP
      rcases Finset.mem_insert.mp hm' with heq' | h
      · -- the new proposal is `m'` to `w`
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
        refine hfstable (m', w) hG0 ⟨fun w'' hfm' => hstrict w'' hfm' ?_, hw⟩
        by_cases hP'' : (m', w'') ∈ P
        · -- `m'` proposed to `f m'`, so she holds him and he is not free
          exact absurd (ih m' w'' hfm' hP'') (hfree w'')
        · exact hbest w'' (hfG m' w'' hfm') hP''
      · have hle := hhold.2 m' h
        omega

/-- **Man-optimality** (the content of `S03`, in any universe and without `Fintype`): a man
matched by a matching `f` stable on `G` is matched by every halting run on `G`, to a woman he
likes at least as much. -/
theorem Run.wife_le_of_stableOn {M W : Type*} {mk : Market M W} {G : Finset (M × W)}
    {f : M → Option W} {k : ℕ} {P : Finset (M × W)} (hrun : Run mk G k P)
    (hterm : Terminal mk G P) (hf : StableOn mk G f) {m : M} {w' : W} (hfm : f m = some w') :
    ∃ w, wife mk P m = some w ∧ mk.mrank m w ≤ mk.mrank m w' := by
  have hI := hrun.inv
  have hnr := Run.holds_of_stableOn hf hrun
  by_cases hP : (m, w') ∈ P
  · exact ⟨w', wife_of_holds hI (hnr m w' hfm hP), le_rfl⟩
  · have hG : (m, w') ∈ G := hf.1 m w' hfm
    by_cases hfree : Free mk P m
    · exact absurd (exists_step hfree hG hP) hterm
    · simp only [Free, not_forall, not_not] at hfree
      obtain ⟨w, hw⟩ := hfree
      refine ⟨w, wife_of_holds hI hw, ?_⟩
      by_contra hcon
      rw [not_le] at hcon
      exact hP (hI.closed m w w' hw.1 hG hcon)

theorem S03_proof : S03 := by
  intro M W _ _ mk G k P f hrun hterm hf m w' hfm
  exact hrun.wife_le_of_stableOn hterm hf hfm

end SampledDA
