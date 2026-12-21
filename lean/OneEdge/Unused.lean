module

public import OneEdge.Model

/-!
# The unused edge

We track the proposals that survive the receiver-side truncation of §3
inside the original run. Once the old partner of `e.1` has such a proposal,
everyone who has made one is held. Any further surviving proposal to her
would have to come from one of these proposers, which is impossible.
-/

@[expose] public section

open SampledDA Finset Classical

namespace OneEdge

variable {n : ℕ} {p : Profile n} {G P : Graph n} {f g : Assignment n} {e : Pair n}

/-- If the old partners of the proposers in `S` are covered by `g` using only
proposers in `S`, all proposers in `S` are matched by `g`. -/
private theorem covered {S : Fin n → Prop} (hf : StableOn p G f)
    (h : ∀ i, S i → ∃ j w, S j ∧ f i = some w ∧ g j = some w) :
    ∀ i, S i → ∃ w, g i = some w := by
  have key : ∀ i : Subtype S, ∃ j : Subtype S, ∃ w, f i = some w ∧ g j = some w := by
    intro i
    obtain ⟨j, w, hj, hiw, hjw⟩ := h i i.property
    exact ⟨⟨j, hj⟩, w, hiw, hjw⟩
  choose σ hσ using key
  have hinj : Function.Injective σ := by
    intro i j hij
    obtain ⟨w, hi, hwi⟩ := hσ i
    obtain ⟨v, hj, hvj⟩ := hσ j
    rw [hij] at hwi
    obtain rfl := Option.some.inj (hwi.symm.trans hvj)
    exact Subtype.ext (hf.2.1 _ _ _ hi hj)
  intro i hi
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hinj ⟨i, hi⟩
  obtain ⟨w, -, hw⟩ := hσ j
  rw [hj] at hw
  exact ⟨w, hw⟩

/-- No proposer gains when `g` is also stable on `G`. Hence any old
receiver left unmatched would block together with her old partner. -/
private theorem unused_perfect (hf : Outcome p G f) (hg : StableOn p G g)
    (hperf : Perfect f) : Perfect g := by
  intro m
  refine covered (S := fun _ => True) hf.stable ?_ m trivial
  intro i _
  obtain ⟨w, hw⟩ := hperf i
  by_cases hx : ∃ j, g j = some w
  · obtain ⟨j, hj⟩ := hx
    exact ⟨j, w, trivial, hw, hj⟩
  exfalso
  refine hg.2.2 _ (hf.stable.1 _ _ hw) ⟨?_, fun j hj => (hx ⟨j, hj⟩).elim⟩
  intro v hv
  obtain ⟨u, hu, hle⟩ := hf.optimal hg hv
  obtain rfl := Option.some.inj (hu.symm.trans hw)
  refine lt_of_le_of_ne hle fun heq => hx ⟨i, ?_⟩
  exact hv.trans (congrArg some (p.minj i heq).symm)

/-- A proposal that the receiver weakly prefers to her old partner. -/
private def Qualifies (p : Profile n) (f : Assignment n) (i w : Fin n) : Prop :=
  ∀ j, f j = some w → p.wrank w i ≤ p.wrank w j

private def Active (p : Profile n) (f : Assignment n) (P : Graph n) (i : Fin n) : Prop :=
  ∃ w, (i, w) ∈ P ∧ Qualifies p f i w

private theorem old_qualifies (hf : StableOn p G f) {i w : Fin n} (hw : f i = some w) :
    Qualifies p f i w := by
  intro j hj
  rw [hf.2.1 _ _ _ hj hw]

/-- A proposer other than `e.1` ranks the old partner first among qualifying edges. -/
private theorem old_best (hsole : blocking p f = {e}) {i w v : Fin n}
    (hi : i ≠ e.1) (hw : f i = some w) (hv : Qualifies p f i v) (hne : v ≠ w) :
    p.mrank i w < p.mrank i v := by
  by_contra! hle
  have hb : Blocks p f (i, v) := by
    constructor
    · intro u hu
      obtain rfl := Option.some.inj (hw.symm.trans hu)
      exact lt_of_le_of_ne hle (fun heq => hne (p.minj i heq))
    · intro j hj
      refine lt_of_le_of_ne (hv j hj) fun heq => hne ?_
      obtain rfl := p.winj v heq
      exact Option.some.inj (hj.symm.trans hw)
  have he := mem_blocking.mpr hb
  rw [hsole, mem_singleton] at he
  exact hi (congrArg Prod.fst he)

/-- Except at `e.1`, every active proposer has already proposed to the old
partner. If `r` has a qualifying proposal too, every active proposer's old
partner holds an active proposer, so no active proposer is free. -/
private theorem active_held (hf : StableOn p G f) (hperf : Perfect f)
    (hsole : blocking p f = {e}) {r : Fin n} (hr : f e.1 = some r)
    (hI : Inv p (insert e G) P) (hR : ∃ j, (j, r) ∈ P ∧ Qualifies p f j r) :
    ∀ i, Active p f P i → ∃ w, wife p P i = some w := by
  apply covered hf
  intro i ha
  obtain ⟨w, hw⟩ := hperf i
  have hq : ∃ j, (j, w) ∈ P ∧ Qualifies p f j w := by
    by_cases hi : i = e.1
    · rw [hi, hr] at hw
      rwa [← Option.some.inj hw]
    obtain ⟨v, hv, hvq⟩ := ha
    refine ⟨i, ?_, old_qualifies hf hw⟩
    by_cases heq : v = w
    · rwa [← heq]
    exact hI.closed _ _ _ hv (mem_insert_of_mem (hf.1 _ _ hw)) (old_best hsole hi hw hvq heq)
  obtain ⟨j, hj, hjq⟩ := hq
  obtain ⟨m, hm⟩ := exists_holds p hj
  refine ⟨m, w, ⟨w, hm.1, ?_⟩, hw, wife_of_holds hI hm⟩
  exact fun a ha => (hm.2 _ hj).trans (hjq a ha)

/-- A qualifying proposal to `r` is never the proposer's first qualifying
proposal: `e.1` tries `e` first, and anyone else tries the old partner first. -/
private theorem active_before (hf : StableOn p G f) (hperf : Perfect f)
    (hsole : blocking p f = {e}) {r i : Fin n} (hr : f e.1 = some r)
    (hq : Qualifies p f i r) (hbest : ∀ w, (i, w) ∈ insert e G → (i, w) ∉ P →
      p.mrank i r ≤ p.mrank i w) : Active p f P i := by
  by_cases hi : i = e.1
  · subst i
    have hb : Blocks p f e := mem_blocking.mp (by rw [hsole]; exact mem_singleton_self _)
    refine ⟨e.2, ?_, fun j hj => (hb.2 j hj).le⟩
    by_contra hn
    exact (hb.1 _ hr).not_ge (hbest _ (mem_insert_self _ _) hn)
  obtain ⟨w, hw⟩ := hperf i
  have hne : r ≠ w := by
    rintro rfl
    exact hi (hf.2.1 _ _ _ hw hr)
  refine ⟨w, ?_, old_qualifies hf hw⟩
  by_contra hn
  exact (old_best hsole hi hw hq hne).not_ge (hbest _ (mem_insert_of_mem (hf.1 _ _ hw)) hn)

/-- The two preceding facts imply uniqueness of the qualifying proposal to `r`. -/
private theorem unique_at_old (hf : StableOn p G f) (hperf : Perfect f)
    (hsole : blocking p f = {e}) {r : Fin n} (hr : f e.1 = some r)
    {k : ℕ} (hRun : Run p (insert e G) k P) :
    ∀ i j, (i, r) ∈ P → Qualifies p f i r → (j, r) ∈ P → Qualifies p f j r → i = j := by
  induction hRun with
  | zero => simp
  | @step k P P' hRun hs ih =>
    obtain ⟨m, w, hfree, -, -, hbest, rfl⟩ := hs
    have first : w = r → Qualifies p f m r → ∀ j, (j, r) ∈ P → ¬ Qualifies p f j r := by
      rintro rfl hq j hj hjq
      have ha := active_before hf hperf hsole hr hq hbest
      obtain ⟨v, hv⟩ := active_held hf hperf hsole hr hRun.inv ⟨j, hj, hjq⟩ m ha
      exact hfree v (holds_of_wife hv)
    intro i j hi hiq hj hjq
    simp only [mem_insert] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact (Prod.mk.inj (hi.trans hj.symm)).1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
      exact (first rfl hiq _ hj hjq).elim
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
      exact (first rfl hjq _ hi hiq).elim
    · exact ih i j hi hiq hj hjq

/-- When the only blocker is added but not matched, its proposer keeps the old partner. -/
theorem unused_keeps {n : ℕ} {p : Profile n} {G : Graph n} {f g : Assignment n} {e : Pair n}
    (hf : Outcome p G f) (hg : Outcome p (insert e G) g)
    (hperf : Perfect f) (hsole : blocking p f = {e}) (hu : e ∉ matched g) :
    g e.1 = f e.1 := by
  have hG : StableOn p G g := by
    refine ⟨?_, hg.stable.2.1, fun q hq => hg.stable.2.2 q (mem_insert_of_mem hq)⟩
    intro i w hw
    rcases mem_insert.mp (hg.stable.1 _ _ hw) with he | h
    · exfalso
      apply hu
      rw [← he]
      exact mem_matched.mpr hw
    · exact h
  obtain ⟨w, hw⟩ := unused_perfect hf hG hperf e.1
  obtain ⟨r, hr, hle⟩ := hf.optimal hG hw
  obtain ⟨k, P, hRun, -, rfl⟩ := hg
  -- The proposer cannot gain, so the old partner was tried.
  have hp : (e.1, r) ∈ P := by
    have hmem := (holds_of_wife hw).1
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hRun.inv.closed _ _ _ hmem (mem_insert_of_mem (hf.stable.1 _ _ hr)) hlt
    · rwa [p.minj _ heq]
  refine (wife_of_holds hRun.inv (w := r) ⟨hp, ?_⟩).trans hr.symm
  intro i hi
  by_contra! hlt
  have hiq : Qualifies p f i r := by
    intro j hj
    rw [hf.stable.2.1 _ _ _ hj hr]
    exact hlt.le
  have heq := unique_at_old hf.stable hperf hsole hr hRun i e.1 hi hiq hp
    (old_qualifies hf.stable hr)
  exact hlt.ne (congrArg _ heq)

end OneEdge
