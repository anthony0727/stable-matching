module

public import OneEdge.Alts

/-!
# Counting perfect matchings of missing edges

Split on a column whose partner varies. There are at most two possible
rows. In either branch, the other row also has its partner determined:
it has at most one missing edge left. Thus each binary choice fixes at
least two rows, without needing a decomposition into paths and cycles.
-/

@[expose] public section
open Finset SampledDA Classical
noncomputable section
namespace OneEdge

namespace Degree

variable {n : ℕ} {H : Graph n} {a b : Assignment n}

private structure Eligible (H : Graph n) (a : Assignment n) : Prop where
  full : Perfect a
  inj : Function.Injective a
  missing : ∀ i j, a i = some j → (i,j) ∉ H

private theorem Eligible.covers (ha : Eligible H a) (j : Fin n) : ∃ i, a i = some j := by
  choose f hf using ha.full
  have hinj : Function.Injective f := by
    intro i k h
    apply ha.inj
    rw [hf i, hf k, h]
  obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hinj j
  exact ⟨i, hf i⟩

private theorem only_other {P : Fin n → Prop} [DecidablePred P] {x y z : Fin n}
    (h : (univ.filter P).card ≤ 2) (hx : P x) (hy : P y) (hz : P z)
    (hyx : y ≠ x) (hzx : z ≠ x) : y = z := by
  have hc : ((univ.filter P).erase x).card ≤ 1 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hx⟩)]
    exact Nat.sub_le_sub_right h 1
  exact card_le_one_iff.mp hc
    (mem_erase.mpr ⟨hyx, mem_filter.mpr ⟨mem_univ _, hy⟩⟩)
    (mem_erase.mpr ⟨hzx, mem_filter.mpr ⟨mem_univ _, hz⟩⟩)

/-- Assigning column `j` to `i` forces the partner of its other possible row `k`. -/
private theorem fixed (hs : Sparse H) (ha : Eligible H a) (hb : Eligible H b)
    {i k j : Fin n} (hik : i ≠ k) (hkj : (k,j) ∉ H)
    (hai : a i = some j) (hbi : b i = some j) : a k = b k := by
  obtain ⟨l, hl⟩ := ha.full k
  obtain ⟨m, hm⟩ := hb.full k
  rw [hl, hm]
  apply congrArg some
  refine only_other (hs.1 k) hkj (ha.missing k l hl) (hb.missing k m hm) ?_ ?_
  · rintro rfl
    exact hik (ha.inj (hai.trans hl.symm))
  · rintro rfl
    exact hik (hb.inj (hbi.trans hm.symm))

/-- Only rows in `s` are allowed to vary across the family. -/
private theorem count (hs : Sparse H) (s : Finset (Fin n)) (F : Finset (Assignment n))
    (hF : ∀ a ∈ F, Eligible H a)
    (agree : ∀ a ∈ F, ∀ b ∈ F, ∀ i ∉ s, a i = b i) :
    F.card ≤ 2^(s.card/2) := by
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    by_cases h : F.card ≤ 1
    · exact h.trans (Nat.one_le_pow _ _ (by decide))
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (lt_of_not_ge h)
    obtain ⟨i, hne⟩ := Function.ne_iff.mp hab
    obtain ⟨j, hai⟩ := (hF a ha).full i
    obtain ⟨k, hbk⟩ := (hF b hb).covers j
    have hik : i ≠ k := by
      rintro rfl
      exact hne (hai.trans hbk.symm)
    have hi : i ∈ s := by
      by_contra hi
      exact hne (agree a ha b hb i hi)
    have hk : k ∈ s := by
      by_contra hk
      exact hik ((hF a ha).inj (hai.trans ((agree a ha b hb k hk).trans hbk).symm))
    have hij := (hF a ha).missing i j hai
    have hkj := (hF b hb).missing k j hbk
    let B (u : Fin n) := F.filter fun c => c u = some j
    have cover : F ⊆ B i ∪ B k := by
      intro c hc
      by_cases he : c i = some j
      · exact mem_union_left _ (mem_filter.mpr ⟨hc, he⟩)
      obtain ⟨l, hl⟩ := (hF c hc).covers j
      have hli : l ≠ i := by rintro rfl; exact he hl
      have hlk := only_other (hs.2 j) hij ((hF c hc).missing l j hl) hkj hli hik.symm
      exact mem_union_right _ (mem_filter.mpr ⟨hc, hlk ▸ hl⟩)
    have branch (u v : Fin n) (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v)
        (hvj : (v,j) ∉ H) : (B u).card ≤ 2^((s.card-2)/2) := by
      have hm : v ∈ s.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
      have hc : ((s.erase u).erase v).card = s.card - 2 := by
        rw [card_erase_of_mem hm, card_erase_of_mem hu]
        omega
      rw [← hc]
      apply ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset v _) (erase_ssubset hu)) (B u)
      · exact fun c h => hF c (mem_filter.mp h).1
      intro c hcu d hdu r hr
      obtain ⟨hc, hcu⟩ := mem_filter.mp hcu
      obtain ⟨hd, hdu⟩ := mem_filter.mp hdu
      by_cases hrv : r = v
      · subst r
        exact fixed hs (hF c hc) (hF d hd) huv hvj hcu hdu
      by_cases hru : r = u
      · subst r
        exact hcu.trans hdu.symm
      exact agree c hc d hd r fun hrs => hr (mem_erase.mpr ⟨hrv, mem_erase.mpr ⟨hru, hrs⟩⟩)
    have htwo : 1 < s.card := one_lt_card.mpr ⟨i, hi, k, hk, hik⟩
    have he : s.card / 2 = (s.card - 2) / 2 + 1 := by omega
    calc
      F.card ≤ (B i ∪ B k).card := card_le_card cover
      _ ≤ (B i).card + (B k).card := card_union_le _ _
      _ ≤ 2^((s.card-2)/2) + 2^((s.card-2)/2) :=
        Nat.add_le_add (branch i k hi hk hik hkj) (branch k i hk hi hik.symm hij)
      _ = 2^(s.card/2) := by rw [he, Nat.pow_succ, Nat.mul_two]

end Degree

/-- With at most two missing options per person, this bounds every family
of perfect matchings of missing edges, with no stability requirement. -/
theorem perfect_missing_bound {n : ℕ} {H : Graph n} (hs : Sparse H)
    (F : Finset (Assignment n))
    (hF : ∀ a ∈ F, Perfect a ∧ Function.Injective a ∧ Disjoint (matched a) H) :
    F.card ≤ 2^(n/2) := by
  have helig : ∀ a ∈ F, Degree.Eligible H a := by
    intro a ha
    obtain ⟨hp, hi, hd⟩ := hF a ha
    exact ⟨hp, hi, fun i j hij => disjoint_left.mp hd (mem_matched.mpr hij)⟩
  simpa using Degree.count hs univ F helig (by simp)

/-- Every edge of a unanimous alternative blocks `g`, so stability on `H`
forces the entire alternative to lie among the missing edges. -/
theorem degree_bound {n : ℕ} {p : Profile n} {H : Graph n} {g : Assignment n}
    (hg : StableOn p H g) (hs : Sparse H) :
    (alternatives p g).card ≤ 2^(n/2) := by
  apply perfect_missing_bound hs
  intro a ha
  obtain ⟨hp, hstable, hblock⟩ := mem_alternatives.mp ha
  refine ⟨hp, ?_, disjoint_left.mpr ?_⟩
  · intro i k he
    obtain ⟨j, hj⟩ := hp k
    exact hstable.2.1 i k j (he.trans hj) hj
  · intro q hq hH
    exact hg.2.2 q hH (mem_blocking.mp (hblock hq))

end OneEdge
