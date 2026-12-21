module

public import OneEdge.Alts

/-!
# Independent squares

Indices `2r` and `2r+1` form a proposer pair. They can use either
receiver in the preceding pair in their half. A subset of the proposer
pairs records exactly which squares use the crossed matching.
-/

@[expose] public section

open Finset SampledDA Classical
noncomputable section
namespace OneEdge

variable {n : ℕ}

/-- In the extremal construction the bound of two is tight at every vertex. -/
def TwoMissing (H : Graph n) : Prop :=
  (∀ i : Fin n, (univ.filter fun j : Fin n => (i,j) ∉ H).card = 2) ∧
  (∀ j : Fin n, (univ.filter fun i : Fin n => (i,j) ∉ H).card = 2)

theorem TwoMissing.sparse {H : Graph n} (h : TwoMissing H) : Sparse H :=
  ⟨fun i => (h.1 i).le, fun j => (h.2 j).le⟩

namespace Squares

/-- Previous square, wrapping separately within each half. -/
def prev (n a : ℕ) : ℕ :=
  if a = 0 then n/4 - 1 else if a = n/4 then n/2 - 1 else a - 1

variable (hn : 12 ≤ n) (hd : 4 ∣ n)
include hn hd

theorem prev_lt (i : Fin n) : prev n (i.val/2) < n/2 := by
  unfold prev
  split_ifs <;> omega

theorem prev_inj (i k : Fin n)
    (h : prev n (i.val/2) = prev n (k.val/2)) : i.val/2 = k.val/2 := by
  unfold prev at h
  split_ifs at h <;> omega

theorem half (i j : Fin n) (h : j.val/2 = prev n (i.val/2)) :
    i.val < n/2 ↔ j.val < n/2 := by
  unfold prev at h
  split_ifs at h <;> omega

theorem outside (i j : Fin n) (h : j.val/2 = prev n (i.val/2)) :
    (i,j) ∉ basePairs n n 0 := by
  unfold prev at h
  apply outside_base <;> split_ifs at h <;> omega

/-- Level zero is straight, level one crossed. -/
def squares : Hidden n where
  edges := univ.filter fun q => q.2.val/2 = prev n (q.1.val/2)
  level := fun i j => if i.val%2 = j.val%2 then 0 else 1
  same := fun i j h => half hn hd i j (mem_filter.mp h).2
  avoid := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ h
    exact outside hn hd i j (mem_filter.mp h).2
  small := by
    intro i j _
    split <;> omega

@[simp] theorem edge {i j : Fin n} :
    (i,j) ∈ (squares hn hd).edges ↔ j.val/2 = prev n (i.val/2) := by
  simp [squares]

def parity (i : Fin n) : Fin 2 := ⟨i.val % 2, by omega⟩

theorem sparse : Sparse (squares hn hd).edgesᶜ := by
  constructor
  · intro i
    rw [← Fintype.card_fin 2, ← card_univ]
    apply card_le_card_of_injOn parity (fun _ _ => mem_univ _)
    intro j hj l hl he
    simp only [mem_coe, mem_filter, mem_compl, not_not, edge] at hj hl
    have := congrArg Fin.val he
    simp only [parity] at this
    exact Fin.ext (by omega)
  · intro j
    rw [← Fintype.card_fin 2, ← card_univ]
    apply card_le_card_of_injOn parity (fun _ _ => mem_univ _)
    intro i hi k hk he
    simp only [mem_coe, mem_filter, mem_compl, not_not, edge] at hi hk
    have hq := prev_inj hn hd i k (hi.2.symm.trans hk.2)
    have := congrArg Fin.val he
    simp only [parity] at this
    exact Fin.ext (by omega)

theorem size : (squares hn hd).edges.card = 2*n := by
  suffices (squares hn hd).edges.card = (univ : Finset (Fin 2 × Fin n)).card by
    simpa [Fintype.card_prod] using this
  apply card_bij (fun q _ => (parity q.2, q.1))
  · exact fun _ _ => mem_univ _
  · rintro ⟨i,j⟩ hj ⟨k,l⟩ hl he
    simp only [Prod.mk.injEq] at he
    obtain ⟨he, rfl⟩ := he
    have := congrArg Fin.val he
    simp only [parity] at this
    rw [edge] at hj hl
    exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  · rintro ⟨a,i⟩ _
    have := prev_lt hn hd i
    let j : Fin n := ⟨2*prev n (i.val/2) + a.val, by omega⟩
    refine ⟨(i,j), (edge hn hd).2 ?_, Prod.ext (Fin.ext ?_) rfl⟩
    · dsimp [j]; omega
    · dsimp [j, parity]; omega

/-- One bit per proposer pair, indexed from zero. -/
abbrev Bits (n : ℕ) := Finset (Fin (n/2))

def choice (B : Bits n) (i : Fin n) : Fin n :=
  ⟨2*prev n (i.val/2) +
    (if i.val/2 ∈ B.image Fin.val then 1-i.val%2 else i.val%2), by
    have := prev_lt hn hd i
    split <;> omega⟩

theorem target (B : Bits n) (i : Fin n) :
    (choice hn hd B i).val/2 = prev n (i.val/2) := by
  simp only [choice]
  split <;> omega

theorem choice_inj (B : Bits n) : Function.Injective (choice hn hd B) := by
  intro i k h
  have hv := congrArg Fin.val h
  have hi := target hn hd B i
  rw [h, target] at hi
  have hq := prev_inj hn hd i k hi.symm
  simp only [choice, hq] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

theorem chosen_level (B : Bits n) (i : Fin n) :
    (squares hn hd).level i (choice hn hd B i) =
      if i.val/2 ∈ B.image Fin.val then 1 else 0 := by
  simp only [squares, choice]
  split_ifs <;> omega

theorem compatible (B : Bits n) : Compatible (squares hn hd) (choice hn hd B) := by
  refine ⟨choice_inj hn hd B, fun i => (edge hn hd).mpr (target hn hd B i), ?_⟩
  intro i k hic
  rw [edge, target] at hic
  constructor
  · rw [chosen_level, chosen_level, prev_inj hn hd k i hic]
  · intro he
    have hi := target hn hd B i
    have hk := target hn hd B k
    apply choice_inj hn hd B
    apply Fin.ext
    change (if i.val%2 = (choice hn hd B k).val%2 then 0 else 1) =
      (if i.val%2 = (choice hn hd B i).val%2 then 0 else 1) at he
    split_ifs at he <;> omega

/-- Read bit r from the receiver of proposer 2r. -/
theorem distinct : Function.Injective (fun B : Bits n => toAssignment (choice hn hd B)) := by
  intro B C h
  ext r
  let i : Fin n := ⟨2*r.val, by omega⟩
  have hi : i.val/2 = r.val := by dsimp [i]; omega
  have he : choice hn hd B i = choice hn hd C i := Option.some.inj (congrFun h i)
  have hv := chosen_level hn hd B i
  rw [he, chosen_level, hi] at hv
  have mem (S : Bits n) : r.val ∈ S.image Fin.val ↔ r ∈ S := by
    simp [Fin.val_inj]
  simp only [mem] at hv
  split_ifs at hv <;> simp_all

/-- The all-straight and all-crossed assignments witness two different
missing partners at every vertex. -/
theorem two_missing : TwoMissing (squares hn hd).edgesᶜ := by
  have diff (i : Fin n) : choice hn hd ∅ i ≠ choice hn hd univ i := by
    intro he
    have h := chosen_level hn hd ∅ i
    have hm : i.val/2 ∈ (univ : Bits n).image Fin.val :=
      mem_image.mpr ⟨⟨i.val/2, by omega⟩, mem_univ _, rfl⟩
    rw [he, chosen_level, ite_eq_left hm] at h
    simp at h
  have miss (B : Bits n) (i : Fin n) : (i,choice hn hd B i) ∉ (squares hn hd).edgesᶜ :=
    fun ha => mem_compl.mp ha ((compatible hn hd B).2.1 i)
  constructor
  · intro i
    apply Nat.le_antisymm ((sparse hn hd).1 i)
    exact one_lt_card.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, miss ∅ i⟩,
      _, mem_filter.mpr ⟨mem_univ _, miss univ i⟩, diff i⟩
  · intro j
    apply Nat.le_antisymm ((sparse hn hd).2 j)
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective (choice_inj hn hd ∅) j
    obtain ⟨k, hk⟩ := Finite.surjective_of_injective (choice_inj hn hd univ) j
    apply one_lt_card.mpr
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, hi ▸ miss ∅ i⟩,
      k, mem_filter.mpr ⟨mem_univ _, hk ▸ miss univ k⟩, ?_⟩
    rintro rfl
    exact diff i (hi.trans hk.symm)

theorem many {p : Profile n} {g : Assignment n}
    (hall : ∀ s, Compatible (squares hn hd) s → Unanimous p g (toAssignment s)) :
    2^(n/2) ≤ (alternatives p g).card := by
  have sub : (univ : Finset (Bits n)).image (fun B => toAssignment (choice hn hd B)) ⊆
      alternatives p g := by
    intro a ha
    obtain ⟨B, _, rfl⟩ := mem_image.mp ha
    exact mem_alternatives.mpr (hall _ (compatible hn hd B))
  have h := card_le_card sub
  rw [card_image_of_injective _ (distinct hn hd)] at h
  simpa only [Bits, card_univ, Fintype.card_finset, Fintype.card_fin] using h

end Squares
end OneEdge
