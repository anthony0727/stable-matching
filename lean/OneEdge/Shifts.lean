module

public import OneEdge.Alts

/-!
# Alternatives sharing no edges

Use the same backward shift inside each half, with distances from one
through ⌊n/2⌋ − 2. The halves need not have equal sizes. The distance
can be recovered from any one edge of the resulting matching.
-/

@[expose] public section

open Finset SampledDA Classical
noncomputable section
namespace OneEdge.Shifts

variable {n : ℕ}

abbrev Index (n : ℕ) := Fin (n/2-2)

/-- Shift backwards by k+1, wrapping around within each half. -/
def shift (k : Index n) (i : Fin n) : Fin n :=
  ⟨if i.val < n/2 then
      if k.val < i.val then i.val-k.val-1 else i.val+n/2-k.val-1
    else
      if n/2+k.val < i.val then i.val-k.val-1 else i.val+(n-n/2)-k.val-1, by
        have : k.val < n/2-2 := k.isLt
        split_ifs <;> omega⟩

def distance (i j : Fin n) : ℕ :=
  if j.val < i.val then i.val-j.val-1
  else if i.val < n/2 then i.val+n/2-j.val-1 else i.val+(n-n/2)-j.val-1

theorem recover (k : Index n) (i : Fin n) : distance i (shift k i) = k.val := by
  have : k.val < n/2-2 := k.isLt
  simp only [distance, shift]
  split_ifs <;> omega

theorem within (k : Index n) (i : Fin n) :
    i.val < n/2 ↔ (shift k i).val < n/2 := by
  have : k.val < n/2-2 := k.isLt
  simp only [shift]
  split_ifs <;> omega

theorem injective (k : Index n) : Function.Injective (shift k) := by
  intro i j he
  have h := congrArg Fin.val he
  have : k.val < n/2-2 := k.isLt
  simp only [shift] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem outside (k : Index n) (i : Fin n) :
    (i,shift k i) ∉ basePairs n n 0 := by
  have : k.val < n/2-2 := k.isLt
  apply outside_base <;> simp only [shift] <;> split_ifs <;> omega

def shifts (n : ℕ) : Hidden n where
  edges := univ.filter fun q => ∃ k : Index n, shift k q.1 = q.2
  level := distance
  same := by
    intro i j h
    obtain ⟨k, hk⟩ := (mem_filter.mp h).2
    change shift k i = j at hk
    subst j
    exact within k i
  avoid := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ h
    obtain ⟨k, hk⟩ := (mem_filter.mp h).2
    change shift k i = j at hk
    subst j
    exact outside k i
  small := by
    intro i j h
    obtain ⟨k, hk⟩ := (mem_filter.mp h).2
    change shift k i = j at hk
    subst j
    rw [recover]
    have : k.val < n/2-2 := k.isLt
    omega

theorem compatible (k : Index n) : Compatible (shifts n) (shift k) := by
  refine ⟨injective k, fun i => mem_filter.mpr ⟨mem_univ _, k, rfl⟩, ?_⟩
  intro i j h
  obtain ⟨l, he⟩ := (mem_filter.mp h).2
  change shift l i = shift k j at he
  change distance i (shift k i) = distance j (shift k j) ∧
    (distance i (shift k j) = distance i (shift k i) → i = j)
  rw [recover, recover, ← he, recover]
  exact ⟨rfl, fun hl => injective k (by rwa [Fin.ext hl] at he)⟩

def family (n : ℕ) : Finset (Assignment n) :=
  univ.image (fun k : Index n => toAssignment (shift k))

theorem size : (family n).card = n/2-2 := by
  have inj : Function.Injective (fun k : Index n => toAssignment (shift k)) := by
    intro k l he
    let i : Fin n := ⟨k.val, by have : k.val < n/2-2 := k.isLt; omega⟩
    have he' : shift k i = shift l i := Option.some.inj (congrFun he i)
    exact Fin.ext (by rw [← recover k i, he', recover])
  simp only [family, card_image_of_injective _ inj, card_univ, Index, Fintype.card_fin]

theorem disjoint {p : Profile n} {g : Assignment n}
    (hall : ∀ s, Compatible (shifts n) s → Unanimous p g (toAssignment s)) :
    DisjointAlts p g (family n) := by
  constructor
  · intro a ha
    obtain ⟨k, _, rfl⟩ := mem_image.mp ha
    exact hall _ (compatible k)
  · intro a ha b hb hab
    obtain ⟨k, _, rfl⟩ := mem_image.mp ha
    obtain ⟨l, _, rfl⟩ := mem_image.mp hb
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ hi hj
    simp only [mem_matched, toAssignment, Option.some.injEq] at hi hj
    have he : k = l := Fin.ext (by rw [← recover k i, hi, ← hj, recover])
    exact hab (by rw [he])

end OneEdge.Shifts
