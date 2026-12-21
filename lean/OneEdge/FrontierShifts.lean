module

public import OneEdge.FrontierBase

/-!
# Disjoint shifts at the frontier

Cut after the first `d+2` indices. Both blocks have length at least `d+2`,
so backward shifts by one through `d` avoid both base matchings. Each edge
recovers its shift index, giving `n*d` distinct edges in the `d` layers.
-/

@[expose] public section

open Finset SampledDA Classical
noncomputable section
namespace OneEdge.Frontier
namespace LayerShifts

variable {n d : ℕ}

/-- Shift backwards by `k+1`, wrapping separately inside each block. -/
def shift (hn : 2*d+4 ≤ n) (k : Fin d) (i : Fin n) : Fin n :=
  ⟨if i.val < d+2 then
      if k.val < i.val then i.val-k.val-1 else i.val+(d+2)-k.val-1
    else
      if d+2+k.val < i.val then i.val-k.val-1 else i.val+(n-(d+2))-k.val-1, by
    split_ifs <;> omega⟩

def distance (d : ℕ) (i j : Fin n) : ℕ :=
  if j.val < i.val then i.val-j.val-1
  else if i.val < d+2 then i.val+(d+2)-j.val-1 else i.val+(n-(d+2))-j.val-1

variable (hn : 2*d+4 ≤ n)

theorem recover (k : Fin d) (i : Fin n) : distance d i (shift hn k i) = k.val := by
  simp only [distance, shift]
  split_ifs <;> omega

theorem index_inj (i : Fin n) : Function.Injective (fun k => shift hn k i) := by
  intro k l h
  change shift hn k i = shift hn l i at h
  exact Fin.ext (by rw [← recover hn k i, h, recover])

theorem within (k : Fin d) (i : Fin n) :
    i.val < d+2 ↔ (shift hn k i).val < d+2 := by
  simp only [shift]
  split_ifs <;> omega

theorem shift_inj (k : Fin d) : Function.Injective (shift hn k) := by
  intro i j he
  have h := congrArg Fin.val he
  simp only [shift] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem outside (k : Fin d) (i : Fin n) :
    (i,shift hn k i) ∉ basePairs n n 0 := by
  apply outside_base <;> simp only [shift] <;> split_ifs <;> omega

def edge (q : Fin n × Fin d) : Pair n := (q.1, shift hn q.2 q.1)

theorem mem_edges {i j : Fin n} :
    (i,j) ∈ univ.image (edge hn) ↔ ∃ k, shift hn k i = j := by
  simp [edge]

def layers : Layers n (d+2) where
  edges := univ.image (edge hn)
  level := distance d
  same := by
    intro i j h
    obtain ⟨k, rfl⟩ := (mem_edges hn).mp h
    exact within hn k i
  sub := by
    intro q h
    obtain ⟨⟨i,k⟩, _, rfl⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨mem_univ _, outside hn k i, ?_⟩
    exact (le_or_gt (d+2) i.val).imp_right (within hn k i).mp
  small := by
    intro i j h
    obtain ⟨k, rfl⟩ := (mem_edges hn).mp h
    rw [recover]
    omega

theorem edge_count : (layers hn).edges.card = n*d := by
  have hinj : Function.Injective (edge hn) := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    simp only [edge, Prod.mk.injEq] at h
    obtain ⟨rfl, he⟩ := h
    exact Prod.ext rfl (index_inj hn i he)
  simp only [layers, card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin]

theorem coherent (k : Fin d) : Coherent (layers hn) (shift hn k) := by
  refine ⟨shift_inj hn k, fun i => (mem_edges hn).mpr ⟨k, rfl⟩, ?_⟩
  intro i j h
  obtain ⟨l, he⟩ := (mem_edges hn).mp h
  change distance d i (shift hn k i) = distance d j (shift hn k j) ∧
    (distance d i (shift hn k j) = distance d i (shift hn k i) → i = j)
  rw [recover, recover, ← he, recover]
  exact ⟨rfl, fun hl => shift_inj hn k (by rwa [Fin.ext hl] at he)⟩

end LayerShifts

open LayerShifts in
theorem layers_exist {n d : ℕ} (hd : 1 ≤ d) (hn : 2*d+4 ≤ n) :
    ∃ (D : Layers n (d+2)) (A : Finset (Assignment n)),
      D.edges.card = n*d ∧ A.card = d ∧
      ∀ (p : Profile n) (g : Assignment n),
        (∀ s, Coherent D s → Unanimous p g (toAssignment s)) → DisjointAlts p g A := by
  let f := fun k : Fin d => toAssignment (shift hn k)
  refine ⟨layers hn, univ.image f, edge_count hn, ?_, ?_⟩
  · have hinj : Function.Injective f := by
      intro k l h
      let i : Fin n := ⟨0, by omega⟩
      exact index_inj hn i (Option.some.inj (congrFun h i))
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro p g hall
    constructor
    · intro a ha
      obtain ⟨k, _, rfl⟩ := mem_image.mp ha
      exact hall _ (coherent hn k)
    · intro a ha b hb hab
      obtain ⟨k, _, rfl⟩ := mem_image.mp ha
      obtain ⟨l, _, rfl⟩ := mem_image.mp hb
      apply disjoint_left.mpr
      rintro ⟨i,j⟩ hi hj
      simp only [mem_matched, f, toAssignment, Option.some.injEq] at hi hj
      exact hab (congrArg f (index_inj hn i (hi.trans hj.symm)))

end OneEdge.Frontier
