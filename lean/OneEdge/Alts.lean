module

public import OneEdge.Sharp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option

/-!
# Unanimous alternatives

An alternative is a perfect matching on the **full** market. Requiring each
of its edges to block the restricted outcome means that both endpoints
strictly prefer this alternative. We count distinct assignments, not the
number of ways to describe them.
-/

@[expose] public section
open Finset SampledDA Classical
noncomputable section
namespace OneEdge

variable {n : ℕ}

def Unanimous (p : Profile n) (g a : Assignment n) : Prop :=
  Perfect a ∧ StableOn p univ a ∧ matched a ⊆ blocking p g

def alternatives (p : Profile n) (g : Assignment n) : Finset (Assignment n) :=
  univ.filter (Unanimous p g)

@[simp] theorem mem_alternatives {p : Profile n} {g a : Assignment n} :
    a ∈ alternatives p g ↔ Unanimous p g a := by
  simp [alternatives]

/-- At most two *missing* partners per person, on each side. -/
def Sparse (H : Graph n) : Prop :=
  (∀ i : Fin n, (univ.filter fun j : Fin n => (i,j) ∉ H).card ≤ 2) ∧
  (∀ j : Fin n, (univ.filter fun i : Fin n => (i,j) ∉ H).card ≤ 2)

def DisjointAlts (p : Profile n) (g : Assignment n) (A : Finset (Assignment n)) : Prop :=
  (∀ a ∈ A, Unanimous p g a) ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (matched a) (matched b)

def toAssignment (s : Fin n → Fin n) : Assignment n := fun i => some (s i)

/-- The boundary edge of the forward shift. -/
def pivot (hn : 2 ≤ n) : Pair n := (⟨n/2-1, by omega⟩, ⟨n/2, by omega⟩)

/-- Hidden pairs lie inside the halves, avoid the two restricted matchings,
and have an order (level) read in opposite directions at their endpoints. -/
structure Hidden (n : ℕ) where
  edges : Graph n
  level : Fin n → Fin n → ℕ
  same : ∀ i j, (i,j) ∈ edges → (i.val < n/2 ↔ j.val < n/2)
  avoid : Disjoint edges (basePairs n n 0)
  small : ∀ i j, (i,j) ∈ edges → level i j < n

/-- Across a hidden edge, both incident choices have the same level.
A different edge cannot tie them. The chosen level can vary by component. -/
def Compatible (D : Hidden n) (s : Fin n → Fin n) : Prop :=
  Function.Injective s ∧ (∀ i, (i,s i) ∈ D.edges) ∧
    ∀ i k, (i,s k) ∈ D.edges →
      D.level i (s i) = D.level k (s k) ∧ (D.level i (s k) = D.level i (s i) → i = k)

/-- A pair outside the diagonal and outside the forward cyclic shift. -/
theorem outside_base {i j : Fin n} (h : j.val ≠ i.val)
    (hs : j.val ≠ i.val + 1) (hw : i.val + 1 = n → j.val ≠ 0) :
    (i,j) ∉ basePairs n n 0 := by
  simp only [basePairs, mem_union, mem_matched, diagonal, rotate, ite_eq_left i.isLt]
  split_ifs <;> simp only [Option.some.injEq, Fin.ext_iff] <;> omega

end OneEdge
