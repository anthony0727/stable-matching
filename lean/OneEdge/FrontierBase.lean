module

public import OneEdge.Split
public import OneEdge.Comparison

/-!
# Joint objective: many blockers and disjoint unanimous alternatives
The upper bound does not assume uniqueness or that the inserted pair is used.
For construction, the split point a need not bisect the market.
-/

@[expose] public section

open SampledDA Finset Classical
noncomputable section
namespace OneEdge

def jointCap (n d : ℕ) := (n-1)^2 - (d+2)*(n-d-2)
def jointMax (n h d : ℕ) := min (n*n-h) (jointCap n d)
def jointFeasible (n h d : ℕ) : Prop :=
  2*d+4 ≤ n ∧ 2*n ≤ h ∧ h + n*d ≤ n*n

namespace Frontier

variable {n a : ℕ}

def gate (ha : 0 < a) (hb : a < n) : Pair n :=
  (⟨a-1, by omega⟩, ⟨a, hb⟩)

/-- All off-base pairs except those joining two winners. -/
def eligible (n a : ℕ) : Graph n :=
  univ.filter fun q => q ∉ basePairs n n 0 ∧ (a ≤ q.1.val ∨ q.2.val < a)

/-- Designated alternative edges, ranked oppositely by the two sides. -/
structure Layers (n a : ℕ) where
  edges : Graph n
  level : Fin n → Fin n → ℕ
  same : ∀ i j, (i,j) ∈ edges → (i.val < a ↔ j.val < a)
  sub : edges ⊆ eligible n a
  small : ∀ i j, (i,j) ∈ edges → level i j < n

def Coherent (D : Layers n a) (s : Fin n → Fin n) : Prop :=
  Function.Injective s ∧ (∀ i, (i,s i) ∈ D.edges) ∧
  ∀ i k, (i,s k) ∈ D.edges →
    D.level i (s i) = D.level k (s k) ∧ (D.level i (s k) = D.level i (s i) → i = k)

end Frontier
end OneEdge
