module

public import OneEdge.Model

/-!
# Extremal construction

Use the diagonal before insertion; rotate the first t indices after
insertion, omitting the wraparound if one match is lost.
-/

@[expose] public section
open Finset SampledDA Classical
noncomputable section
namespace OneEdge

variable {n : ℕ}

def diagonal (n : ℕ) : Assignment n := fun i => some i

def rotate (n t L : ℕ) : Assignment n := fun i =>
  if i.val < t then
    if i.val + 1 < t then
      if hi : i.val + 1 < n then some ⟨i.val+1, hi⟩ else none
    else if L = 0 then some ⟨0, Nat.zero_lt_of_lt i.isLt⟩ else none
  else some i

def basePairs (n t L : ℕ) : Graph n :=
  matched (diagonal n) ∪ matched (rotate n t L)

/-- Outside the two matchings, these are precisely the pairs incident to a loser. -/
def marked (n t L : ℕ) : Graph n :=
  univ.filter fun e => e ∉ basePairs n t L ∧
    ((0 < e.1.val ∧ e.1.val < t) ∨ e.2.val = 0)

def GapOK (t L : ℕ) (H : Graph n) : Prop :=
  ∀ i j : Fin n, L = 1 → i.val + 1 = t → j.val = 0 → (i, j) ∉ H

end OneEdge
