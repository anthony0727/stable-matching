module

public import OneEdge.DA

/-!
# The experiment

We use the same ranking functions before and after. Stability tests only
allowed edges, whereas `blocking` uses the full product of the two sides.
-/

@[expose] public section

open Finset SampledDA
open Classical
noncomputable section

namespace OneEdge

abbrev Profile (n : ℕ) := Market (Fin n) (Fin n)
abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Graph (n : ℕ) := Finset (Pair n)
abbrev Assignment (n : ℕ) := Fin n → Option (Fin n)

variable {n : ℕ}

/-- A full run of the proposal algorithm, including its stopping condition. -/
def Outcome (p : Profile n) (G : Graph n) (f : Assignment n) : Prop :=
  ∃ k P, Run p G k P ∧ Terminal p G P ∧ wife p P = f

def Perfect (f : Assignment n) : Prop := ∀ i, ∃ j, f i = some j

def UniqueStable (p : Profile n) (G : Graph n) (f : Assignment n) : Prop :=
  StableOn p G f ∧ ∀ g, StableOn p G g → g = f

def bound (n h L : ℕ) : ℕ :=
  let t := min n (h + L - n)
  min (n * n - h) (n * t + 2 + L - 3 * t)

def Feasible (n h L : ℕ) : Prop :=
  L ≤ 1 ∧ n + 2 ≤ h + L ∧ h + L ≤ n * n

variable {p : Profile n} {G : Graph n} {f g : Assignment n}

theorem Outcome.stable (hf : Outcome p G f) : StableOn p G f := by
  obtain ⟨_, _, hr, ht, rfl⟩ := hf
  exact ⟨fun _ _ => wife_mem hr.inv, fun _ _ _ => wife_injective,
    fun _ h => no_blocking_in_sample hr.inv ht h⟩

theorem Outcome.optimal (hf : Outcome p G f) (hg : StableOn p G g)
    {i j : Fin n} (hj : g i = some j) :
    ∃ k, f i = some k ∧ p.mrank i k ≤ p.mrank i j := by
  obtain ⟨_, _, hr, ht, rfl⟩ := hf
  exact S03_proof _ _ p G _ _ g hr ht hg i j hj

theorem outcome_exists (p : Profile n) (G : Graph n) : ∃ f, Outcome p G f := by
  obtain ⟨k, P, _, hr, ht⟩ := exists_run_terminal p G
  exact ⟨_, k, P, hr, ht, rfl⟩

theorem UniqueStable.outcome (hf : UniqueStable p G f) : Outcome p G f := by
  obtain ⟨g, hg⟩ := outcome_exists p G
  exact hf.2 g hg.stable ▸ hg

@[simp] theorem mem_matched {q : Pair n} : q ∈ matched f ↔ f q.1 = some q.2 := by
  simp [matched]

@[simp] theorem mem_blocking {q : Pair n} : q ∈ blocking p f ↔ Blocks p f q := by
  simp [blocking]

end OneEdge
