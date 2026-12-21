module

public import OneEdge.Counting
public import OneEdge.Budget
public import OneEdge.Forcing

/-!
# Sharpness after a single insertion

A score is the number of blockers *in the full market* of the later
proposal run. The parameter h counts the edges in the enlarged graph,
and L counts the lost matches. No uniqueness or use of the new edge
is assumed in the upper bound.
-/

@[expose] public section

open SampledDA Finset Classical
noncomputable section
namespace OneEdge

variable {n h L b : ℕ}

/-- Scores obtained by running deferred acceptance twice, with nothing
changed except the admission of the sole full-market blocker. -/
def scores (n h L : ℕ) : Set ℕ :=
  {b | ∃ (p : Profile n) (G : Graph n) (e : Pair n) (f g : Assignment n),
    Repair p G e f g ∧ (insert e G).card = h ∧
    (matched g).card + L = n ∧ (blocking p g).card = b}

/-- The same experiment, now requiring *each* graph to have just one
stable matching, even among partial matchings. -/
def uniqueScores (n h L : ℕ) : Set ℕ :=
  {b | ∃ (p : Profile n) (G : Graph n) (e : Pair n) (f g : Assignment n),
    Repair p G e f g ∧ (insert e G).card = h ∧
    (matched g).card + L = n ∧ (blocking p g).card = b ∧
    UniqueStable p G f ∧ UniqueStable p (insert e G) g}

theorem unique_subset : uniqueScores n h L ⊆ scores n h L := by
  rintro _ ⟨p,G,e,f,g,r,hh,hL,hb,_⟩
  exact ⟨p,G,e,f,g,r,hh,hL,hb⟩

/-- Every actual pair of runs is covered, taking L to be the deficit of
the second matching. In particular the loss can never exceed one. -/
theorem Repair.measured {p : Profile n} {G : Graph n} {e : Pair n} {f g : Assignment n}
    (r : Repair p G e f g) (hn : 2 ≤ n) :
    let lost := n - (matched g).card
    Feasible n (insert e G).card lost ∧
    (blocking p g).card ≤ bound n (insert e G).card lost := by
  have hc : (matched g).card ≤ n := by
    simpa [card_image_of_injOn (row_inj g)] using card_le_univ ((matched g).image Prod.fst)
  exact r.upper hn (Nat.add_sub_of_le hc)

theorem score_le (hn : 2 ≤ n) (hb : b ∈ scores n h L) :
    Feasible n h L ∧ b ≤ bound n h L := by
  obtain ⟨_,_,_,_,_,r,rfl,hl,rfl⟩ := hb
  exact r.upper hn hl

/-- Construct one market, with strict full rankings and no choice between
stable outcomes, attaining the formula at the requested budget. -/
theorem attain (hn : 2 ≤ n) (hf : Feasible n h L) :
    bound n h L ∈ uniqueScores n h L := by
  obtain ⟨t,H,ht,htn,hbase,hgap,hH,hmatch,hcount⟩ := choose_budget hn hf
  obtain ⟨p,e,he,hu,hv,hb,hc⟩ := force_cycle ht htn hf.1 hbase hgap
  refine ⟨p,H.erase e,e,diagonal n,rotate n t L,?_⟩
  have after : UniqueStable p (insert e (H.erase e)) (rotate n t L) := by
    rwa [insert_erase he]
  exact ⟨⟨hu.outcome,after.outcome,fun i => ⟨i,rfl⟩,hb⟩,
    by rwa [insert_erase he], hmatch, by rw [hc,hcount], hu, after⟩

/-- No missing admissible triples and no spurious ones. -/
theorem feasible_iff (hn : 2 ≤ n) : (scores n h L).Nonempty ↔ Feasible n h L := by
  constructor
  · rintro ⟨_,hb⟩
    exact (score_le hn hb).1
  · exact fun hf => ⟨_,unique_subset (attain hn hf)⟩

/-- Theorem 1, fixed budget: both maxima are exact. -/
theorem sharp (hn : 2 ≤ n) (hf : Feasible n h L) :
    IsGreatest (scores n h L) (bound n h L) ∧
    IsGreatest (uniqueScores n h L) (bound n h L) :=
  ⟨⟨unique_subset (attain hn hf), fun _ hb => (score_le hn hb).2⟩,
   ⟨attain hn hf, fun _ hb => (score_le hn (unique_subset hb)).2⟩⟩

/-- Maximum over all eligible graph sizes for the specified loss. -/
def peak (n L : ℕ) : ℕ := (n-1)*(n-2) + L

private theorem peak_identity (hn : 2 ≤ n) (L : ℕ) :
    peak n L + 3*n = n*n + 2 + L := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold peak
  rw [show 2+k-1 = k+1 by omega, show 2+k-2 = k by omega]
  ring

theorem bound_le_peak (hn : 2 ≤ n) (hf : Feasible n h L) :
    bound n h L ≤ peak n L := by
  let t := min n (h + L - n)
  have ht : t ≤ n := min_le_left _ _
  have hid := peak_identity hn L
  obtain ⟨hl,hlo,hhi⟩ := hf
  change min (n*n-h) (n*t+2+L-3*t) ≤ peak n L
  by_cases he : n = 2
  · subst n; omega
  have hn3 : 3 ≤ n := by omega
  have hmono : n*t + 3*n ≤ n*n + 3*t := by
    have ha := Nat.mul_le_mul_left (n-3) ht
    rw [Nat.sub_mul, Nat.sub_mul] at ha
    have := Nat.mul_le_mul_right t hn3
    have := Nat.mul_le_mul_right n hn3
    omega
  omega

theorem peak_budget (hn : 2 ≤ n) (hl : L ≤ 1) :
    Feasible n (2*n-L) L ∧ bound n (2*n-L) L = peak n L := by
  have hid := peak_identity hn L
  have hsq : 2*n ≤ n*n := Nat.mul_le_mul_right n hn
  constructor
  · unfold Feasible; omega
  · have ht : min n (2*n-L+L-n) = n := by omega
    simp only [bound, ht]
    omega

/-- Theorem 1, varying budget: the peak is already realized at 2n − L. -/
theorem sharp_overall (hn : 2 ≤ n) (hl : L ≤ 1) :
    IsGreatest {b | ∃ h, b ∈ scores n h L} (peak n L) ∧
    peak n L ∈ uniqueScores n (2*n-L) L := by
  obtain ⟨hf,he⟩ := peak_budget hn hl
  have hw := attain hn hf
  rw [he] at hw
  refine ⟨⟨⟨_,unique_subset hw⟩,?_⟩,hw⟩
  rintro _ ⟨h,hb⟩
  obtain ⟨hfeas,hbound⟩ := score_le hn hb
  exact hbound.trans (bound_le_peak hn hfeas)

end OneEdge
