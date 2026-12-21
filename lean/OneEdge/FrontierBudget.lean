module

public import OneEdge.FrontierBase

/-!
# The number of available blocker positions

The union of the diagonal and the shift meets the winner rectangle
in precisely the inserted pair. Choose the maximum set of blockers
first, then fill the allowed graph around it. This fixes both graphs
before choosing the desired score.
-/

@[expose] public section

open SampledDA Finset Classical
noncomputable section
namespace OneEdge.Frontier
open Split

variable {n a d h : ℕ}

theorem gate_used (ha : 0 < a) (hb : a < n) :
    gate ha hb ∈ matched (rotate n n 0) := by
  rw [mem_matched, rotate_adv]
  apply congrArg some
  apply Fin.ext
  have hx := adv_cases (gate ha hb).1
  have hi : (gate ha hb).1.val = a-1 := rfl
  have hj : (gate ha hb).2.val = a := rfl
  omega

theorem base_size (hn : 2 ≤ n) : (basePairs n n 0).card = 2*n := by
  have hd : Perfect (diagonal n) := fun i => ⟨i,rfl⟩
  have hr : Perfect (rotate n n 0) := fun i => ⟨_,rotate_adv i⟩
  have dis : Disjoint (matched (diagonal n)) (matched (rotate n n 0)) := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ h k
    simp only [mem_matched, diagonal, rotate_adv, Option.some.injEq] at h k
    exact adv_ne hn i (k.trans h.symm)
  rw [basePairs, card_union_of_disjoint dis, perfect_card hd, perfect_card hr, two_mul]

private def left (n a : ℕ) := univ.filter fun i : Fin n => i.val < a

private theorem left_card (hab : a < n) : (left n a).card = a := by
  suffices (left n a).card = (univ : Finset (Fin a)).card by simpa using this
  apply card_bij (fun i hi => (⟨i.val, (mem_filter.mp hi).2⟩ : Fin a))
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ he => Fin.ext (congrArg (fun x : Fin a => x.val) he)
  · intro i _
    exact ⟨⟨i.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,i.isLt⟩,rfl⟩

private theorem intersection (ha : 0 < a) (hb : a < n) :
    basePairs n n 0 ∩ (left n a ×ˢ (left n a)ᶜ) = {gate ha hb} := by
  ext ⟨i,j⟩
  rw [mem_inter, mem_product, mem_singleton]
  constructor
  · rintro ⟨hu,hi,hj⟩
    simp only [left, mem_compl, mem_filter, mem_univ, true_and] at hi hj
    simp only [basePairs, mem_union, mem_matched, diagonal, rotate_adv, Option.some.injEq] at hu
    have := adv_cases i
    simp only [gate, Prod.mk.injEq, Fin.ext_iff]
    omega
  · intro he
    have hrot := gate_used ha hb
    rw [← he] at hrot
    refine ⟨mem_union_right _ hrot, ?_⟩
    simp only [gate, Prod.mk.injEq, Fin.ext_iff] at he
    simp only [left, mem_compl, mem_filter, mem_univ, true_and]
    omega

theorem eligible_card (hn : 2*d+4 ≤ n) :
    (eligible n (d+2)).card = jointCap n d := by
  have hb : d+2 < n := by omega
  let R := left n (d+2) ×ˢ (left n (d+2))ᶜ
  have he : eligible n (d+2) = (basePairs n n 0 ∪ R)ᶜ := by
    ext ⟨i,j⟩
    simp [eligible, R, left]
    omega
  have hr : R.card = (d+2)*(n-d-2) := by
    unfold R
    rw [card_product, card_compl, left_card hb, Fintype.card_fin,
      Nat.sub_sub]
  have hu := card_union_add_card_inter (basePairs n n 0) R
  have hi : (basePairs n n 0 ∩ R).card = 1 := by
    rw [intersection (by omega) hb,card_singleton]
  rw [hi,base_size (by omega),hr] at hu
  have hsq : (n-1)^2 + 2*n = n*n + 1 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
    rw [hk, show 1+k-1 = k by omega]
    ring
  rw [he, card_compl, Fintype.card_prod, Fintype.card_fin, jointCap]
  omega

theorem choose_graph (hf : jointFeasible n h d) (D : Layers n (d+2))
    (hc : D.edges.card = n*d) :
    ∃ W H : Graph n, D.edges ⊆ W ∧ W ⊆ eligible n (d+2) ∧ W.card = jointMax n h d ∧
      basePairs n n 0 ⊆ H ∧ H.card = h ∧ Disjoint W H := by
  obtain ⟨hn,hh,hle⟩ := hf
  have hlo : D.edges.card ≤ jointMax n h d := by
    have hsize := card_le_card D.sub
    rw [eligible_card hn] at hsize
    unfold jointMax; omega
  have hhi : jointMax n h d ≤ (eligible n (d+2)).card := by
    rw [eligible_card hn]; exact min_le_right _ _
  obtain ⟨W, hw, hw', hsize⟩ := exists_subsuperset_card_eq D.sub hlo hhi
  have hsub : basePairs n n 0 ⊆ Wᶜ := by
    intro q hq
    exact mem_compl.mpr fun h => (mem_filter.mp (hw' h)).2.1 hq
  have hroom : h ≤ Wᶜ.card := by
    rw [card_compl, Fintype.card_prod, Fintype.card_fin, hsize, jointMax]
    omega
  obtain ⟨H,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq hsub
    (by rw [base_size (by omega)]; exact hh) hroom
  exact ⟨W,H,hw,hw',hsize,h₁,h₃,
    disjoint_left.mpr (fun _ hx hy => mem_compl.mp (h₂ hy) hx)⟩

end OneEdge.Frontier
