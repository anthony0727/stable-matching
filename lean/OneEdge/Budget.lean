module

public import OneEdge.Cycle

/-!
# Counting and choosing the edges of the extremal graph

The union of the two matchings is compulsory. We spend the missing-edge
budget on marked pairs first, reserving the omitted wraparound when `L = 1`.
-/

@[expose] public section

open SampledDA Finset Classical
noncomputable section
namespace OneEdge

variable {n t L : ℕ}

/-- A subset of a matching has exactly as many pairs as occupied rows. -/
private theorem card_by_rows {E : Graph n} {f : Assignment n} {S : Finset (Fin n)}
    (sub : E ⊆ matched f) (rows : ∀ i, (∃ j, (i, j) ∈ E) ↔ i ∈ S) :
    E.card = S.card := by
  refine card_bij (fun e _ => e.1) ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    exact (rows i).mp ⟨j, h⟩
  · rintro ⟨i, j⟩ h ⟨i', j'⟩ h' heq
    change i = i' at heq
    subst i'
    exact Prod.ext rfl (Option.some.inj
      ((mem_matched.mp (sub h)).symm.trans (mem_matched.mp (sub h'))))
  · intro i hi
    obtain ⟨j, hj⟩ := (rows i).mpr hi
    exact ⟨(i, j), hj, rfl⟩

private def tailRows (n t : ℕ) := univ.filter fun i : Fin n => t ≤ i.val

private theorem card_tailRows (htn : t ≤ n) : (tailRows n t).card = n - t := by
  have hp : (univ.filter fun i : Fin n => i.val < t).card = t := by
    refine Eq.trans ?_ (card_range t)
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · exact fun _ hi => mem_range.mpr (mem_filter.mp hi).2
    · exact fun _ _ _ _ he => Fin.ext he
    · intro k hk
      have hkt := mem_range.mp hk
      exact ⟨⟨k, hkt.trans_le htn⟩, mem_filter.mpr ⟨mem_univ _, hkt⟩, rfl⟩
  have h := card_filter_add_card_filter_not (s := univ) (fun i : Fin n => i.val < t)
  rw [hp, card_fin] at h
  simp only [not_lt] at h
  unfold tailRows
  omega

private theorem rotate_fixed (ht : 2 ≤ t) (i : Fin n) :
    rotate n t L i = some i ↔ t ≤ i.val := by
  unfold rotate
  split_ifs <;> simp [Fin.ext_iff] <;> omega

private theorem card_rotation (ht : 2 ≤ t) (htn : t ≤ n) (hL : L ≤ 1) :
    (matched (rotate n t L)).card + L = n := by
  let last : Fin n := ⟨t - 1, by omega⟩
  let S : Finset (Fin n) := if L = 1 then univ.erase last else univ
  have hm : (matched (rotate n t L)).card = S.card := by
    refine card_by_rows (f := rotate n t L) (Subset.refl _) ?_
    intro i
    simp only [mem_matched]
    rw [← Option.ne_none_iff_exists']
    unfold S last rotate
    split_ifs <;> simp [Fin.ext_iff] <;> omega
  rw [hm]
  unfold S
  split
  · rw [card_erase_of_mem (mem_univ _), card_fin]; omega
  · rw [card_fin]; omega

private theorem card_basePairs (ht : 2 ≤ t) (htn : t ≤ n)
    (hr : (matched (rotate n t L)).card + L = n) :
    (basePairs n t L).card + L = n + t := by
  have hd : (matched (diagonal n)).card = n := by
    refine Eq.trans ?_ (card_fin n)
    refine card_by_rows (f := diagonal n) (Subset.refl _) ?_
    simp [diagonal]
  have hi : (matched (diagonal n) ∩ matched (rotate n t L)).card = n - t := by
    refine Eq.trans ?_ (card_tailRows htn)
    refine card_by_rows (f := diagonal n) inter_subset_left ?_
    intro i
    simp [diagonal, tailRows, rotate_fixed ht]
  have hu := card_union_add_card_inter (matched (diagonal n)) (matched (rotate n t L))
  unfold basePairs
  omega

/-- The nonloser rectangle meets the two matchings in precisely one rotated
pair per row: the new edge in row zero and the unchanged pairs thereafter. -/
private theorem card_base_rect (ht : 2 ≤ t) (htn : t ≤ n) {z : Fin n} (hz : z.val = 0) :
    (basePairs n t L ∩ (insert z (tailRows n t) ×ˢ univ.erase z)).card =
      (insert z (tailRows n t)).card := by
  refine card_by_rows (f := rotate n t L) ?_ ?_
  · rintro ⟨i, j⟩ he
    rcases mem_inter.mp he with ⟨hb, hrect⟩
    rcases mem_union.mp hb with hd | hr
    · have hij : i = j := by simpa [diagonal] using hd
      subst j
      obtain ⟨hi, hnz⟩ := mem_product.mp hrect
      have htail := (mem_insert.mp hi).resolve_left (mem_erase.mp hnz).1
      exact mem_matched.mpr ((rotate_fixed ht i).mpr (mem_filter.mp htail).2)
    · exact hr
  · intro i
    constructor
    · rintro ⟨j, he⟩
      exact (mem_product.mp (mem_inter.mp he).2).1
    intro hi
    rcases mem_insert.mp hi with hi0 | hit
    · subst i
      refine ⟨⟨1, by omega⟩, ?_⟩
      simp [basePairs, rotate, Fin.ext_iff, hz, show 0 < t by omega,
        show 1 < t by omega, show 1 < n by omega]
    · have hi0 : i ≠ z := by
        have := (mem_filter.mp hit).2
        omega
      exact ⟨i, by simp [basePairs, diagonal, hit, hi0]⟩

private theorem card_marked (ht : 2 ≤ t) (htn : t ≤ n)
    (hb : (basePairs n t L).card + L = n + t) :
    (marked n t L).card = n * t + 2 + L - 3 * t := by
  let z : Fin n := ⟨0, by omega⟩
  let rows := insert z (tailRows n t)
  let R := rows ×ˢ univ.erase z
  have hm : marked n t L = (basePairs n t L ∪ R)ᶜ := by
    ext ⟨i, j⟩
    simp [marked, R, rows, tailRows, z, Fin.ext_iff]
    omega
  have hc : rows.card = n - t + 1 := by
    unfold rows
    rw [card_insert_of_notMem, card_tailRows htn]
    simp [tailRows, z, show t ≠ 0 by omega]
  have hr : R.card = (n - t + 1) * (n - 1) := by
    unfold R
    rw [card_product, hc, card_erase_of_mem (mem_univ _), card_fin]
  have hi : (basePairs n t L ∩ R).card = rows.card := card_base_rect ht htn rfl
  have hu := card_union_add_card_inter (basePairs n t L) R
  rw [hi, hc, hr, Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.sub_mul,
    Nat.one_mul, Nat.mul_comm t n] at hu
  rw [hm, card_compl, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left n htn
  omega

/-- Reserve the wraparound pair exactly when its endpoints will be single. -/
private theorem reserve_wrap (ht : 2 ≤ t) (htn : t ≤ n) (hL : L ≤ 1) :
    ∃ K : Graph n, K ⊆ marked n t L ∧ K.card = L ∧
      ∀ i j : Fin n, L = 1 → i.val + 1 = t → j.val = 0 → (i, j) ∈ K := by
  by_cases hone : L = 1
  · subst L
    let last : Fin n := ⟨t - 1, by omega⟩
    let z : Fin n := ⟨0, by omega⟩
    refine ⟨{(last, z)}, ?_, card_singleton _, ?_⟩
    · simp [marked, basePairs, diagonal, rotate, last, z, Fin.ext_iff,
        show t - 1 < t by omega, show ¬ t - 1 + 1 < t by omega, show t - 1 ≠ 0 by omega]
    · intro i j _ hi hj
      simp [last, z, Fin.ext_iff, hj]
      omega
  · have hzero : L = 0 := by omega
    exact ⟨∅, empty_subset _, hzero.symm, fun _ _ h => (hone h).elim⟩

/-- Among the `k` forbidden edges in `U`, keep all the reserved ones `K`
and as many marked ones `M` as possible. -/
private theorem choose_missing {K M U : Graph n} {k : ℕ}
    (hKM : K ⊆ M) (hMU : M ⊆ U) (hlo : K.card ≤ k) (hhi : k ≤ U.card) :
    ∃ F : Graph n, K ⊆ F ∧ F ⊆ U ∧ F.card = k ∧ (M ∩ F).card = min k M.card := by
  rcases le_total k M.card with hk | hk
  · obtain ⟨F, hKF, hFM, hc⟩ := exists_subsuperset_card_eq hKM hlo hk
    exact ⟨F, hKF, hFM.trans hMU, hc, by rw [inter_eq_right.mpr hFM, hc, min_eq_left hk]⟩
  · obtain ⟨F, hMF, hFU, hc⟩ := exists_subsuperset_card_eq hMU hk hhi
    exact ⟨F, hKM.trans hMF, hFU, hc, by rw [inter_eq_left.mpr hMF, min_eq_right hk]⟩

/-- Every feasible budget yields a graph containing both matchings and leaving
exactly `bound n h L` marked pairs forbidden. -/
theorem choose_budget {n h L : ℕ} (hn : 2 ≤ n) (hfeas : Feasible n h L) :
    ∃ (t : ℕ) (H : Graph n), 2 ≤ t ∧ t ≤ n ∧
      basePairs n t L ⊆ H ∧ GapOK t L H ∧ H.card = h ∧
      (matched (rotate n t L)).card + L = n ∧
      (marked n t L \ H).card = bound n h L := by
  obtain ⟨hL, hmin, hmax⟩ := hfeas
  let t := min n (h + L - n)
  have ht : 2 ≤ t := by omega
  have htn : t ≤ n := min_le_left _ _
  have hr := card_rotation ht htn hL
  have hb := card_basePairs ht htn hr
  have hm := card_marked ht htn hb
  obtain ⟨K, hKM, hK, hgap⟩ := reserve_wrap ht htn hL
  have hMU : marked n t L ⊆ (basePairs n t L)ᶜ := by
    intro e he
    exact mem_compl.mpr (mem_filter.mp he).2.1
  have hhi : n * n - h ≤ (basePairs n t L)ᶜ.card := by
    rw [card_compl, Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨F, hKF, hFU, hF, hMF⟩ := choose_missing hKM hMU (by omega) hhi
  refine ⟨t, Fᶜ, ht, htn, subset_compl_comm.mp hFU, ?_, ?_, hr, ?_⟩
  · intro i j hone hi hj he
    exact (mem_compl.mp he) (hKF (hgap i j hone hi hj))
  · rw [card_compl, Fintype.card_prod, Fintype.card_fin, hF]
    omega
  · rw [sdiff_eq_inter_compl, compl_compl, hMF, hm]
    rfl

end OneEdge
