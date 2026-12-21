module

public import OneEdge.Model

/-!
# From the counts to the sharp numerical bound

All subtraction in the formula takes place in the naturals. We move
the subtrahends to the other side in the proof, including when n = 2.
-/

@[expose] public section
namespace OneEdge

/-- Bounding the nonloser rectangle from below. -/
private theorem rectangle {x y n q : ℕ} (hx : q + 1 ≤ x) (hy : q + 1 ≤ y)
    (hs : n + q ≤ x + y) : x + y + q * n ≤ x*y + 1 + 2*q := by
  have hm : (q+1) * (x+y) ≤ x*y + (q+1)*(q+1) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hy
    nlinarith [Nat.zero_le (a*b)]
  nlinarith only [hm, Nat.mul_le_mul_left q hs]

private theorem with_budget {n q h L b : ℕ}
    (hn : 2 ≤ n) (hmin : n + 2 ≤ h + L)
    (hbudget : n + n ≤ h + L + q)
    (hlim : b + h ≤ n * n)
    (hb : b + 3*n + q*n ≤ n*n + 2 + L + 3*q) :
    b ≤ bound n h L := by
  unfold bound
  dsimp only
  refine le_min (by omega) ?_
  let t := min n (h + L - n)
  change b ≤ n*t + 2 + L - 3*t
  have ht : n ≤ t + q := by unfold t; omega
  by_cases hn2 : n = 2
  · subst n
    have ht2 : t ≤ 2 := min_le_left _ _
    omega
  have hn3 : 3 ≤ n := by omega
  have mono : n*n + 3*(t+q) ≤ n*(t+q) + 3*n := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le ht
    rw [ha]
    nlinarith only [Nat.mul_le_mul_right a hn3]
  apply Nat.le_sub_of_add_le
  nlinarith only [mono,hb]

/-- q = common edges, v = later matches, x and y = nonlosers on each
side, j and d = old and new matches inside the nonloser rectangle. -/
theorem count_bound {n h L b q v x y j d : ℕ}
    (hn : 2 ≤ n) (hloss : v + L = n)
    (hlim : b + h ≤ n*n) (hfull : h = n*n → v = n)
    (hu : n + v ≤ h + q) (hold : n + j = x + y)
    (hnew : x + y ≤ v + d) (hc : q ≤ j) (hd : d ≤ q + 1)
    (hb : b + n + v + x*y ≤ n*n + j + d)
    (hm : (q+1 ≤ x ∧ q+1 ≤ y ∧ q+2 ≤ n) ∨
      (x ≤ q ∧ y ≤ n ∧ d ≤ q ∧ 1 ≤ q ∧ q < n ∧ n + v + 1 ≤ h + q)) :
    Feasible n h L ∧ b ≤ bound n h L := by
  have hf : Feasible n h L := by
    unfold Feasible
    rcases hm with ⟨_,_,_⟩ | ⟨_,_,_,_,_,_⟩ <;> omega
  refine ⟨hf, ?_⟩
  rcases hm with ⟨hx,hy,_⟩ | ⟨hx,hy,hd',hq,_,hbud⟩
  · have ha := rectangle hx hy (show n+q ≤ x+y by omega)
    exact with_budget (q := q) hn hf.2.1 (by omega) hlim (by omega)
  · -- An unused edge takes up one additional slot in the budget.
    have ex : x = q := by omega
    have ey : y = n := by omega
    rw [ex,ey] at hb
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hq
    rw [hk, add_mul, one_mul] at hb
    exact with_budget (q := k) hn hf.2.1 (by omega) hlim (by omega)

end OneEdge
