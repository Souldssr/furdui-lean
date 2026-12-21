import Euler
import Small

/-! Direct evaluation of the two small Euler sums. At weight 4 we
compare a square with a triangular truncation of the same double sum. -/

noncomputable section
namespace HarmonicReduction
open Filter Topology Finset
namespace EulerProof

def triangle (N : ℕ) := ∑ m ∈ range N, row m 0 * z (N-1-m) 0

theorem tri_step (N : ℕ) : triangle (N+1) = triangle N +
    ∑ m ∈ range N, row m 0 * row (N-1-m) 0 := by
  unfold triangle
  rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
    show z 0 0 = 0 by simp [z], mul_zero, add_zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have := mem_range.mp hm
  rw [show N-m = N-1-m+1 by omega, ← mul_add]
  unfold z
  rw [sum_range_succ]

theorem pair (m k : ℕ) :
    row m 0 * row k 0 = row (m+k+1) 0 * (row m 0 + row k 0) +
      2 * row (m+k+1) 1 * (p m + p k) := by
  unfold row
  rw [show 0+2 = 2 by rfl, ← mul_pow, edge]
  linear_combination 2 * p (m+k+1)^2 * edge m k

theorem tri_inc (N : ℕ) :
    (∑ m ∈ range N, row m 0 * row (N-1-m) 0) =
      2 * row N 0 * z N 0 + 4 * row N 1 * h N := by
  have r (m : ℕ) (hm : m ∈ range N) :
      row m 0 * row (N-1-m) 0 = row N 0 * (row m 0 + row (N-1-m) 0) +
        2 * row N 1 * (p m + p (N-1-m)) := by
    have := mem_range.mp hm
    simpa only [show m+(N-1-m)+1 = N by omega] using pair m (N-1-m)
  rw [sum_congr rfl r, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_add_distrib, sum_add_distrib, hr, reflect, sum_range_reflect (fun i => row i 0) N]
  unfold z
  ring

theorem tri_eq (N : ℕ) :
    z N 0 ^ 2 - triangle N = z N 2 - 4 * E 1 N := by
  induction N with
  | zero => simp [z, triangle, E]
  | succ N ih =>
    have zz (i : ℕ) : z (N+1) i = z N i + row N i := sum_range_succ _ _
    have ee : E 1 (N+1) = E 1 N + row N 1 * h N := sum_range_succ _ _
    have rr : row N 2 = row N 0 ^ 2 := by unfold row; ring
    rw [tri_step, tri_inc, zz, zz, ee, rr]
    linear_combination ih

theorem bound (n N : ℕ) (hn : n ≤ N) :
    0 ≤ z N 0 - z n 0 ∧ z N 0 - z n 0 ≤ h N - h n := by
  induction N, hn using Nat.le_induction with
  | base => simp
  | succ N _ ih =>
    have b : p N ≤ 1 := by
      simp only [p, P, Nat.cast_zero, add_zero]
      exact inv_le_one_of_one_le₀ (by simp)
    have zz : z (N+1) 0 = z N 0 + p N ^ 2 := sum_range_succ _ _
    rw [zz, hs]
    constructor <;> linarith [sq_nonneg (p N), mul_le_of_le_one_left (pp N) b, sq (p N)]

theorem tri_est (N : ℕ) : 0 ≤ z N 2 - 4 * E 1 N ∧ z N 2 - 4 * E 1 N ≤ err 0 N := by
  have id : z N 0 ^ 2 - triangle N =
      ∑ m ∈ range N, row m 0 * (z N 0 - z (N-1-m) 0) := by
    simp only [sq, triangle, mul_sub, sum_sub_distrib, ← sum_mul]
    rfl
  rw [← tri_eq, id]
  constructor
  · apply sum_nonneg
    intro m _
    exact mul_nonneg (sq_nonneg _) (bound (N-1-m) N (by omega)).1
  · apply sum_le_sum
    intro m _
    exact mul_le_mul_of_nonneg_left (bound (N-1-m) N (by omega)).2 (sq_nonneg _)

end EulerProof
open EulerProof

theorem euler_small : EulerSmall where
  three := by
    have t := result 0
    norm_num [cv] at t
    linarith
  four := by
    have t := (zlim 2).sub ((elim 1).const_mul 4)
    have e : Tendsto (fun N => z N 2 - 4 * E 1 N) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (err_zero 0) (fun n => (tri_est n).1) (fun n => (tri_est n).2)
    linarith [tendsto_nhds_unique t e]

#print axioms euler_small
end HarmonicReduction
