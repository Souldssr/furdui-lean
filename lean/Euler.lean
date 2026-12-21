import Convergence
import Mathlib.Algebra.BigOperators.Intervals

/-!
Euler's formula by finite rectangular truncation. All estimates are on
finite sums, including the boundary along the opposite diagonal.
-/
noncomputable section
namespace HarmonicReduction
open Filter Topology Finset

namespace EulerProof

def p := P 0
def h := A 0
def row (n i : ℕ) := p n ^ (i+2)
def z (N i : ℕ) := ∑ n ∈ range N, row n i
def E (t N : ℕ) := ∑ n ∈ range N, row n t * h n
def err (t N : ℕ) := ∑ m ∈ range N, row m t * (h N - h (N-1-m))
def cv (t : ℕ) (u v : ℕ → ℝ) := ∑ i ∈ range t, u i * v (t-1-i)

theorem hs (n : ℕ) : h (n+1) = h n + p n := by simp [h, p, A, H, P]
theorem hz : h 0 = 0 := by simp [h, A, H]
theorem hr (N : ℕ) : ∑ i ∈ range N, p i = h N := by
  induction N with
  | zero => simp [hz]
  | succ N ih => rw [sum_range_succ, ih, hs]

theorem reflect (N : ℕ) : ∑ i ∈ range N, p (N-1-i) = h N :=
  (sum_range_reflect p N).trans (hr N)

theorem diag (t n : ℕ) : cv t (row n) (row n) = (t : ℝ) * row n (t+1) := by
  unfold cv
  calc
    _ = ∑ _i ∈ range t, row n (t+1) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      unfold row
      rw [← pow_add, show i+2+(t-1-i+2) = t+1+2 by omega]
    _ = _ := by simp

theorem cv_comm (t : ℕ) (u v : ℕ → ℝ) : cv t u v = cv t v u := by
  unfold cv
  rw [← sum_range_reflect (fun i => v i * u (t-1-i)) t]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show t-1-(t-1-i) = i by omega, mul_comm]

theorem row_cv (t N : ℕ) :
    cv t (row N) (z N) = ∑ m ∈ range N, cv t (row N) (row m) := by
  simp only [cv, z, mul_sum]
  rw [sum_comm]

theorem grow (t N : ℕ) :
    cv t (z (N+1)) (z (N+1)) =
    cv t (z N) (z N) + 2 * (∑ m ∈ range N, cv t (row N) (row m)) +
      (t : ℝ) * row N (t+1) := by
  rw [← row_cv, ← diag]
  have z' (i : ℕ) : z (N+1) i = z N i + row N i := sum_range_succ _ _
  have e := cv_comm t (z N) (row N)
  simp only [cv, z', add_mul, mul_add, sum_add_distrib] at *
  linarith

theorem off (t m k : ℕ) :
    cv t (row (m+k+1)) (row m) =
      row m t * (p k - p (m+k+1)) - row (m+k+1) t * (p k + p m) := by
  induction t with
  | zero =>
    simp only [cv, range_zero, sum_empty, row, Nat.zero_add, p, P, Nat.cast_zero, add_zero,
      Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  | succ t ih =>
    have recu : cv (t+1) (row (m+k+1)) (row m) =
        row (m+k+1) 0 * row m t + p (m+k+1) * cv t (row (m+k+1)) (row m) := by
      unfold cv
      rw [sum_range_succ', mul_sum, Nat.add_sub_cancel, Nat.sub_zero, add_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [show t-(i+1) = t-1-i by omega]
      unfold row
      ring
    rw [recu, ih]
    have rel : (p m - p (m+k+1)) * (p k - p (m+k+1)) = p (m+k+1) ^ 2 := by
      simp only [p, P, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    unfold row
    linear_combination -(p m ^ (t+2)) * rel

theorem off_sum (t N : ℕ) :
    (∑ m ∈ range N, cv t (row N) (row m)) =
      (∑ m ∈ range N, row m t * (p (N-1-m) - p N)) - 2 * row N t * h N := by
  have r (m : ℕ) (hm : m ∈ range N) :
      cv t (row N) (row m) = row m t * (p (N-1-m) - p N) -
        row N t * (p (N-1-m) + p m) := by
    have := mem_range.mp hm
    simpa only [show m+(N-1-m)+1 = N by omega] using off t m (N-1-m)
  rw [sum_congr rfl r, sum_sub_distrib, ← mul_sum, sum_add_distrib, reflect, hr]
  ring

theorem err_step (t N : ℕ) :
    err t (N+1) = err t N + row N t * h (N+1) -
      ∑ m ∈ range N, row m t * (p (N-1-m) - p N) := by
  unfold err
  rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, hz, sub_zero,
    add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  have := mem_range.mp hm
  rw [show N-m = N-1-m+1 by omega, hs, hs]
  ring

theorem finite (t N : ℕ) :
    cv t (z N) (z N) = ((t : ℝ) + 2) * z N (t+1) - 2 * E t N - 2 * err t N := by
  induction N with
  | zero => simp [cv, z, E, err]
  | succ N ih =>
    have zz : z (N+1) (t+1) = z N (t+1) + row N (t+1) := sum_range_succ _ _
    have ee : E t (N+1) = E t N + row N t * h N := sum_range_succ _ _
    have rs : row N (t+1) = row N t * p N := by unfold row; ring
    rw [grow, off_sum, ih, zz, ee, err_step, hs, rs]
    ring

theorem pp (m : ℕ) : 0 ≤ p m := by unfold p P; positivity

theorem ph (m N : ℕ) (lt : m < N) :
    0 ≤ h N - h (N-1-m) ∧ h N - h (N-1-m) ≤ ((m : ℝ)+1) * p (N-1-m) := by
  let k := N-1-m
  have e : h N - h (N-1-m) = ∑ i ∈ range (m+1), p (k+i) := by
    have s := sum_range_add p k (m+1)
    rw [show k + (m+1) = N by unfold k; omega, hr, hr] at s
    change h N - h k = _
    linarith
  rw [e]
  refine ⟨sum_nonneg (fun i _ => pp _), ?_⟩
  calc
    _ ≤ ∑ _i ∈ range (m+1), p k := by
      apply sum_le_sum
      intro i _
      simp only [p, P, Nat.cast_zero, add_zero, Nat.cast_add]
      exact inv_anti₀ (by positivity) (by simp)
    _ = _ := by simp [k]

theorem edge (m k : ℕ) :
    p m * p k = p (m+k+1) * (p m + p k) := by
  simp only [p, P, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem err_est (t N : ℕ) : 0 ≤ err t N ∧ err t N ≤ 2 * (p N * h N) := by
  unfold err
  refine ⟨sum_nonneg fun i hi => mul_nonneg (pow_nonneg (pp i) _) (ph i N (mem_range.mp hi)).1, ?_⟩
  calc
    _ ≤ ∑ m ∈ range N, p N * (p m + p (N-1-m)) := by
      apply sum_le_sum
      intro m hm
      have lt := mem_range.mp hm
      have b : p m ≤ 1 := by
        simp only [p, P, Nat.cast_zero, add_zero]
        exact inv_le_one_of_one_le₀ (by simp)
      have a : row m t ≤ p m ^ 2 := by
        unfold row
        rw [pow_add]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (pp m) b)
      have u := ph m N lt
      have ep : p m ^ 2 * ((m : ℝ)+1) = p m := by
        simp only [p, P, Nat.cast_zero, add_zero]
        field_simp
      calc
        _ ≤ p m ^ 2 * (((m : ℝ)+1) * p (N-1-m)) := mul_le_mul a u.2 u.1 (sq_nonneg _)
        _ = _ := by
          rw [← mul_assoc, ep, edge, show m+(N-1-m)+1 = N by omega]
    _ = _ := by rw [← mul_sum, sum_add_distrib, hr, reflect]; ring

theorem mom (r d : ℕ) : Summable (moment r d) := by
  have aux {k : ℕ} {f : ℕ → ℝ} (u : Combo k f) : Summable (P 0 ^ (r+2) * f) := by
    induction u with
    | ofNest hn => exact nested_summable r hn
    | add _ _ h₁ h₂ => rw [mul_add]; exact h₁.add h₂
  exact aux (harmonic_power d)

def zeroProj : Projection 0 where
  L := 0
  one := rfl
  conv := mom
  weight r d := by simp

theorem err_zero (t : ℕ) : Tendsto (err t) atTop (𝓝 0) := by
  have l : Tendsto (fun n => 2 * (p n * h n)) atTop (𝓝 0) := by
    simpa [p, h] using (tend_zero zeroProj 1 0).const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
    (fun n => (err_est t n).1) (fun n => (err_est t n).2)

theorem zlim (r : ℕ) : Tendsto (fun N => z N r) atTop (𝓝 (Z r)) := by
  change Tendsto _ _ (𝓝 (eVal r 0))
  simpa only [z, row, p, moment, Pi.mul_apply, Pi.pow_apply, pow_zero, Pi.one_apply, mul_one, eVal] using
    (mom r 0).hasSum.tendsto_sum_nat

theorem elim (t : ℕ) : Tendsto (E t) atTop (𝓝 (eVal t 1)) := by
  simpa only [show E t = fun N => ∑ n ∈ range N, row n t * h n from rfl,
    row, p, h, moment, Pi.mul_apply, Pi.pow_apply, pow_one, eVal] using
    (mom t 1).hasSum.tendsto_sum_nat

theorem result (t : ℕ) :
    cv t Z Z = ((t : ℝ) + 2) * Z (t+1) - 2 * eVal t 1 := by
  have a : Tendsto (fun N => cv t (z N) (z N)) atTop (𝓝 (cv t Z Z)) := by
    exact tendsto_finsetSum _ fun i _ => (zlim i).mul (zlim (t-1-i))
  have b := (((zlim (t+1)).const_mul ((t : ℝ)+2)).sub
    ((elim t).const_mul 2)).sub ((err_zero t).const_mul 2)
  rw [mul_zero, sub_zero] at b
  exact tendsto_nhds_unique a (b.congr' (Eventually.of_forall fun N => (finite t N).symm))

end EulerProof

theorem euler_formula (k : ℕ) : EulerFormula k := by
  have b := EulerProof.result (k+2)
  have e : EulerProof.cv (k+2) Z Z = convolution k := by
    simp [EulerProof.cv, convolution]
  rw [e] at b
  simp only [EulerFormula, Z, Nat.cast_add, Nat.cast_ofNat] at *
  linarith

#print axioms euler_formula
end HarmonicReduction
