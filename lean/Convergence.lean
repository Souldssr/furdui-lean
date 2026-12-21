import Weights

/-! Elementary summability for every strict multiple zeta series in this proof. -/

noncomputable section
namespace HarmonicReduction
open Finset

private theorem pp (n : ℕ) : 0 ≤ P 0 n := by
  unfold P
  positivity

private theorem pp1 (n : ℕ) : P 0 n ≤ 1 := by
  simp only [P, Nat.cast_zero, add_zero]
  exact inv_le_one_of_one_le₀ (by simp)

private theorem ppdiff (n : ℕ) : P 0 n ^ 2 ≤ 2 * (P 0 n - P 0 (n+1)) := by
  simp only [P, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem npos {d : ℕ} {f : ℕ → ℝ} (h : Nested d f) (n : ℕ) :
    0 ≤ f n := by
  induction h generalizing n with
  | empty => simp
  | step k _ ih =>
    exact sum_nonneg fun i _ => mul_nonneg (pow_nonneg (pp i) _) (ih i)

private theorem budget {d : ℕ} {f : ℕ → ℝ} (h : Nested d f) :
    ∃ b : ℝ, ∀ N : ℕ, ∑ n ∈ range N, P 0 n ^ 2 * f n ≤ b := by
  induction h with
  | empty =>
    refine ⟨2, fun N => ?_⟩
    simp only [Pi.one_apply, mul_one]
    calc
      _ ≤ ∑ n ∈ range N, 2 * (P 0 n - P 0 (n+1)) :=
        sum_le_sum (fun n _ => ppdiff n)
      _ ≤ 2 := by
        rw [← mul_sum, sum_range_sub']
        linarith [pp1 0, pp N]
  | @step d f k h ih =>
    obtain ⟨b,hb⟩ := ih
    let g := nest (k+1) f
    have hg := Nested.step k h
    let u := fun n => P 0 n * g n
    have diff (n : ℕ) :
        P 0 n ^ 2 * g n ≤ 2 * ((u n - u (n+1)) + P 0 n ^ 2 * f n) := by
      have e : g (n+1) = g n + P 0 n ^ (k+1) * f n := sum_range_succ _ _
      have a : P 0 (n+1) ≤ P 0 n := by nlinarith [ppdiff n, sq_nonneg (P 0 n)]
      have c : P 0 n ^ (k+1) ≤ P 0 n := by
        rw [pow_succ]
        exact mul_le_of_le_one_left (pp n) (pow_le_one₀ (pp n) (pp1 n))
      have m := mul_le_mul_of_nonneg_right
        (mul_le_mul a c (pow_nonneg (pp n) _) (pp n)) (npos h n)
      have z : 0 ≤ g n := npos hg n
      have t := mul_le_mul_of_nonneg_right (ppdiff n) z
      unfold u
      rw [e]
      linarith
    refine ⟨2 * (u 0 + b), fun N => ?_⟩
    calc
      _ ≤ ∑ n ∈ range N, 2 * ((u n - u (n+1)) + P 0 n ^ 2 * f n) :=
        sum_le_sum (fun n _ => diff n)
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, sum_range_sub']
        have : 0 ≤ u N := mul_nonneg (pp N) (npos hg N)
        linarith [hb N]

theorem nested_summable {d : ℕ} {f : ℕ → ℝ} (r : ℕ) (h : Nested d f) :
    Summable (P 0 ^ (r+2) * f) := by
  obtain ⟨b,hb⟩ := budget h
  refine summable_of_sum_range_le (c := b) (fun n =>
    mul_nonneg (pow_nonneg (pp n) _) (npos h n)) ?_
  intro N
  refine le_trans (sum_le_sum ?_) (hb N)
  intro i _
  simp only [Pi.mul_apply, Pi.pow_apply, pow_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (pp i) (pp1 i))) (npos h i)

#print axioms nested_summable
end HarmonicReduction
