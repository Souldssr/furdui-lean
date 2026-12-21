import Obstruction
import Mathlib.Tactic.LinearCombination

/-!
Strict nested finite sums are built from the inside out. Expanding a power
of H by multiplying by H once gives the two strict orderings and a tie.
No assumption about powers of H appears in the final theorem.
-/

noncomputable section
open Finset
namespace HarmonicReduction

def nest (k : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, P 0 i ^ k * f i

/-- A strict multiple harmonic sum on indices strictly below n+1.
The indices are one-based in the denominators. -/
inductive Nested : ℕ → (ℕ → ℝ) → Prop
  | empty : Nested 0 1
  | step {d f} (k : ℕ) : Nested d f → Nested (d+(k+1)) (nest (k+1) f)

inductive Combo : ℕ → (ℕ → ℝ) → Prop
  | ofNest {d f} : Nested d f → Combo d f
  | add {d f g} : Combo d f → Combo d g → Combo d (f+g)

theorem nest_combo {d : ℕ} {f : ℕ → ℝ} (k : ℕ) (hf : Combo d f) :
    Combo (d+(k+1)) (nest (k+1) f) := by
  induction hf with
  | ofNest ht => exact .ofNest (.step k ht)
  | @add f g _ _ ih ig =>
    have e : nest (k+1) (f+g) = nest (k+1) f + nest (k+1) g := by
      ext n
      simp [nest, mul_add, sum_add_distrib]
    rw [e]
    exact .add ih ig

private theorem A_step (n : ℕ) : A 0 (n+1) = A 0 n + P 0 n := by
  simp [A, P, H]

private theorem nest_step (n k : ℕ) (f : ℕ → ℝ) :
    nest k f (n+1) = nest k f n + P 0 n ^ k * f n :=
  sum_range_succ _ _

theorem harmonic_one : A 0 = nest 1 1 := by
  ext n
  induction n with
  | zero => simp [nest, A, H]
  | succ n ih => rw [A_step, nest_step, ih]; simp

private theorem stuffle (k : ℕ) (f : ℕ → ℝ) :
    A 0 * nest k f = nest 1 (nest k f) + nest k (A 0 * f) + nest (k+1) f := by
  ext n
  simp only [Pi.mul_apply, Pi.add_apply]
  induction n with
  | zero => simp [nest]
  | succ n ih =>
    rw [A_step, nest_step, nest_step, nest_step, nest_step]
    simp only [Pi.mul_apply, pow_succ]
    linear_combination ih

theorem mul_nested {d : ℕ} {f : ℕ → ℝ} (hf : Nested d f) :
    Combo (d+1) (A 0 * f) := by
  induction hf with
  | empty =>
    rw [mul_one, harmonic_one]
    exact .ofNest (.step 0 .empty)
  | @step d f k hf ih =>
    rw [stuffle]
    apply Combo.add
    · apply Combo.add
      · exact .ofNest (.step 0 (.step k hf))
      · rw [show d+(k+1)+1 = d+1+(k+1) by omega]
        exact nest_combo k ih
    · rw [show d+(k+1)+1 = d+(k+1+1) by omega]
      exact .ofNest (.step (k+1) hf)

theorem mul_combo {d : ℕ} {f : ℕ → ℝ} (hf : Combo d f) :
    Combo (d+1) (A 0 * f) := by
  induction hf with
  | ofNest ht => exact mul_nested ht
  | add _ _ ih ig => rw [mul_add]; exact .add ih ig

theorem harmonic_power (d : ℕ) : Combo d (A 0 ^ d) := by
  induction d with
  | zero => rw [pow_zero]; exact .ofNest .empty
  | succ d ih => rw [pow_succ']; exact mul_combo ih

/-- A weak form of the external MZV weight theorem, stated for the
strict nested sums above. The outside exponent is at least 2. -/
structure MZVGrading (w : ℕ) where
  L : ℝ →ₗ[ℚ] ℝ
  one : L 1 = 0
  converges {d : ℕ} {f : ℕ → ℝ} (r : ℕ) (h : Nested d f) :
    Summable (P 0 ^ (r+2) * f)
  homogeneous {d : ℕ} {f : ℕ → ℝ} (r : ℕ) (h : Nested d f) :
    L (∑' n, (P 0 ^ (r+2) * f) n) =
      if r+d+2 = w then (∑' n, (P 0 ^ (r+2) * f) n) else 0

theorem combo_weight {w d : ℕ} (gr : MZVGrading w) {f : ℕ → ℝ}
    (r : ℕ) (hf : Combo d f) :
    Summable (P 0 ^ (r+2) * f) ∧
    gr.L (∑' n, (P 0 ^ (r+2) * f) n) =
      if r+d+2 = w then (∑' n, (P 0 ^ (r+2) * f) n) else 0 := by
  induction hf with
  | ofNest hn => exact ⟨gr.converges r hn, gr.homogeneous r hn⟩
  | @add f g _ _ ih ig =>
    rw [mul_add]
    refine ⟨ih.1.add ig.1, ?_⟩
    simp only [Pi.add_apply, ih.1.tsum_add ig.1, map_add, ih.2, ig.2]
    split <;> simp

def MZVGrading.toProjection {w : ℕ} (gr : MZVGrading w) : Projection w where
  L := gr.L
  one := gr.one
  conv r d := (combo_weight gr r (harmonic_power d)).1
  weight r d := (combo_weight gr r (harmonic_power d)).2

theorem furdui_large (D : OddValues) (grading : ∀ w : ℕ, 5 ≤ w → MZVGrading w)
    (euler : ∀ k, EulerFormula k) (q : ℕ) (hq : 3 ≤ q) :
    ∃ x : ℝ, Sums (productTerm q) x ∧ x ∉ Single := by
  obtain ⟨k,rfl⟩ : ∃ k, q = k+3 := ⟨q-3, by omega⟩
  exact all_large D k (grading (k+5) (by omega)).toProjection (euler k)

#print axioms harmonic_power
#print axioms furdui_large
end HarmonicReduction
