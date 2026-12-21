import Reduction
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Interpretation of the certificate on the actual real sequences. -/
noncomputable section

open Filter Topology Finset
namespace HarmonicReduction

def H : ℕ → ℚ
  | 0 => 0
  | n+1 => H n + ((n+1 : ℕ) : ℚ)⁻¹

def P (i n : ℕ) : ℝ := ((n : ℝ) + (i : ℝ) + 1)⁻¹
def A (i n : ℕ) : ℝ := (H (n+i) : ℝ)

def realSystem : System (ℕ → ℝ) where
  p := P
  h := A
  step i := by
    funext n
    simp [P, A, H]
  apart i k := by
    funext n
    simp [P]
    field_simp
    ring

/-- Real summand with the first term at n=0. -/
def productTerm (q n : ℕ) : ℝ :=
  ∏ i ∈ range (q+1), (H (n+i+1) : ℝ) / ((n : ℝ)+i+1)

theorem system_product (q : ℕ) : summand realSystem q = productTerm q := by
  have aux (a k n : ℕ) :
      poles realSystem a k n * word realSystem (run a (k+1)) n =
      ∏ i ∈ range (k+1), P (a+i) n * A (a+i+1) n := by
    induction k generalizing a with
    | zero => simp [poles, word, run, realSystem]
    | succ k ih =>
      have eq : (∏ i ∈ range (k+1), P (a+(i+1)) n * A (a+(i+1)+1) n) =
          ∏ i ∈ range (k+1), P (a+1+i) n * A (a+1+i+1) n := by
        apply prod_congr rfl
        intro i _
        rw [show a+(i+1) = a+1+i by omega]
      rw [prod_range_succ', eq, ← ih (a+1), poles, run, word]
      simp only [realSystem, Pi.mul_apply, Nat.add_zero]
      ring
  funext n
  change poles realSystem 0 q n * word realSystem (run 0 (q+1)) n = _
  rw [aux, productTerm]
  apply prod_congr rfl
  intro i _
  simp [A, P, div_eq_mul_inv, mul_comm, Nat.add_assoc]

theorem fact_val (q n : ℕ) : fact (ℕ → ℝ) q n = (q.factorial : ℝ) := by
  induction q with
  | zero => simp [fact]
  | succ q ih => simp [fact, Nat.factorial_succ, ih]

def Sums (f : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun N => ∑ n ∈ range N, f n) atTop (𝓝 x)

def moment (r d : ℕ) : ℕ → ℝ := P 0 ^ (r+2) * A 0 ^ d
def eVal (r d : ℕ) : ℝ := ∑' n, moment r d n

/-- Only the action on power sums is needed. No S_q occurs here. -/
structure Projection (w : ℕ) where
  L : ℝ →ₗ[ℚ] ℝ
  one : L 1 = 0
  conv (r d : ℕ) : Summable (moment r d)
  weight (r d : ℕ) :
    L (eVal r d) = if r+d+2 = w then eVal r d else 0

variable {w : ℕ} (pr : Projection w)

def Within (U : Submodule ℚ ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ x, Sums f x ∧ x ∈ U

variable {U : Submodule ℚ ℝ}

private theorem rational_mem (one : (1 : ℝ) ∈ U) (c : ℚ) : (c : ℝ) ∈ U := by
  simpa [Rat.smul_def] using U.smul_mem c one

private theorem cancel_within {f : ℕ → ℝ} (k : ℕ)
    (t : Within U ((↑(k+1) : ℕ → ℝ) * f)) : Within U f := by
  obtain ⟨x,hx,he⟩ := t
  refine ⟨x / ((k+1 : ℕ) : ℝ), ?_, ?_⟩
  · unfold Sums at *
    have hn : (↑k + 1 : ℝ) ≠ 0 := by positivity
    simpa [Pi.mul_apply, ← Finset.mul_sum, mul_div_cancel_left₀ _ hn] using
      (hx.div_const ((k+1 : ℕ) : ℝ))
  · simpa [Rat.smul_def, div_eq_mul_inv, mul_comm] using
      U.smul_mem (((k+1 : ℕ) : ℚ)⁻¹) he

include pr in
theorem tend_zero (a b : ℕ) :
    Tendsto (fun n => P 0 n * (A 0 n ^ a * A 1 n ^ b)) atTop (𝓝 0) := by
  have aux (r d : ℕ) :
      Tendsto (fun n => P 0 n ^ (r+1) * A 0 n ^ d) atTop (𝓝 0) := by
    have t := (pr.conv (2*r) (d*2)).tendsto_atTop_zero
    have sq : (fun n => P 0 n ^ (r+1) * A 0 n ^ d) ^ 2 =
        moment (2*r) (d*2) := by
      funext n
      simp only [moment, Pi.pow_apply, Pi.mul_apply, mul_pow, ← pow_mul,
        show (r+1)*2 = 2*r+2 by omega]
    rw [← sq] at t
    have u := (Real.continuous_sqrt.tendsto 0).comp t
    simp only [Function.comp_def, Pi.pow_apply, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at u
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr u
  have gen (r : ℕ) : Tendsto (fun n => P 0 n ^ (r+1) * A 0 n ^ a * A 1 n ^ b)
      atTop (𝓝 0) := by
    induction b generalizing r a with
    | zero => simpa using aux r a
    | succ b ih =>
      have u := (ih (a+1) r).add (ih a (r+1))
      rw [zero_add] at u
      apply u.congr'
      filter_upwards with n
      have e : A 1 n = A 0 n + P 0 n := congrFun (realSystem.step 0) n
      rw [pow_succ (A 0 n) a, pow_succ (A 1 n) b, pow_succ (P 0 n) (r+1), e]
      ring
  simpa only [Nat.zero_add, pow_one, mul_assoc] using gen 0

include pr in
private theorem shift_within (one : (1 : ℝ) ∈ U) (j a b : ℕ) :
    Within U (P j * (A j ^ a * A (j+1) ^ b) -
      P 0 * (A 0 ^ a * A 1 ^ b)) := by
  let f := fun n => P 0 n * (A 0 n ^ a * A 1 n ^ b)
  let g := fun n => ∑ i ∈ range j, f (n+i)
  have lim : Tendsto g atTop (𝓝 0) := by
    unfold g
    induction j with
    | zero => simp
    | succ j ih =>
      have t : Tendsto (fun n => f (n+j)) atTop (𝓝 0) :=
        (tend_zero pr a b).comp (tendsto_add_atTop_nat j)
      simpa only [sum_range_succ, add_zero] using ih.add t
  refine ⟨-∑ i ∈ range j, f i, ?_, ?_⟩
  · unfold Sums
    have t := lim.sub_const (∑ i ∈ range j, f i)
    rw [zero_sub] at t
    apply t.congr'
    filter_upwards with N
    have e := sum_range_add f j N
    have h := sum_range_add f N j
    rw [Nat.add_comm j N] at e
    rw [e] at h
    have fshift (n : ℕ) :
        P j n * (A j n ^ a * A (j+1) n ^ b) = f (j+n) := by
      simp [f, A, P, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, add_comm (j : ℝ) (n : ℝ)]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, fshift, sum_sub_distrib]
    change g N - _ = _ - ∑ n ∈ range N, f n
    unfold g
    linarith
  · apply U.neg_mem
    apply U.sum_mem
    intro n _
    simpa [f, P, A] using rational_mem one
      (((n+1 : ℕ) : ℚ)⁻¹ * (H n ^ a * H (n+1) ^ b))

include pr in
/-- A low certificate evaluates inside *any* rational subspace containing
1 and the indicated moments. The projection is only used for convergence. -/
theorem low_within {b : ℕ} {f : ℕ → ℝ} (t : Low realSystem b f)
    (one : (1 : ℝ) ∈ U)
    (moments : ∀ r d, r+d+2 ≤ b → eVal r d ∈ U) : Within U f := by
  induction t with
  | zero => exact ⟨0, by simp [Sums], U.zero_mem⟩
  | add _ _ ih il =>
    obtain ⟨x,hx,ex⟩ := ih moments
    obtain ⟨y,hy,ey⟩ := il moments
    refine ⟨x+y, ?_, U.add_mem ex ey⟩
    simpa only [Sums, Pi.add_apply, sum_add_distrib] using Tendsto.add hx hy
  | sub _ _ ih il =>
    obtain ⟨x,hx,ex⟩ := ih moments
    obtain ⟨y,hy,ey⟩ := il moments
    refine ⟨x-y, ?_, U.sub_mem ex ey⟩
    simpa only [Sums, Pi.sub_apply, sum_sub_distrib] using Tendsto.sub hx hy
  | mono _ le ih => exact ih fun r d h => moments r d (h.trans le)
  | cancel k _ ih => exact cancel_within k (ih moments)
  | euler r d he =>
    exact ⟨eVal r d, (pr.conv r d).hasSum.tendsto_sum_nat, moments r d he⟩
  | shift j a b => exact shift_within pr one j a b

def top (q : ℕ) : ℕ → ℝ := P 0 ^ (q+1) * A 1

theorem top_split (q : ℕ) : top (q+1) = moment q 1 + moment (q+1) 0 := by
  funext n
  have e : A 1 n = A 0 n + P 0 n := congrFun (realSystem.step 0) n
  simp only [top, moment, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, pow_one,
    pow_zero, Pi.one_apply, e, show q+1+2 = q+2+1 by omega]
  ring

/-- The displayed universal weight identity for the original series. -/
theorem projected (q : ℕ) (p : Projection (q+3)) :
    ∃ x : ℝ, Sums (productTerm (q+1)) x ∧
      p.L ((↑(q+1).factorial : ℝ) * x) = eVal q 1 + eVal (q+1) 0 := by
  have c := low_within p (U := LinearMap.ker p.L) (leading realSystem (q+1)) p.one
    (fun r d h => (p.weight r d).trans (ite_eq_right (by omega)))
  rw [system_product] at c
  obtain ⟨y,hy,ey⟩ := c
  change p.L y = 0 at ey
  let z := eVal q 1 + eVal (q+1) 0
  have hz : Sums (top (q+1)) z := by
    rw [top_split]
    exact ((p.conv q 1).hasSum.add (p.conv (q+1) 0).hasSum).tendsto_sum_nat
  let m : ℝ := ↑(q+1).factorial
  have hm : m ≠ 0 := by unfold m; exact_mod_cast Nat.factorial_ne_zero (q+1)
  refine ⟨(y+z)/m, ?_, ?_⟩
  · have hcomb := (Tendsto.add hy hz).div_const m
    apply hcomb.congr'
    filter_upwards with N
    change ((∑ n ∈ range N, (fact (ℕ → ℝ) (q+1) * productTerm (q+1) - top (q+1)) n) +
      (∑ n ∈ range N, top (q+1) n)) / m = _
    simp only [Pi.sub_apply, Pi.mul_apply, fact_val, sum_sub_distrib, sub_add_cancel,
      ← mul_sum]
    exact mul_div_cancel_left₀ _ hm
  · rw [show (↑(q+1).factorial : ℝ) = m by rfl, mul_div_cancel₀ _ hm,
        map_add, ey, zero_add]
    unfold z
    rw [map_add, p.weight, p.weight, ite_eq_left (by omega), ite_eq_left (by omega)]

#print axioms projected
end HarmonicReduction
