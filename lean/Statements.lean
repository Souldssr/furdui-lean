import EndToEnd

/-!
The public statements using mathlib's harmonic numbers and Riemann zeta function.
The summation index n represents the positive integer n + 1. We prove HasSum
before using the value of an infinite sum.
-/
noncomputable section
namespace HarmonicReduction.Statements
open Finset ZetaBridge

def term (q n : ℕ) : ℝ :=
  ∏ i ∈ range (q+1), (harmonic (n+1+i) : ℝ) / (↑(n+1+i : ℕ) : ℝ)

def S (q : ℕ) : ℝ := ∑' n, term q n

private theorem term_eq (q : ℕ) : term q = productTerm q := by
  have h (m : ℕ) : H m = harmonic m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [H, harmonic_succ, ih]
  funext n
  apply prod_congr rfl
  intro i _
  rw [h, show n+1+i = n+i+1 by omega]
  push_cast
  rfl

private theorem hasSum_of_sums {q : ℕ} {x : ℝ} (hx : Sums (productTerm q) x) :
    HasSum (term q) x := by
  have pos (n : ℕ) : 0 ≤ term q n := by
    apply prod_nonneg
    intro i _
    have hp := harmonic_pos (n := n+1+i) (by omega)
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg pos, term_eq]
  exact hx

theorem hasSum (q : ℕ) (hq : 1 ≤ q) : HasSum (term q) (S q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_comm 1 k]
  obtain ⟨x, hx, _⟩ := reduction k
  exact (hasSum_of_sums hx).summable.hasSum

/-- The q+1 possible coefficients run from the coefficient of ζ(2)
through the coefficient of ζ(q+2). -/
theorem classification (q : ℕ) (hq : 1 ≤ q) :
    (∃ a : Fin (q+1) → ℚ,
      S q = ∑ i, (a i : ℝ) * (riemannZeta (↑(i.val+2 : ℕ))).re) ↔ q = 1 ∨ q = 2 := by
  have span_eq : Z '' Set.Iic q = Set.range (fun i : Fin (q+1) => Z i.val) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, Nat.le_of_lt_succ i.isLt, rfl⟩
  have hs : Sums (productTerm q) (S q) := by
    rw [← term_eq]
    exact (hasSum q hq).tendsto_sum_nat
  rw [← EndToEnd.furdui q hq]
  unfold Target TargetSpan
  rw [span_eq]
  simp only [← ZetaBridge.zeta_eq, Complex.ofReal_re]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨S q, hs, (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨a, ?_⟩⟩
    simpa only [Rat.smul_def] using ha.symm
  · rintro ⟨x, hx, hm⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hm
    refine ⟨a, ?_⟩
    rw [tendsto_nhds_unique hs hx]
    simpa only [Rat.smul_def] using ha.symm

def values : Index → ℂ
  | .unit => 1
  | .zeta i => riemannZeta (↑(i+2 : ℕ))
  | .product i => S (i+3)

theorem joint : LinearIndependent (algebraicClosure ℚ ℂ) values := by
  obtain ⟨x, hx, li⟩ := EndToEnd.joint_alg
  have he : values = family embed x := by
    funext t
    cases t with
    | unit => rfl
    | zeta i => exact (zeta_eq i).symm
    | product i =>
      change (S (i+3) : ℂ) = (x i : ℂ)
      exact congrArg Complex.ofReal (hasSum_of_sums (hx i)).tsum_eq
  exact he.symm ▸ li

/-- Even arbitrary algebraic coefficients and the constant 1 do not suffice. -/
theorem outside_alg (q : ℕ) (hq : 3 ≤ q) :
    (S q : ℂ) ∉ Submodule.span (algebraicClosure ℚ ℂ)
      (insert (1 : ℂ) (Set.range fun i : ℕ => riemannZeta (↑(i+2 : ℕ)))) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_comm 3 i]
  intro hm
  apply joint.notMem_span (.product i)
  refine Submodule.span_mono ?_ hm
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact ⟨.unit, by simp, rfl⟩
  · exact ⟨.zeta j, by simp, rfl⟩

theorem transcendental (q : ℕ) (hq : 3 ≤ q) : Transcendental ℚ (S q) := by
  intro ha
  have hc : embed (S q) ∈ algebraicClosure ℚ ℂ :=
    (map_mem_algebraicClosure_iff embed).mpr (mem_algebraicClosure_iff.mpr ha)
  let c : algebraicClosure ℚ ℂ := ⟨embed (S q), hc⟩
  apply outside_alg q hq
  rw [show (S q : ℂ) = c • (1 : ℂ) by
    rw [Algebra.smul_def, mul_one]; rfl]
  exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert _ _))

#print axioms hasSum
#print axioms classification
#print axioms joint
#print axioms outside_alg
#print axioms transcendental
end HarmonicReduction.Statements
