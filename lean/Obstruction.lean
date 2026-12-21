import Series
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

/-!
The algebraic obstruction. Three *named hypotheses* are supplied to the
main theorem. They refer only to zeta values / classical Euler sums.
They are not declarations of new axioms, and do not mention productTerm.
-/

noncomputable section
open Finset MvPolynomial
namespace HarmonicReduction

/-- Index starts at 0, so Z i is zeta(i+2). -/
def Z (i : ℕ) : ℝ := eVal i 0

/-- The distinguished generator is intended to be π. The rest are
zeta(3), zeta(5), ... . Coefficients of even zeta values are positive. -/
structure OddValues where
  v : Option ℕ → ℝ
  coeff : ℕ → ℚ
  pos (i : ℕ) : 0 < coeff i
  ind : AlgebraicIndependent ℚ v
  even (i : ℕ) (hi : i % 2 = 0) : Z i = (coeff i : ℝ) * v none ^ (i+2)
  odd (i : ℕ) (hi : i % 2 = 1) : Z i = v (some (i/2))

abbrev Poly := MvPolynomial (Option ℕ) ℚ

def zp (D : OddValues) (i : ℕ) : Poly :=
  if i % 2 = 0 then C (D.coeff i) * X none ^ (i+2) else X (some (i/2))

theorem zp_val (D : OddValues) (i : ℕ) : aeval D.v (zp D i) = Z i := by
  unfold zp
  split
  next h => simp [D.even i h]
  next h => simp [D.odd i (by omega)]

/-- q indexes the weight w=q+5. At odd weights set the top odd variable
to 0. At even weights set π to 0. All other variables take the value 1. -/
def probe (q : ℕ) : Option ℕ → ℝ
  | none => if (q+3) % 2 = 0 then 0 else 1
  | some i => if 2*i+1 = q+3 then 0 else 1

theorem probe_top (D : OddValues) (q : ℕ) :
    aeval (probe q) (zp D (q+3)) = 0 := by
  unfold zp
  split
  next h => simp [probe, h]
  next h =>
    have id : 2*((q+3)/2)+1 = q+3 := by omega
    simp [probe, id]

theorem probe_nonneg (D : OddValues) (q i : ℕ) :
    0 ≤ aeval (probe q) (zp D i) := by
  have hp : (0 : ℝ) < D.coeff i := by exact_mod_cast D.pos i
  by_cases h : i % 2 = 0
  · simp [zp, h, probe]
    split_ifs <;> positivity
  · simp [zp, h, probe]
    split_ifs <;> positivity

private theorem probe_odd (D : OddValues) (q i : ℕ)
    (hi : i % 2 = 1) (lt : i < q+3) : aeval (probe q) (zp D i) = 1 := by
  have hn : i % 2 ≠ 0 := by omega
  have hne : 2*(i/2) ≠ q+2 := by omega
  simp [zp, hn, probe, hne]

def convolution (q : ℕ) : ℝ := ∑ i ∈ range (q+2), Z i * Z (q+1-i)
def polyConvolution (D : OddValues) (q : ℕ) : Poly :=
  ∑ i ∈ range (q+2), zp D i * zp D (q+1-i)

theorem probe_positive (D : OddValues) (q : ℕ) :
    0 < aeval (probe q) (polyConvolution D q) := by
  simp only [polyConvolution, map_sum, map_mul]
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (probe_nonneg D q i) (probe_nonneg D q (q+1-i))
  · by_cases h : (q+3) % 2 = 0
    · refine ⟨1, mem_range.mpr (by omega), ?_⟩
      rw [probe_odd D q 1 (by omega) (by omega),
          probe_odd D q (q+1-1) (by omega) (by omega)]
      norm_num
    · refine ⟨0, mem_range.mpr (by omega), ?_⟩
      rw [probe_odd D q (q+1-0) (by omega) (by omega)]
      have hp : (0 : ℝ) < D.coeff 0 := by exact_mod_cast D.pos 0
      simpa [zp, probe, h] using hp

/-- No cancellation can make the product sum proportional to zeta(w).
This includes the self-pair zeta(3)^2 at q=1, counted only once. -/
theorem not_proportional (D : OddValues) (q : ℕ) (c : ℚ) :
    convolution q ≠ (c : ℝ) * Z (q+3) := by
  intro h
  have he : aeval D.v (polyConvolution D q) =
      aeval D.v (C c * zp D (q+3)) := by
    simp only [polyConvolution, map_sum, map_mul, zp_val, aeval_C]
    simpa [convolution] using h
  have eq : polyConvolution D q = C c * zp D (q+3) :=
    (algebraicIndependent_iff_injective_aeval.mp D.ind) he
  have pos := probe_positive D q
  rw [eq, map_mul, probe_top, mul_zero] at pos
  exact (lt_irrefl _) pos

/-- The rational span of 1 and all ordinary zeta values at integers ≥ 2. -/
def Single : Submodule ℚ ℝ :=
  Submodule.span ℚ (insert 1 (Set.range Z))

private theorem projected_span (q : ℕ) (p : Projection (q+5))
    {x : ℝ} (hx : x ∈ Single) : ∃ c : ℚ, p.L x = (c : ℝ) * Z (q+3) := by
  unfold Single at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with e | ⟨i, rfl⟩
    · subst x
      exact ⟨0, by simp [p.one]⟩
    · by_cases hi : i = q+3
      · subst i
        exact ⟨1, by simp [Z, p.weight, show q+3+0+2 = q+5 by omega]⟩
      · exact ⟨0, by simp [Z, p.weight, hi]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b, by rw [map_add, ha, hb, Rat.cast_add, add_mul]⟩
  | smul a x _ h =>
    obtain ⟨b,hb⟩ := h
    exact ⟨a*b, by rw [map_smul, hb, Rat.smul_def, Rat.cast_mul, mul_assoc]⟩

/-- Classical Euler formula at weight q+5. -/
def EulerFormula (q : ℕ) : Prop :=
  2 * (eVal (q+2) 1 + eVal (q+3) 0) =
    ((q : ℝ)+6) * Z (q+3) - convolution q

/-- For every number of factors ≥ 4, the actual series converges, and
its sum is outside even the span of 1 and *all* single zeta values. -/
theorem all_large (D : OddValues) (q : ℕ)
    (p : Projection (q+5)) (eu : EulerFormula q) :
    ∃ x : ℝ, Sums (productTerm (q+3)) x ∧ x ∉ Single := by
  obtain ⟨x, hsum, hx⟩ := projected (q+2) p
  refine ⟨x, hsum, ?_⟩
  intro h
  have hm : (↑(q+3).factorial : ℝ) * x ∈ Single := by
    simpa [nsmul_eq_mul] using Single.toAddSubmonoid.nsmul_mem h (q+3).factorial
  obtain ⟨c,hc⟩ := projected_span q p hm
  rw [hx] at hc
  apply not_proportional D q ((q : ℚ)+6-2*c)
  unfold EulerFormula at eu
  push_cast
  linarith

#print axioms not_proportional
#print axioms all_large
end HarmonicReduction
