import LowWeights
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Construct weight projections, not assumed as an input to the final theorem.
The basis premise uses the weight-by-weight spanning and the *joint*
independence clauses, including the empty word.
-/
noncomputable section
namespace HarmonicReduction

def weight (l : List Bool) : ℕ := (l.map fun b => if b then 2 else 3).sum

/-- Only the basis properties used here are required; one can instantiate
the family with the numerical Hoffman words. -/
structure HoffmanInput where
  val : List Bool → ℝ
  empty : val [] = 1
  ind : LinearIndependent ℚ val
  spans {d : ℕ} {f : ℕ → ℝ} (r : ℕ) (h : Nested d f) :
    (∑' n, (P 0 ^ (r+2) * f) n) ∈
      Submodule.span ℚ (val '' {l | weight l = r+d+2})

namespace HoffmanInput
variable (B : HoffmanInput)

def project (w : ℕ) : ℝ →ₗ[ℚ] ℝ :=
  (Finsupp.linearCombination ℚ (fun l => if weight l = w then B.val l else 0)).comp
    (Finsupp.linearCombination ℚ B.val).leftInverse

theorem on_word (w : ℕ) (l : List Bool) :
    B.project w (B.val l) = if weight l = w then B.val l else 0 := by
  let F := Finsupp.linearCombination ℚ B.val
  have h : LinearMap.ker F = ⊥ :=
    LinearMap.ker_eq_bot.mpr B.ind.finsuppLinearCombination_injective
  have e := LinearMap.leftInverse_apply_of_inj h (Finsupp.single l 1)
  have t : F (Finsupp.single l 1) = B.val l := by simp [F]
  rw [t] at e
  unfold project
  rw [LinearMap.comp_apply, e, Finsupp.linearCombination_single, one_smul]

theorem on_span (w u : ℕ) (x : ℝ)
    (hx : x ∈ Submodule.span ℚ (B.val '' {l | weight l = u})) :
    B.project w x = if u = w then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l,hl,rfl⟩ := hv
    change weight l = u at hl
    rw [B.on_word, hl]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂]; split <;> simp
  | smul _ _ _ h => rw [map_smul, h]; split <;> simp

def grading (w : ℕ) (hw : 5 ≤ w) : MZVGrading w where
  L := B.project w
  one := by
    have h := B.on_word w []
    rw [B.empty, show weight [] = 0 by rfl, ite_eq_right (by omega)] at h
    exact h
  converges r h := nested_summable r h
  homogeneous r h := B.on_span w _ _ (B.spans r h)

end HoffmanInput

/-- The negative direction is independent of the two small evaluations. -/
theorem not_in_single_span (D : OddValues) (B : HoffmanInput)
    (q : ℕ) (hq : 3 ≤ q) :
    ∃ x : ℝ, Sums (productTerm q) x ∧ x ∉ Single :=
  furdui_large D B.grading euler_formula q hq

/-- Exact classification, conditional on the named zeta results only. -/
theorem furdui_iff (D : OddValues) (B : HoffmanInput)
    (q : ℕ) (hq : 1 ≤ q) :
    Target q ↔ q = 1 ∨ q = 2 :=
  full_classification D B.grading euler_formula euler_small q hq

#print axioms not_in_single_span
#print axioms furdui_iff
end HarmonicReduction
