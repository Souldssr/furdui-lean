import CheckedHoffman
import BasisBridge

/-!
End-to-end statements. CheckedHoffman is built by replaying OpenAI's three
proofs against the pinned mathlib. The original upstream solution module
can also be used for the first import. No ComparatorChallenges is imported.
-/
noncomputable section
namespace HarmonicReduction.EndToEnd

open ZetaBridge

private theorem pi_odd : AlgebraicIndependent (algebraicClosure ℚ ℂ) target := by
  have transport {v : Option ℕ → ℂ} (p : AlgebraicIndependent Alg v)
      (eq : target = v) : AlgebraicIndependent Alg target := eq.symm ▸ p
  apply transport OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta
  funext i
  cases i <;> rfl

private def basis : HoffmanInput :=
  BasisBridge.data
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat.1
    (fun n => (OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat.2.2 n).1)

private theorem algebraic_basis :
    LinearIndependent (algebraicClosure ℚ ℂ) (embed ∘ basis.val) :=
  OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg.1

/-- The original rational-span question for every positive q. -/
theorem furdui (q : ℕ) (hq : 1 ≤ q) : Target q ↔ q = 1 ∨ q = 2 :=
  furdui_iff (ZetaBridge.data pi_odd) basis q hq

/-- Even the span of the constant and all the single values is too small. -/
theorem outside (q : ℕ) (hq : 3 ≤ q) :
    ∃ x : ℝ, Sums (productTerm q) x ∧ x ∉ Single :=
  not_in_single_span (ZetaBridge.data pi_odd) basis q hq

/-- The three kinds of indices are 1, zeta(i+2), and the sum S_(i+3). -/
theorem joint_alg :
    ∃ x : ℕ → ℝ, (∀ i, Sums (productTerm (i+3)) (x i)) ∧
      LinearIndependent (algebraicClosure ℚ ℂ) (family embed x) :=
  joint_independence embed basis algebraic_basis (ZetaBridge.data pi_odd)
    (ZetaBridge.independent pi_odd)

theorem joint_rat :
    ∃ x : ℕ → ℝ, (∀ i, Sums (productTerm (i+3)) (x i)) ∧
      LinearIndependent ℚ (family (AlgHom.id ℚ ℝ) x) :=
  joint_rational (ZetaBridge.data pi_odd) basis

#check furdui
#check outside
#check joint_alg
#check joint_rat
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg
#print axioms furdui
#print axioms outside
#print axioms joint_alg
#print axioms joint_rat

end HarmonicReduction.EndToEnd
