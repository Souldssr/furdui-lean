import TupleSum
import ZetaBridge

/-! Descent of the numerical Hoffman basis from the complex numbers to
the reals. The hypotheses use only the two projections of HoffmanBasisOver
actually needed for the proof. -/
noncomputable section
namespace HarmonicReduction.BasisBridge
open ZetaBridge

def digits (w : List Bool) : List ℕ := w.map fun b => if b then 2 else 3

def wordValue (w : List Bool) : ℝ := TupleSum.value (digits w)

def complexWord : List Bool → ℂ := embed ∘ wordValue

def mzvSpace (n : ℕ) : Submodule ℚ ℂ :=
  Submodule.span ℚ {z | ∃ s : List ℕ,
    ((∀ k ∈ s, 0 < k) ∧ ∀ k, s.getLast? = some k → 2 ≤ k) ∧
      s.sum = n ∧ (TupleSum.value s : ℂ) = z}

def WordSpan : Prop := ∀ n, mzvSpace n =
  Submodule.span ℚ (complexWord '' {l | weight l = n})

theorem re_span (n : ℕ) {z : ℂ}
    (hz : z ∈ Submodule.span ℚ (complexWord '' {l | weight l = n})) :
    z.re ∈ Submodule.span ℚ (wordValue '' {l | weight l = n}) := by
  let U := Submodule.span ℚ (wordValue '' {l | weight l = n})
  change Complex.reCLM z ∈ U
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l,hl,rfl⟩ := hv
    change wordValue l ∈ U
    exact Submodule.subset_span ⟨l,hl,rfl⟩
  | zero => rw [map_zero]; exact U.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact U.add_mem h₁ h₂
  | smul r x _ h => rw [map_rat_smul]; exact U.smul_mem r h

def data (li : LinearIndependent ℚ complexWord) (sp : WordSpan) : HoffmanInput where
  val := wordValue
  empty := TupleSum.value_empty
  ind := LinearIndependent.of_comp embed.toLinearMap li
  spans := by
    intro d f r h
    obtain ⟨s,ad,w,hs⟩ := TupleSum.nested_value r h
    have t : (TupleSum.value s : ℂ) ∈ mzvSpace (r+d+2) :=
      Submodule.subset_span ⟨s,ad,w,rfl⟩
    rw [sp] at t
    rw [← hs]
    exact re_span _ t

#print axioms data
end HarmonicReduction.BasisBridge
