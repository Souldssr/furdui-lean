import Weights

noncomputable section
open Filter Topology Finset
namespace HarmonicReduction

def TargetSpan (q : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (Z '' Set.Iic q)

/-- The exact rational-span question of Furdui and Sîntămărian at q. -/
def Target (q : ℕ) : Prop :=
  ∃ x : ℝ, Sums (productTerm q) x ∧ x ∈ TargetSpan q

theorem target_le_single (q : ℕ) : TargetSpan q ≤ Single := by
  apply Submodule.span_mono
  rintro _ ⟨i, _, rfl⟩
  exact Set.mem_insert_of_mem _ ⟨i, rfl⟩

theorem target_false (D : OddValues)
    (grading : ∀ w : ℕ, 5 ≤ w → MZVGrading w) (euler : ∀ k, EulerFormula k)
    {q : ℕ} (hq : 3 ≤ q) : ¬ Target q := by
  rintro ⟨x, hx, hmem⟩
  obtain ⟨y, hy, hnot⟩ := furdui_large D grading euler q hq
  have e : x = y := tendsto_nhds_unique hx hy
  subst y
  exact hnot (target_le_single q hmem)

private theorem z_mem {q i : ℕ} (h : i ≤ q) : Z i ∈ TargetSpan q :=
  Submodule.subset_span ⟨i, h, rfl⟩

/-- The two previously evaluated series are stated explicitly. -/
def TwoFactors : Prop :=
  Sums (productTerm 1) (Z 0 + 2 * Z 1)

def ThreeFactors : Prop :=
  Sums (productTerm 2) (-(1/2) * Z 0 + 5/4 * Z 1 + 5/8 * Z 2)

theorem classification (D : OddValues)
    (grading : ∀ w : ℕ, 5 ≤ w → MZVGrading w) (euler : ∀ k, EulerFormula k)
    (first : TwoFactors) (second : ThreeFactors) (q : ℕ) (hq : 1 ≤ q) :
    Target q ↔ q = 1 ∨ q = 2 := by
  constructor
  · intro h
    by_contra hn
    exact target_false D grading euler (by omega : 3 ≤ q) h
  · rintro (rfl | rfl)
    · refine ⟨_, first, ?_⟩
      have t := (TargetSpan 1).smul_mem (2 : ℚ) (z_mem (by decide : 1 ≤ 1))
      exact (TargetSpan 1).add_mem (z_mem (by decide)) (by simpa [Rat.smul_def] using t)
    · refine ⟨_, second, ?_⟩
      have h0 := (TargetSpan 2).smul_mem (-(1/2) : ℚ) (z_mem (by decide : 0 ≤ 2))
      have h1 := (TargetSpan 2).smul_mem (5/4 : ℚ) (z_mem (by decide : 1 ≤ 2))
      have h2 := (TargetSpan 2).smul_mem (5/8 : ℚ) (z_mem (by decide : 2 ≤ 2))
      simpa [Rat.smul_def] using (TargetSpan 2).add_mem ((TargetSpan 2).add_mem h0 h1) h2

#print axioms target_false
#print axioms classification
end HarmonicReduction
