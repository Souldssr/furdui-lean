import Hoffman
import Mathlib.Algebra.Module.Rat

/-!
The family theorem over an arbitrary field of coefficients K.
Take V to be any common ambient field containing the real numbers and K.
-/
noncomputable section
namespace HarmonicReduction
open Filter Topology Finset

/-- Explicit space of possible remainders, without any independence input. -/
def lower (q : ℕ) := Submodule.span ℚ
  (insert (1 : ℝ) {x | ∃ r d, r+d+2 ≤ q+1 ∧ x = eVal r d})

/-- The analytic reduction itself is unconditional. -/
theorem reduction (q : ℕ) :
    ∃ x, Sums (productTerm (q+1)) x ∧
      (↑(q+1).factorial : ℝ) * x - (eVal q 1 + Z (q+1)) ∈ lower (q+1) := by
  have c := low_within EulerProof.zeroProj (U := lower (q+1)) (leading realSystem (q+1))
    (Submodule.subset_span (Set.mem_insert _ _))
    (fun r d h => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨r,d,h,rfl⟩))
  rw [system_product] at c
  obtain ⟨y,hy,ey⟩ := c
  let z := eVal q 1 + Z (q+1)
  have hz : Sums (top (q+1)) z := by
    rw [top_split]
    exact ((EulerProof.mom q 1).hasSum.add (EulerProof.mom (q+1) 0).hasSum).tendsto_sum_nat
  let m : ℝ := ↑(q+1).factorial
  have hm : m ≠ 0 := by unfold m; exact_mod_cast Nat.factorial_ne_zero (q+1)
  refine ⟨(y+z)/m, ?_, ?_⟩
  · have hcomb := (Tendsto.add hy hz).div_const m
    apply hcomb.congr'
    filter_upwards with N
    change ((∑ n ∈ range N, (fact (ℕ → ℝ) (q+1) * productTerm (q+1) - top (q+1)) n) +
      (∑ n ∈ range N, top (q+1) n)) / m = _
    simp only [Pi.sub_apply, Pi.mul_apply, fact_val, sum_sub_distrib, sub_add_cancel, ← mul_sum]
    exact mul_div_cancel_left₀ _ hm
  · change m * ((y+z)/m) - z ∈ _
    rw [mul_div_cancel₀ _ hm, add_sub_cancel_right]
    exact ey

namespace Extension

variable {K V : Type} [Field K] [Field V] [CharZero V] [Algebra K V]
variable (B : HoffmanInput) (e : ℝ →ₐ[ℚ] V)

def proj (K : Type) [Field K] [Algebra K V] (w : ℕ) : V →ₗ[K] V :=
  (Finsupp.linearCombination K (fun l => if weight l = w then e (B.val l) else 0)).comp
    (Finsupp.linearCombination K (e ∘ B.val)).leftInverse

variable (ind : LinearIndependent K (e ∘ B.val))

include ind in
theorem proj_word (w : ℕ) (l : List Bool) :
    proj B e K w (e (B.val l)) = if weight l = w then e (B.val l) else 0 := by
  let F := Finsupp.linearCombination K (e ∘ B.val)
  have h : LinearMap.ker F = ⊥ := LinearMap.ker_eq_bot.mpr ind.finsuppLinearCombination_injective
  have u := LinearMap.leftInverse_apply_of_inj h (Finsupp.single l 1)
  have t : F (Finsupp.single l 1) = e (B.val l) := by simp [F]
  rw [t] at u
  unfold proj
  rw [LinearMap.comp_apply, u, Finsupp.linearCombination_single, one_smul]

include ind in
theorem proj_one (w : ℕ) (hw : 0 < w) : proj B e K w 1 = 0 := by
  have h := proj_word B e ind w []
  rw [B.empty, map_one, show weight [] = 0 by rfl, ite_eq_right (by omega)] at h
  exact h

include ind in
theorem proj_moment (w r d : ℕ) :
    proj B e K w (e (eVal r d)) = if r+d+2 = w then e (eVal r d) else 0 := by
  have aux {u : ℕ} {x : ℝ} (hx : x ∈ Submodule.span ℚ (B.val '' {l | weight l = u})) :
      proj B e K w (e x) = if u = w then e x else 0 := by
    induction hx using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l,hl,rfl⟩ := hv
      change weight l = u at hl
      rw [proj_word B e ind, hl]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]; split <;> simp
    | smul a x _ h => rw [map_rat_smul, map_rat_smul, h]; split <;> simp
  have all {k : ℕ} {f : ℕ → ℝ} (cf : Combo k f) :
      Summable (P 0 ^ (r+2) * f) ∧
      (∑' n, (P 0 ^ (r+2) * f) n) ∈ Submodule.span ℚ (B.val '' {l | weight l = r+k+2}) := by
    induction cf with
    | ofNest h => exact ⟨nested_summable r h, B.spans r h⟩
    | add _ _ hx hy =>
      rw [mul_add]
      refine ⟨hx.1.add hy.1, ?_⟩
      simp only [Pi.add_apply, hx.1.tsum_add hy.1]
      exact Submodule.add_mem _ hx.2 hy.2
  exact aux (all (harmonic_power d)).2

include ind in
theorem proj_product (i w : ℕ) (le : i+5 ≤ w) {x : ℝ} (hx : Sums (productTerm (i+3)) x) :
    (i+3).factorial • proj B e K w (e x) =
      if i+5 = w then e (eVal (i+2) 1 + Z (i+3)) else 0 := by
  obtain ⟨y,hy,ly⟩ := reduction (i+2)
  have xy : x = y := tendsto_nhds_unique hx hy
  subst y
  have kill {v : ℝ} (h : v ∈ lower (i+3)) : proj B e K w (e v) = 0 := by
    unfold lower at h
    induction h using Submodule.span_induction with
    | mem v hv =>
      rcases hv with rfl | ⟨r,d,b,rfl⟩
      · rw [map_one, proj_one B e ind w (by omega)]
      · rw [proj_moment B e ind, ite_eq_right (by omega)]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | smul a x _ h => rw [map_rat_smul, map_rat_smul, h, smul_zero]
  have a := kill ly
  rw [← nsmul_eq_mul, map_sub, map_nsmul, map_sub, map_nsmul, sub_eq_zero] at a
  rw [a, map_add, map_add, Z, proj_moment B e ind, proj_moment B e ind]
  split_ifs <;> first | omega | simp_all only [map_add, add_zero]

open MvPolynomial

variable (D : OddValues) [CharZero K]

theorem eval_extend (v : Option ℕ → ℝ) (p : Poly) :
    aeval (e ∘ v) (MvPolynomial.map (algebraMap ℚ K) p) = e (aeval v p) := by
  rw [comp_aeval_apply, aeval_def, aeval_def, eval₂_map]
  have h : (algebraMap K V).comp (algebraMap ℚ K) = algebraMap ℚ V := by
    ext a
    simp
  rw [h]
  rfl

theorem no_multiple (indep : AlgebraicIndependent K (e ∘ D.v)) (i : ℕ) (c : K) :
    e (convolution i) ≠ c • e (Z (i+3)) := by
  intro h
  let f := MvPolynomial.map (algebraMap ℚ K) (σ := Option ℕ)
  have a : aeval D.v (polyConvolution D i) = convolution i := by
    simp only [polyConvolution, map_sum, map_mul, zp_val, convolution]
  have eq : f (polyConvolution D i) = C c * f (zp D (i+3)) := by
    apply algebraicIndependent_iff_injective_aeval.mp indep
    unfold f
    rw [map_mul, aeval_C, eval_extend, eval_extend, a, zp_val, h, Algebra.smul_def]
  have en := congrArg (aeval (e ∘ probe i)) eq
  unfold f at en
  rw [map_mul, eval_extend, eval_extend, probe_top, map_zero, mul_zero] at en
  exact (probe_positive D i).ne' (e.injective (en.trans (map_zero e).symm))

theorem no_top (indep : AlgebraicIndependent K (e ∘ D.v)) (i : ℕ) (c : K) :
    e (eVal (i+2) 1 + Z (i+3)) ≠ c • e (Z (i+3)) := by
  intro h
  have eu := euler_formula i
  unfold EulerFormula at eu
  have u := congrArg e eu
  change e (2 * (eVal (i+2) 1 + Z (i+3))) = _ at u
  rw [map_mul, h, map_sub, map_mul] at u
  apply no_multiple e D indep i ((i : K)+6-2*c)
  simp only [Algebra.smul_def, map_add, map_natCast, map_ofNat, map_sub, map_mul] at u ⊢
  linear_combination u

#print axioms reduction
#print axioms no_top
end Extension
end HarmonicReduction
