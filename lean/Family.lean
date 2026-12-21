import Extension

/-!
Joint independence of the constant, all ordinary integer zeta values,
and the large harmonic products. Indices of each family start at zero.
-/
noncomputable section
namespace HarmonicReduction
open Filter Topology Finset Extension

inductive Index
  | unit
  | zeta (i : ℕ)
  | product (i : ℕ)
  deriving DecidableEq

def place : Index → ℕ
  | .unit => 0
  | .zeta i => 2*(i+2)
  | .product i => 2*(i+5)+1

theorem place_injective : Function.Injective place := by
  intro i j
  cases i <;> cases j <;> simp [place] <;> omega

variable {K V : Type} [Field K] [Field V] [Algebra K V]

theorem independent_by_place (v : Index → V)
    (away : ∀ a, v a ∉ Submodule.span K (v '' {b | place b < place a})) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s g eq i hi
  by_contra h
  let t := s.filter fun j => g j ≠ 0
  obtain ⟨a,ha,hm⟩ := exists_max_image t place ⟨i, mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨ha',ga⟩ := mem_filter.mp ha
  let U := Submodule.span K (v '' {b | place b < place a})
  have rest : (∑ j ∈ s.erase a, g j • v j) ∈ U := by
    apply U.sum_mem
    intro j hj
    by_cases z : g j = 0
    · rw [z, zero_smul]; exact U.zero_mem
    obtain ⟨ne,js⟩ := mem_erase.mp hj
    have lt := lt_of_le_of_ne (hm j (mem_filter.mpr ⟨js,z⟩)) (fun e => ne (place_injective e))
    exact U.smul_mem _ (Submodule.subset_span ⟨j,lt,rfl⟩)
  rw [← add_sum_erase _ _ ha'] at eq
  have gv : g a • v a ∈ U := by
    rw [eq_neg_of_add_eq_zero_left eq]
    exact U.neg_mem rest
  apply away a
  simpa [smul_smul, ga] using U.smul_mem (g a)⁻¹ gv

theorem previous {v : Index → V} {a : Index}
    (hv : v a ∈ Submodule.span K (v '' {b | place b < place a}))
    (L : V →ₗ[K] V) (U : Submodule K V)
    (h : ∀ b, place b < place a → L (v b) ∈ U) : L (v a) ∈ U := by
  have sub : Submodule.span K (v '' {b | place b < place a}) ≤ U.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact h b hb
  exact sub hv

theorem zeta_ne_zero (i : ℕ) : Z i ≠ 0 := by
  have l : 1 ≤ Z i := by
    apply ge_of_tendsto (EulerProof.zlim i)
    filter_upwards [eventually_ge_atTop 1] with N hn
    have b := single_le_sum (s := range N) (f := fun m => EulerProof.row m i)
      (fun m _ => pow_nonneg (EulerProof.pp m) _) (mem_range.mpr (show 0 < N by omega))
    simpa [EulerProof.z, EulerProof.row, EulerProof.p, P] using b
  exact (lt_of_lt_of_le zero_lt_one l).ne'

variable [CharZero V] (e : ℝ →ₐ[ℚ] V)

/-- The tagged family is 1, zeta(i+2) and S_(i+3) for every i ≥ 0. -/
def family (x : ℕ → ℝ) : Index → V
  | .unit => 1
  | .zeta i => e (Z i)
  | .product i => e (x i)

variable (B : HoffmanInput) (ind : LinearIndependent K (e ∘ B.val))

include ind in
theorem below (i w : ℕ) (lt : i+5 < w) {x : ℝ} (hx : Sums (productTerm (i+3)) x) :
    proj B e K w (e x) = 0 := by
  have t := proj_product B e ind i w lt.le hx
  rw [ite_eq_right (by omega), nsmul_eq_mul] at t
  exact (mul_eq_zero.mp t).resolve_left (by exact_mod_cast Nat.factorial_ne_zero (i+3))

variable [CharZero K] (D : OddValues) (alg : AlgebraicIndependent K (e ∘ D.v))

include ind alg in
theorem family_independent (x : ℕ → ℝ) (hx : ∀ i, Sums (productTerm (i+3)) (x i)) :
    LinearIndependent K (family e x) := by
  apply independent_by_place
  intro a hm
  cases a with
  | unit =>
    have t := previous hm LinearMap.id ⊥ (fun b hb => by simp [place] at hb)
    simp [family] at t
  | zeta i =>
    have t := previous hm (proj B e K (i+2)) ⊥ (by
      intro b h
      rw [Submodule.mem_bot]
      cases b with
      | unit => exact proj_one B e ind _ (by omega)
      | zeta j =>
        simp only [place] at h
        rw [family, Z, proj_moment B e ind, ite_eq_right (by omega)]
      | product j =>
        simp only [place] at h
        exact below e B ind j _ (by omega) (hx j))
    rw [Submodule.mem_bot, family, Z, proj_moment B e ind, ite_eq_left (by omega)] at t
    exact zeta_ne_zero i (e.injective (t.trans (map_zero e).symm))
  | product i =>
    let U := Submodule.span K ({e (Z (i+3))} : Set V)
    have t := previous hm (proj B e K (i+5)) U (by
      intro b h
      cases b with
      | unit => rw [family, proj_one B e ind _ (by omega)]; exact U.zero_mem
      | zeta j =>
        rw [family, Z, proj_moment B e ind]
        split
        next eq =>
          rw [show j = i+3 by omega]
          exact Submodule.subset_span (Set.mem_singleton _)
        next => exact U.zero_mem
      | product j =>
        simp only [place] at h
        rw [family, below e B ind j _ (by omega) (hx j)]
        exact U.zero_mem)
    have m := U.toAddSubmonoid.nsmul_mem t (i+3).factorial
    rw [family, proj_product B e ind i _ le_rfl (hx i), ite_eq_left rfl] at m
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (show _ ∈ U from m)
    exact no_top e D alg i c hc.symm

include ind alg in
/-- With the two independence inputs over K, the whole tagged family is
linearly independent over K. The series values are constructed here. -/
theorem joint_independence :
    ∃ x : ℕ → ℝ, (∀ i, Sums (productTerm (i+3)) (x i)) ∧ LinearIndependent K (family e x) := by
  have sums (i : ℕ) : ∃ x, Sums (productTerm (i+3)) x := by
    obtain ⟨x,h,_⟩ := reduction (i+2)
    exact ⟨x,h⟩
  let x := fun i => (sums i).choose
  have hx (i : ℕ) : Sums (productTerm (i+3)) (x i) := (sums i).choose_spec
  exact ⟨x, hx, family_independent e B ind D alg x hx⟩

/-- In the rational case the same two inputs as for furdui_iff suffice. -/
theorem joint_rational (data : OddValues) (basis : HoffmanInput) :
    ∃ x : ℕ → ℝ, (∀ i, Sums (productTerm (i+3)) (x i)) ∧
      LinearIndependent ℚ (family (AlgHom.id ℚ ℝ) x) :=
  joint_independence (AlgHom.id ℚ ℝ) basis basis.ind data data.ind

#print axioms joint_independence
#print axioms joint_rational
#check reduction
#check euler_formula
#check euler_small
#check not_in_single_span
#check furdui_iff
#check joint_independence
#check joint_rational
end HarmonicReduction
