import Family
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-! Matching the two definitions of zeta at positive integral arguments.
The real-valued family and the even formula are constructed here. -/
noncomputable section
namespace HarmonicReduction.ZetaBridge

def embed : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ

theorem embed_eq (x : ℝ) : embed x = (x : ℂ) := rfl

theorem zeta_eq (i : ℕ) : (Z i : ℂ) = riemannZeta (↑(i+2 : ℕ)) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith [Nat.cast_nonneg (α := ℝ) i])]
  unfold Z eVal
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [Complex.cpow_natCast]
  simp [moment, P, inv_pow, one_div]

def gen : Option ℕ → ℝ
  | none => Real.pi
  | some i => Z (2*i+1)

def target : Option ℕ → ℂ
  | none => Real.pi
  | some i => riemannZeta (2 * i + 3)

theorem match_gen : embed ∘ gen = target := by
  funext j
  cases j with
  | none => rfl
  | some i =>
    simp only [Function.comp_apply, gen, target, embed_eq, zeta_eq]
    push_cast
    ring_nf

def factor (k : ℕ) : ℚ :=
  (-1 : ℚ) ^ (k+1) * 2 ^ (2*k-1) * bernoulli (2*k) / (Nat.factorial (2*k) : ℚ)

theorem even_formula (i k : ℕ) (h : i + 2 = 2*k) :
    Z i = (factor k : ℝ) * Real.pi ^ (i+2) := by
  apply Complex.ofReal_injective
  rw [zeta_eq, h, Nat.cast_mul, Nat.cast_two, riemannZeta_two_mul_nat (by omega)]
  unfold factor
  push_cast
  ring

theorem positive (i : ℕ) : 0 < Z i := by
  have z : 0 ≤ Z i := tsum_nonneg fun n => by
    simp only [moment, Pi.pow_apply, Pi.mul_apply, P]
    positivity
  exact lt_of_le_of_ne z (zeta_ne_zero i).symm

abbrev Alg := algebraicClosure ℚ ℂ

def data (up : AlgebraicIndependent Alg target) : OddValues where
  v := gen
  coeff i := if i % 2 = 0 then factor ((i+2)/2) else 1
  pos i := by
    split
    next he =>
      have eq := even_formula i ((i+2)/2) (by omega)
      have p := positive i
      rw [eq] at p
      have b := pos_of_mul_pos_left p (pow_nonneg Real.pi_pos.le _)
      exact_mod_cast b
    next => norm_num
  ind := by
    apply AlgebraicIndependent.of_comp embed
    rw [match_gen]
    exact AlgebraicIndependent.restrictScalars (algebraMap ℚ Alg).injective up
  even i hi := by
    rw [ite_eq_left hi, gen]
    exact even_formula i ((i+2)/2) (by omega)
  odd i hi := by
    rw [gen, show 2*(i/2)+1 = i by omega]

theorem independent (up : AlgebraicIndependent Alg target) :
    AlgebraicIndependent Alg (embed ∘ (data up).v) := by
  change AlgebraicIndependent Alg (embed ∘ gen)
  rw [match_gen]
  exact up

#print axioms zeta_eq
#print axioms data
end HarmonicReduction.ZetaBridge
