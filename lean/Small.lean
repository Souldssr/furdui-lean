import Classification

noncomputable section
open Filter Topology Finset
namespace HarmonicReduction

/-- Two classical low weight evaluations of Euler double sums. -/
structure EulerSmall : Prop where
  three : eVal 0 1 = Z 1
  four : eVal 1 1 = Z 2 / 4

private def m (a n : ℕ) := P 0 n * A 0 n ^ a

private def b1 (n : ℕ) : ℝ :=
  -m 2 n - m 1 n - m 1 n * P 0 n

private def b2 (n : ℕ) : ℝ :=
  (2*m 3 n - m 2 n - 3*m 1 n) * (1-P 1 n) +
  (2*m 2 n - 2*m 1 n) * (1-P 1 n) * P 1 n +
  (-2*m 3 n + m 2 n + 5*m 1 n) +
  (-6*m 2 n - 2*m 1 n) * P 0 n - 4*m 1 n * P 0 n ^ 2

private theorem diff1 (n : ℕ) :
    productTerm 1 n =
    moment 0 1 n + moment 1 0 n + moment 0 0 n + (b1 (n+1) - b1 n) := by
  simp [productTerm, Finset.prod_range_succ, moment, b1, m, A, P, H, Nat.add_assoc]
  field_simp
  ring

set_option maxHeartbeats 2000000 in
private theorem diff2 (n : ℕ) :
    4 * productTerm 2 n =
    2 * moment 1 1 n + 2 * moment 0 1 n + 2 * moment 2 0 n +
      3 * moment 1 0 n - 2 * moment 0 0 n + (b2 (n+1) - b2 n) := by
  simp [productTerm, Finset.prod_range_succ, moment, b2, m, A, P, H, Nat.add_assoc]
  field_simp
  ring

private theorem diff_sums (f : ℕ → ℝ) (z : f 0 = 0)
    (t : Tendsto f atTop (𝓝 0)) :
    Sums (fun n => f (n+1) - f n) 0 := by
  unfold Sums
  simp only [Finset.sum_range_sub, z, sub_zero]
  exact t

private theorem Sums.add {f g : ℕ → ℝ} {x y : ℝ} (hf : Sums f x) (hg : Sums g y) :
    Sums (fun n => f n + g n) (x+y) := by
  unfold Sums at *
  simpa only [sum_add_distrib] using hf.add hg

private theorem Sums.sub {f g : ℕ → ℝ} {x y : ℝ} (hf : Sums f x) (hg : Sums g y) :
    Sums (fun n => f n - g n) (x-y) := by
  unfold Sums at *
  simpa only [sum_sub_distrib] using hf.sub hg

private theorem Sums.mul {f : ℕ → ℝ} {x : ℝ} (hf : Sums f x) (a : ℝ) :
    Sums (fun n => a * f n) (a*x) := by
  unfold Sums at *
  simpa only [← mul_sum] using hf.const_mul a

variable {w : ℕ} (pr : Projection w)

include pr in
private theorem m_lim (a : ℕ) : Tendsto (m a) atTop (𝓝 0) := by
  simpa [m, show m a = (fun n => P 0 n * A 0 n ^ a) from rfl] using tend_zero pr a 0

include pr in
private theorem p_lim : Tendsto (P 1) atTop (𝓝 0) := by
  have h : Tendsto (P 0) atTop (𝓝 0) := by simpa using tend_zero pr 0 0
  have e : P 1 = fun n => P 0 (n+1) := by funext n; simp [P]
  rw [e]
  exact h.comp (tendsto_add_atTop_nat 1)

include pr in
private theorem b1_lim : Tendsto b1 atTop (𝓝 0) := by
  have h : Tendsto (P 0) atTop (𝓝 0) := by simpa using tend_zero pr 0 0
  unfold b1
  simpa using (((m_lim pr 2).neg.sub (m_lim pr 1)).sub ((m_lim pr 1).mul h))

include pr in
private theorem b2_lim : Tendsto b2 atTop (𝓝 0) := by
  have p : Tendsto (P 0) atTop (𝓝 0) := by simpa using tend_zero pr 0 0
  have r := p_lim pr
  have a := m_lim pr 1
  have b := m_lim pr 2
  have c := m_lim pr 3
  have u := (((c.const_mul 2).sub b).sub (a.const_mul 3)).mul (r.const_sub 1)
  have v := (((b.const_mul 2).sub (a.const_mul 2)).mul (r.const_sub 1)).mul r
  have k := ((c.const_mul (-2)).add b).add (a.const_mul 5)
  have t := ((b.const_mul (-6)).sub (a.const_mul 2)).mul p
  have last := (a.const_mul 4).mul (p.pow 2)
  unfold b2
  simpa using ((((u.add v).add k).add t).sub last)

include pr in
private theorem ev_sums (r d : ℕ) : Sums (moment r d) (eVal r d) :=
  (pr.conv r d).hasSum.tendsto_sum_nat

include pr in
theorem two_factors (e : EulerSmall) : TwoFactors := by
  have db := diff_sums b1 (by norm_num [b1, m, A, H]) (b1_lim pr)
  have t := (((ev_sums pr 0 1).add (ev_sums pr 1 0)).add (ev_sums pr 0 0)).add db
  have val : eVal 0 1 + eVal 1 0 + eVal 0 0 + 0 = Z 0 + 2 * Z 1 := by
    rw [e.three]; unfold Z; ring
  rw [val] at t
  unfold TwoFactors
  rw [show productTerm 1 = _ from funext diff1]
  exact t

include pr in
theorem three_factors (e : EulerSmall) : ThreeFactors := by
  have db := diff_sums b2 (by norm_num [b2, m, A, H]) (b2_lim pr)
  have a := ((ev_sums pr 1 1).mul 2).add ((ev_sums pr 0 1).mul 2)
  have b := (a.add ((ev_sums pr 2 0).mul 2)).add ((ev_sums pr 1 0).mul 3)
  have t := ((b.sub ((ev_sums pr 0 0).mul 2)).add db).mul (1/4)
  have val : 1/4 * (2*eVal 1 1 + 2*eVal 0 1 + 2*eVal 2 0 +
      3*eVal 1 0 - 2*eVal 0 0 + 0) =
      -(1/2) * Z 0 + 5/4 * Z 1 + 5/8 * Z 2 := by
    rw [e.three, e.four]; unfold Z; ring
  rw [val] at t
  unfold ThreeFactors
  simp_rw [← diff2] at t
  convert t using 1
  funext n
  ring

theorem full_classification (D : OddValues)
    (grading : ∀ w : ℕ, 5 ≤ w → MZVGrading w) (euler : ∀ k, EulerFormula k)
    (small : EulerSmall) (q : ℕ) (hq : 1 ≤ q) :
    Target q ↔ q = 1 ∨ q = 2 :=
  classification D grading euler (two_factors (grading 5 le_rfl).toProjection small)
    (three_factors (grading 5 le_rfl).toProjection small) q hq

#print axioms full_classification
end HarmonicReduction
