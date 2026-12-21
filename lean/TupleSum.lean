import Family
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic

/-! Change of indices between the nested sums and the strictly increasing
tuples used in the OpenAI Hoffman theorem. The largest entry is split off
by an equivalence, and the infinite sum is regrouped by nonnegativity. -/
noncomputable section
namespace HarmonicReduction.TupleSum
open Finset

abbrev Tuple (d : ℕ) := {m : Fin d → ℕ // StrictMono m}
abbrev Bound (d n : ℕ) := {m : Fin d → ℕ // StrictMono m ∧ ∀ i, m i < n}

variable {d : ℕ}

def term (v m : Fin d → ℕ) : ℝ :=
  ∏ i, 1 / ((m i : ℝ) + 1) ^ v i

def value (s : List ℕ) : ℝ := ∑' m : Tuple s.length, term s.get m.val

theorem term_pos (v m : Fin d → ℕ) : 0 ≤ term v m :=
  prod_nonneg fun _ _ => by positivity

def extend (v : Fin d → ℕ) (k : ℕ) : Fin (d+1) → ℕ :=
  Fin.snoc v k

@[simp] theorem at_cast (v : Fin d → ℕ) (k : ℕ) (i : Fin d) :
    extend v k i.castSucc = v i := Fin.snoc_castSucc _ _ _

@[simp] theorem at_last (v : Fin d → ℕ) (k : ℕ) :
    extend v k (Fin.last d) = k := Fin.snoc_last _ _

theorem list_extend (v : Fin d → ℕ) (k : ℕ) :
    List.ofFn (extend v k) = List.ofFn v ++ [k] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

theorem term_extend (v m : Fin d → ℕ) (k n : ℕ) :
    term (extend v k) (extend m n) = P 0 n ^ k * term v m := by
  unfold term
  rw [Fin.prod_univ_castSucc, mul_comm]
  simp [P, one_div, inv_pow]

theorem ascending {n : ℕ} (m : Bound d n) : StrictMono (extend m.val n) := by
  intro x y h
  obtain ⟨x,rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt h)
  rcases y.eq_castSucc_or_eq_last with ⟨y,rfl⟩ | rfl
  · simpa using m.property.1 (show x < y from h)
  · simpa using m.property.2 x

def initialTuple (m : Fin (d+1) → ℕ) (h : StrictMono m) : Bound d (m (Fin.last d)) :=
  ⟨fun i => m i.castSucc, fun _ _ hlt => h (Fin.castSucc_lt_castSucc_iff.mpr hlt),
    fun i => h (Fin.castSucc_lt_last i)⟩

theorem recover (m : Fin (d+1) → ℕ) :
    extend (fun i : Fin d => m i.castSucc) (m (Fin.last d)) = m := by
  funext i
  rcases i.eq_castSucc_or_eq_last with ⟨j,rfl⟩ | rfl <;> simp

def split : (Σ n : ℕ, Bound d n) ≃ Tuple (d+1) where
  toFun z := ⟨extend z.2.val z.1, ascending z.2⟩
  invFun m := ⟨_, initialTuple m.val m.property⟩
  left_inv := by
    rintro ⟨n,m⟩
    change Sigma.mk (β := Bound d) _ (initialTuple (extend m.val n) _) = _
    simp [initialTuple]
    apply (Subtype.heq_iff_coe_eq ?_).mpr
    · rfl
    · intro x
      simp
  right_inv m := Subtype.ext (recover m.val)

def splitFin (N : ℕ) : (Σ n : Fin N, Bound d n.val) ≃ Bound (d+1) N where
  toFun z := ⟨extend z.2.val z.1.val, ascending z.2, by
    intro i
    rcases i.eq_castSucc_or_eq_last with ⟨j,rfl⟩ | rfl
    · rw [at_cast]; exact (z.2.property.2 j).trans z.1.isLt
    · rw [at_last]; exact z.1.isLt⟩
  invFun m := ⟨⟨m.val (Fin.last d),m.property.2 _⟩, initialTuple m.val m.property.1⟩
  left_inv := by
    rintro ⟨n,m⟩
    simp [initialTuple]
    apply (Subtype.heq_iff_coe_eq ?_).mpr
    · rfl
    · intro x
      simp
  right_inv m := Subtype.ext (recover m.val)

theorem combine {α : Type} {β : α → Type} {g : α → ℝ} {a : ℝ}
    {u : (Σ i, β i) → ℝ} (p : ∀ z, 0 ≤ u z) (h : HasSum g a)
    (inner : ∀ i, HasSum (fun j => u ⟨i,j⟩) (g i)) : HasSum u a := by
  apply h.sigma_of_hasSum inner
  apply (summable_sigma_of_nonneg p).mpr
  refine ⟨fun i => (inner i).summable, ?_⟩
  exact h.summable.congr (fun i => (inner i).tsum_eq.symm)

def Models (v : Fin d → ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ N, HasSum (fun m : Bound d N => term v m.val) (f N)

theorem empty : Models (d := 0) Fin.elim0 1 := by
  intro N
  let _ : Unique (Bound 0 N) :=
    { default := ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      uniq := fun _ => Subtype.ext (funext fun i => Fin.elim0 i) }
  simp [term]

theorem step {v : Fin d → ℕ} {f : ℕ → ℝ} (k : ℕ) (h : Models v f) :
    Models (extend v k) (nest k f) := by
  intro N
  apply (splitFin N).hasSum_iff.mp
  unfold nest
  rw [sum_range]
  apply combine (g := fun i : Fin N => P 0 i.val ^ k * f i.val)
    (fun _ => term_pos _ _) (hasSum_fintype _)
  intro i
  apply ((h i.val).mul_left (P 0 i.val ^ k)).congr_fun
  intro m
  exact term_extend v m.val k i.val

theorem representation {w : ℕ} {f : ℕ → ℝ} (h : Nested w f) :
    ∃ (d : ℕ) (v : Fin d → ℕ), (∀ i, 0 < v i) ∧ (List.ofFn v).sum = w ∧ Models v f := by
  induction h with
  | empty => exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp, empty⟩
  | step k _ ih =>
    obtain ⟨d,v,hv,he,hm⟩ := ih
    refine ⟨d+1, extend v (k+1), ?_, by rw [list_extend, List.sum_append, he, List.sum_singleton], step _ hm⟩
    intro i
    rcases i.eq_castSucc_or_eq_last with ⟨j,rfl⟩ | rfl
    · simpa using hv j
    · simp

theorem ofFn (v : Fin d → ℕ) :
    value (List.ofFn v) = ∑' m : Tuple d, term v m.val := by
  suffices ∀ (s : List ℕ) (h : s.length = d), (∀ i, s.get i = v (Fin.cast h i)) →
      value s = ∑' m : Tuple d, term v m.val from
    this _ List.length_ofFn (List.get_ofFn v)
  intro s eq hv
  subst d
  have e : s.get = v := funext hv
  rw [value, e]

theorem value_empty : value [] = 1 := by
  let _ : Unique (Tuple 0) :=
    { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
      uniq := fun _ => Subtype.ext (funext fun i => Fin.elim0 i) }
  change (∑' m : Tuple 0, term (d := 0) ([] : List ℕ).get m.val) = _
  rw [(hasSum_unique _).tsum_eq]
  simp [term]

theorem nested_value {w : ℕ} {f : ℕ → ℝ} (r : ℕ) (h : Nested w f) :
    ∃ s : List ℕ, ((∀ k ∈ s, 0 < k) ∧ ∀ k, s.getLast? = some k → 2 ≤ k) ∧
      s.sum = r+w+2 ∧ value s = ∑' n, (P 0 ^ (r+2) * f) n := by
  obtain ⟨d,v,hv,he,hm⟩ := representation h
  refine ⟨List.ofFn (extend v (r+2)), ⟨?_,?_⟩, ?_, ?_⟩
  · simp only [list_extend, List.mem_append, List.mem_singleton, List.mem_ofFn]
    rintro k (⟨i,rfl⟩ | rfl)
    · exact hv i
    · omega
  · rw [list_extend]; simp
  · simp only [list_extend, List.sum_append, List.sum_singleton, he]; omega
  · rw [ofFn]
    apply HasSum.tsum_eq
    apply split.hasSum_iff.mp
    apply combine (fun _ => term_pos _ _) (nested_summable r h).hasSum
    intro n
    apply ((hm n).mul_left (P 0 n ^ (r+2))).congr_fun
    intro m
    exact term_extend v m.val (r+2) n

#print axioms nested_value
end HarmonicReduction.TupleSum
