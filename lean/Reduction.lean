import Std

/-!
# Consecutive harmonic products, algebraic part

Use zero-based series indices n. In the sequence ring, p i = 1/(n+i+1)
and h i = H_(n+i). The proof below works in any commutative ring with
the same difference identities. Low is an inductive certificate, not
an axiom about infinite sums. A separate argument interprets it.
-/

namespace HarmonicReduction
open Lean.Grind
attribute [local instance] Semiring.natCast

structure System (R : Type) [CommRing R] where
  p : Nat → R
  h : Nat → R
  step (i : Nat) : h (i+1) = h i + p i
  apart (i k : Nat) :
    p i - p (i+(k+1)) = (Nat.cast (k+1) : R) * (p i * p (i+(k+1)))

variable {R : Type} [CommRing R] (s : System R)

/-- A product of shifted harmonic numbers. -/
def word : List Nat → R
  | [] => 1
  | i :: l => s.h i * word l

/-- Consecutive reciprocal factors, with k+1 factors. -/
def poles (a : Nat) : Nat → R
  | 0 => s.p a
  | k+1 => s.p a * poles (a+1) k

def fact (R : Type) [CommRing R] : Nat → R
  | 0 => 1
  | n+1 => (Nat.cast (n+1) : R) * fact R n

/-- The only summands admitted as generators are convergent Euler sums
and differences of translates of a term going to zero. -/
inductive Low : Nat → R → Prop
  | zero {w} : Low w 0
  | add {w x y} : Low w x → Low w y → Low w (x+y)
  | sub {w x y} : Low w x → Low w y → Low w (x-y)
  | mono {w v x} : Low w x → w ≤ v → Low v x
  | cancel {w x} (k : Nat) : Low w ((Nat.cast (k+1) : R) * x) → Low w x
  | euler {w} (r d : Nat) : r+d+2 ≤ w → Low w (s.p 0 ^ (r+2) * s.h 0 ^ d)
  | shift {w} (j a b : Nat) :
      Low w (s.p j * (s.h j ^ a * s.h (j+1) ^ b) -
        s.p 0 * (s.h 0 ^ a * s.h 1 ^ b))

variable {s}

private theorem castLow {w : Nat} {x y : R} (hx : Low s w x) (e : y = x) :
    Low s w y := e.symm ▸ hx

private theorem negLow {w : Nat} {x : R} (hx : Low s w x) :
    Low s w (-x) := castLow (Low.sub .zero hx) (by grind)

variable (s)

private theorem mixed (r a b w : Nat) (hw : r+a+b+2 ≤ w) :
    Low s w (s.p 0 ^ (r+2) * s.h 0 ^ a * s.h 1 ^ b) := by
  induction b generalizing r a with
  | zero =>
    rw [Semiring.pow_zero, Semiring.mul_one]
    exact .euler r a (by omega)
  | succ b ih =>
    apply castLow ((ih r (a+1) (by omega)).add (ih (r+1) a (by omega)))
    rw [Semiring.pow_succ (s.h 1), Semiring.pow_succ (s.h 0),
        show r+1+2 = r+2+1 by omega, Semiring.pow_succ (s.p 0) (r+2),
        s.step 0]
    grind

/-- Changing a factor H_n to H_(n+1) in the simple-pole term costs
one extra reciprocal. This also treats the extreme cases a=0 and b=0. -/
private theorem toPlain (a b w : Nat) (hw : a+b+1 ≤ w) :
    Low s w (s.p 0 * (s.h 0 ^ a * s.h 1 ^ b) - s.p 0 * s.h 0 ^ (a+b)) := by
  induction b generalizing a with
  | zero =>
    rw [Semiring.pow_zero, Semiring.mul_one, Nat.add_zero]
    exact castLow .zero (by grind)
  | succ b ih =>
    apply castLow ((ih (a+1) (by omega)).add (mixed s 0 a b w (by omega)))
    rw [show a+(b+1) = a+1+b by omega, Semiring.pow_succ (s.h 1),
        Semiring.pow_succ (s.h 0) a, s.step 0]
    grind

/-- Number of numerator factors that miss the pole at j. -/
def count (j : Nat) : List Nat → Nat
  | [] => 0
  | i :: l => if i ≤ j then count j l + 1 else count j l

theorem count_le (j : Nat) (l : List Nat) : count j l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons i l ih => simp only [count, List.length_cons]; split <;> omega

private theorem word_append (l t : List Nat) :
    word s (l ++ t) = word s l * word s t := by
  induction l with
  | nil => simp only [List.nil_append, word, Semiring.one_mul]
  | cons i l ih => simp only [List.cons_append, word, ih, Semiring.mul_assoc]

def AtPole (j : Nat) (l : List Nat) : R :=
  s.h j ^ count j l * s.h (j+1) ^ (l.length - count j l)

def Canon (j : Nat) (l : List Nat) : R :=
  s.h 0 ^ count j l * s.h 1 ^ (l.length - count j l)

private theorem at_cons (j i : Nat) (l : List Nat) :
    AtPole s j (i :: l) = s.h (if i ≤ j then j else j+1) * AtPole s j l := by
  have t := count_le j l
  simp only [AtPole, count, List.length_cons]
  split
  · rw [Nat.succ_sub_succ_eq_sub, Semiring.pow_succ]
    grind
  · rw [show l.length+1-count j l = l.length-count j l+1 by omega,
        Semiring.pow_succ]
    grind

/-- An anchored numerator may be evaluated with only the two neighboring
harmonic shifts. This definition is unfolded in the induction below. -/
def Anchors (d : Nat) : Prop :=
  ∀ (l : List Nat), l.length = d → ∀ j,
    Low s d (s.p j * word s l - s.p 0 * Canon s j l)

private theorem coarse {d : Nat} (ih : Anchors s d)
    (l : List Nat) (hl : l.length = d) (j : Nat) :
    Low s (d+1) (s.p j * word s l - s.p 0 * s.h 0 ^ d) := by
  have hd := count_le j l
  have t := toPlain s (count j l) (l.length-count j l) (d+1) (by omega)
  rw [show count j l + (l.length-count j l) = d by omega] at t
  apply castLow (((ih l hl j).mono (v := d+1) (by omega)).add t)
  unfold Canon
  grind

private theorem twoPoles {d : Nat} (ih : Anchors s d)
    (l : List Nat) (hl : l.length = d) (i j : Nat) (hne : i ≠ j) :
    Low s (d+1) (s.p i * s.p j * word s l) := by
  have forward : ∀ x k : Nat,
      Low s (d+1) (s.p x * s.p (x+(k+1)) * word s l) := by
    intro x k
    apply Low.cancel k
    apply castLow ((coarse s ih l hl x).sub (coarse s ih l hl (x+(k+1))))
    rw [← Semiring.mul_assoc (Nat.cast (k+1) : R), ← s.apart]
    grind
  by_cases he : i < j
  · rw [show j = i + ((j-i-1)+1) by omega]
    apply forward
  · rw [CommRing.mul_comm (s.p i), show i = j + ((i-j-1)+1) by omega]
    apply forward

private theorem slide {d : Nat} (ih : Anchors s d)
    (l : List Nat) (hl : l.length = d) (j a b : Nat)
    (hab : a ≤ b) (avoid : b ≤ j ∨ j < a) :
    Low s (d+1) (s.p j * (s.h b - s.h a) * word s l) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact castLow .zero (by grind)
  | succ b ind =>
    by_cases eq : a = b+1
    · subst a
      exact castLow .zero (by grind)
    · apply castLow ((ind (by omega) (by omega)).add
        (twoPoles s ih l hl j b (by omega)))
      rw [s.step b]
      grind

private theorem replaceOne {d : Nat} (ih : Anchors s d)
    (l : List Nat) (hl : l.length = d) (j i : Nat) :
    Low s (d+1) (s.p j * (s.h i - s.h (if i ≤ j then j else j+1)) * word s l) := by
  split
  · apply castLow (negLow (slide s ih l hl j i j (by omega) (by omega)))
    grind
  · exact slide s ih l hl j (j+1) i (by omega) (by omega)

private theorem clipWord {d : Nat} (ih : Anchors s d) (j : Nat)
    (l pre : List Nat) (hl : l.length + pre.length = d+1) :
    Low s (d+1) (s.p j * (word s l - AtPole s j l) * word s pre) := by
  induction l generalizing pre with
  | nil =>
    simp only [word, AtPole, count, List.length_nil, Nat.sub_zero, Semiring.pow_zero]
    exact castLow .zero (by grind)
  | cons i l ind =>
    simp only [List.length_cons] at hl
    have t := replaceOne s ih (l ++ pre) (by rw [List.length_append]; omega) j i
    let u := if i ≤ j then j else j+1
    have other := ind (u :: pre) (by rw [List.length_cons]; omega)
    rw [word_append] at t
    rw [word] at other
    apply castLow (t.add other)
    rw [word, at_cons]
    unfold u
    grind

theorem anchor (d : Nat) : Anchors s d := by
  induction d with
  | zero =>
    intro l hl j
    have e := List.eq_nil_of_length_eq_zero hl
    subst l
    simpa only [word, Canon, count, List.length_nil, Nat.sub_zero,
      Semiring.pow_zero, Semiring.mul_one] using (Low.shift (s := s) (w := 0) j 0 0)
  | succ d ih =>
    intro l hl j
    have t := clipWord s ih j l [] (by simp only [List.length_nil, Nat.add_zero, hl])
    rw [word, Semiring.mul_one] at t
    apply castLow (t.add (.shift j (count j l) (l.length-count j l)))
    unfold AtPole Canon
    grind

/-- The list a+1,...,a+N in ascending order. -/
def run (a : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (a+1) :: run (a+1) n

theorem run_length (a n : Nat) : (run a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [run, List.length_cons, ih]

theorem count_run (a n j : Nat) : count j (run a n) = min n (j-a) := by
  induction n generalizing a with
  | zero => simp [run, count]
  | succ n ih =>
    simp only [run, count, ih]
    split <;> omega

theorem poles_last (a k : Nat) :
    poles s a (k+1) = poles s a k * s.p (a+(k+1)) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [poles, ih, poles]
    rw [show a+1+(k+1) = a+(k+1+1) by omega, Semiring.mul_assoc]

private theorem poles_diff (a k : Nat) :
    (Nat.cast (k+1) : R) * poles s a (k+1) = poles s a k - poles s (a+1) k := by
  cases k with
  | zero => exact (s.apart a 0).symm
  | succ k =>
    rw [poles, poles_last s (a+1) k, poles,
        show a+1+(k+1) = a+(k+1+1) by omega]
    have eq := s.apart a (k+1)
    grind

/-- Iterated finite differences compute the leading numerator without
a binomial expansion. The ambient bound N is kept fixed at every step. -/
theorem block (N a k : Nat) (hak : a+k ≤ N) :
    Low s N (fact R k * poles s a k * word s (run 0 N) -
      s.p 0 ^ (k+1) * (s.h 0 ^ a * s.h 1 ^ (N-(a+k)))) := by
  induction k generalizing a with
  | zero =>
    have t := anchor s N (run 0 N) (run_length 0 N) a
    rw [Canon, count_run, Nat.sub_zero, Nat.min_eq_right (by omega : a ≤ N),
        run_length] at t
    simpa only [fact, poles, Semiring.one_mul, Semiring.pow_succ,
      Semiring.pow_zero, Nat.add_zero] using t
  | succ k ih =>
    apply castLow ((ih a (by omega)).sub (ih (a+1) (by omega)))
    rw [fact, Semiring.mul_assoc (Nat.cast (k+1) : R) (fact R k),
        CommRing.mul_comm (Nat.cast (k+1) : R) (fact R k * poles s a (k+1)),
        Semiring.mul_assoc (fact R k) (poles s a (k+1)),
        CommRing.mul_comm (poles s a (k+1)), poles_diff]
    rw [show N-(a+k) = N-(a+(k+1))+1 by omega,
        show N-(a+1+k) = N-(a+(k+1)) by omega,
        Semiring.pow_succ (s.p 0) (k+1), Semiring.pow_succ (s.h 0) a,
        Semiring.pow_succ (s.h 1) (N-(a+(k+1)))]
    rw [s.step 0]
    grind

def summand (q : Nat) := poles s 0 q * word s (run 0 (q+1))

/-- Main certificate: q! times the original summand minus H_(n+1)/(n+1)^(q+1)
is a finite linear combination of lower Euler terms and telescoping terms. -/
theorem leading (q : Nat) :
    Low s (q+1) (fact R q * summand s q - s.p 0 ^ (q+1) * s.h 1) := by
  have t := block s (q+1) 0 q (by omega)
  rw [show q+1-(0+q) = 1 by omega, Semiring.pow_zero,
      Semiring.pow_succ (s.h 1) 0, Semiring.pow_zero, Semiring.one_mul,
      Semiring.one_mul, Semiring.mul_assoc (fact R q)] at t
  exact t

#print axioms leading

end HarmonicReduction
