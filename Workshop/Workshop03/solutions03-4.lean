import Mathlib

/-!
# Solutions 03 — Logic I
## Part 4 : Logical "Or"

[Lecture video (in French)](https://youtu.be/WZToIKSz0HQ)

Solutions to `workshop03-4.lean`.
-/


-- EXERCISE 1
-- 1.a Prove an "or" by hand!

-- SOLUTION

theorem exercise1a (x y : ℝ) (h : x = y) :
    (y ^ 3 = x ^ 3) ∨ (y ^ 3 = -x ^ 3) := by
  left
  rw [h]

-- 1.b Extract an "or" from a theorem.

theorem exercise1b (x y : ℝ) (h : y ^ 2 - x ^ 4 = 0) :
    (y = x ^ 2) ∨ (y = - x ^ 2) := by
  have h1 : y ^ 2 = (x ^ 2) ^ 2 := by
    rw [← sub_eq_zero]
    ring_nf
    exact h
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  exact h1


-- EXERCISE 2
-- Prove that if x=a or x=b,
-- then in either case (x-a)(x-b) = 0.

-- SOLUTION

theorem exercise2 (x a b : ℝ) (h : (x = a) ∨ (x = b)) :
    (x - a) * (x - b) = 0 := by
  rcases h with ha | hb
  -- First case (ha : x = a)
  · rw [ha]
    have haa : a - a = 0 := by ring
    rw [haa]
    rw [zero_mul]
  -- Second case (hb : x = b)
  · rw [hb]
    have hbb : b - b = 0 := by ring
    rw [hbb]
    rw [mul_zero]


-- EXERCISE 3
-- Here is a more abstract version of using "or",
-- called the "or elimination rule" in logic.
--   if P ∨ Q, P → R and Q → R, then R

-- SOLUTION

theorem exercise3 (P Q R : Prop) (h1 : P ∨ Q) (h2 : P → R) (h3 : Q → R) :
    R := by
  rcases h1 with hP | hQ
  -- First case (hP : P)
  · apply h2
    exact hP
  -- Second case (hQ : Q)
  · apply h3
    exact hQ


-- EXERCISE 4
-- Optional exercise: keep a cool head
-- and use pen and paper.

-- Recall that 'a * b * c' means '(a * b) * c'
-- But 'P ∨ Q ∨ R' means 'P ∨ (Q ∨ R)' (by convention)
-- Would it not be simpler to use the same grouping of parentheses?

-- SOLUTION

theorem exercise4 (a b c : ℝ) (h : a * b * c = 0) :
    (a = 0) ∨ (b = 0) ∨ (c = 0) := by
  -- Tip: first arrange the parentheses in the same way
  -- This makes the next steps easier
  rw [mul_assoc] at h
  have h1 : (a = 0) ∨ (b * c = 0) := mul_eq_zero.mp h
  rcases h1 with h2 | h3
  · left
    exact h2
  · have h4 : (b = 0) ∨ (c = 0) := mul_eq_zero.mp h3
    right
    exact h4
