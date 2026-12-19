import Mathlib

/-!
# Workshop 03 — Logic I
## Part 4 : Logical "Or"

[Lecture video (in French)](https://youtu.be/WZToIKSz0HQ)

Estimated time: 10 to 15 minutes
-/


-- LESSON
-- If P and Q are propositions, the new proposition
--   "P or Q"
-- is true if P is true or Q is true.
-- In maths, "or" is inclusive: both propositions can be true.

-- In logic and in Lean, "or" is written "∨" (\or).

-- Building an "or" is easy.
-- To prove "P ∨ Q", prove either P or Q
-- Use 'left'/'right' to tell Lean which side you want to prove


theorem example1 (n : ℕ) (h : n ≥ 10) :
    (n ^ 2 ≤ 16) ∨ (n ^ 2 ≥ 25) := by
  -- focus only on the right-hand side:
  right
  -- the proof is immediate:
  nlinarith

-- LESSON
-- Some theorems naturally provide an "or"

-- A product is zero if and only if one of its factors is zero:
-- x * y = 0 ↔ x = 0 ∨ y = 0 : mul_eq_zero

-- Two squares are equal if and only if
-- the numbers are equal or opposite:
-- x ^ 2 = y ^ 2 ↔ x = y ∨ x = -y : sq_eq_sq_iff_eq_or_eq_neg

-- Two real numbers with the same absolute value are equal or opposite.
-- |x| = |y| ↔ x = y ∨ x = -y : abs_eq_abs

-- LESSON
-- 'rw' can also replace a proposition
-- with an equivalent proposition.
-- For example:
--   a - b = 0 ↔ a = b : sub_eq_zero
-- Thus 'rw [sub_eq_zero]' replaces 'a - b = 0' with 'a = b'.
-- This works in the goal or in a hypothesis,
-- even inside an "and" or an "or".

-- More generally, if 'h : P ↔ Q',
-- then rw [h] replaces P with Q in the goal,
-- and rw [← h] replaces Q with P.

theorem example2 (a b : ℝ) (h : (a - 2) * (b - 3) = 0) :
    (a = 2) ∨ (b = 3) := by
  -- rewrite h using the equivalence 'mul_eq_zero'
  rw [mul_eq_zero] at h
  rw [sub_eq_zero, sub_eq_zero] at h
  exact h


-- EXERCISE 1
-- 1.a Prove an "or" by hand!
theorem exercise1a (x y : ℝ) (h : x = y) :
    (y ^ 3 = x ^ 3) ∨ (y ^ 3 = -x ^ 3) := by
  sorry

-- 1.b Extract an "or" from a theorem.
theorem exercise1b (x y : ℝ) (h : y ^ 2 - x ^ 4 = 0) :
    (y = x ^ 2) ∨ (y = - x ^ 2) := by
  sorry


-- LESSON
-- How do we use an "or"?
-- This is a little harder!
-- We must prove the same goal in both cases.
-- Use 'rcases' to split the proof into two subproofs,
-- one for each case of the "or"

theorem example3 (x : ℝ) (h : (x = 2) ∨ (x = -2)) :
    x ^ 2 = 4 := by
  rcases h with h1 | h2
  -- First case (h1 : x = 2): prove x ^ 2 = 4
  · rw [h1]
    norm_num
  -- Second case (h2 : x = -2): also prove x ^ 2 = 4
  · rw [h2]
    norm_num

-- LESSON
-- blocks start with '·' and are delimited by indentation,
-- everything done in a block stays in that block,
-- when moving to the next block, the previous block's local hypotheses disappear.


-- EXERCISE 2
-- Prove that if x=a or x=b,
-- then in either case (x-a)(x-b) = 0.

theorem exercise2 (x a b : ℝ) (h : (x = a) ∨ (x = b)) :
    (x - a) * (x - b) = 0 := by
  sorry

-- EXERCISE 3
-- Here is a more abstract version of using "or",
-- called the "or elimination rule" in logic.
--   if P ∨ Q, P → R and Q → R, then R

theorem exercise3 (P Q R : Prop) (h1 : P ∨ Q) (h2 : P → R) (h3 : Q → R) :
    R := by
  sorry

-- EXERCISE 4
-- Optional exercise: keep a cool head
-- and use pen and paper.

-- Recall that 'a * b * c' means '(a * b) * c'
-- But 'P ∨ Q ∨ R' means 'P ∨ (Q ∨ R)' (by convention)
-- Would it not be simpler to use the same grouping of parentheses?

theorem exercise4 (a b c : ℝ) (h : a * b * c = 0) :
    (a = 0) ∨ (b = 0) ∨ (c = 0) := by
  sorry
