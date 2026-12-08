import Mathlib

/-!
# Workshop 01 — Calculations and Identities
## Part 3 : Equalities

[Lecture video (in French)](https://youtu.be/Kw9Yoxb809g)

Examples of equalities and substitution using 'rfl' and 'rw'.

Estimated time: 10 to 15 minutes
-/

-- LESSON
-- 'rfl' (short for "reflexivity") can justify an obvious equality.

theorem example1 (x y : ℝ) :
    x + 2 * y = x + 2 * y := by
  rfl

def f (x : ℝ) := x ^ 2

theorem example2 (x : ℝ) :
    f (x + 1) = (x + 1) ^ 2 := by
  rfl

-- LESSON
-- In the calculations that follow, we will often try to transform the goal
-- until the two sides of the equality are identical.

-- LESSON
-- For an equality, 'rfl' checks whether the two sides are identical to Lean.
-- Example: x + y = y + x cannot be justified by 'rfl'.
-- 'rfl' therefore differs from 'norm_num' or 'ring',
-- which can justify more complex equalities,
-- but only for numerical or algebraic expressions.


-- EXERCISE 1

def f1 (x : ℝ) := x ^ 2 + 1

def f2 (x : ℝ) := 2 * x - 1

def f3 (t : ℝ) := t - 1

-- Complete the right-hand side of each equality below
-- and justify it with 'rfl'.

-- f1 (x + 1) = ...
-- f2 (x + 1) = ...
-- f3 (2 * t) = ... in terms of f2


-- LESSON
-- 'rw' (short for "rewrite") replaces an expression with an equal one
-- Example: if h : y = x + 1, the syntax is 'rw [h]'.
-- This transforms the goal by replacing y with x + 1 in it.
-- 'h' is a conventional name for a hypothesis; you can choose another name.

theorem example3 (x y : ℝ) (h : y = x + 1) :
    y ^ 2 = x ^ 2 + 2 * x + 1 := by
  -- Replace y with x + 1.
  rw [h]
  -- Finish the calculation.
  ring

theorem example4 (x : ℝ) (h : x = 2) :
    x ^ 10 = 1024 := by
  -- Replace x with 2.
  rw [h]
  -- Finish the calculation.
  norm_num


-- EXERCISE 2
-- Replace 'sorry' with a correct proof.

theorem exercise2a (x y : ℝ) (h : y = x ^ 2) :
    (y - 1) ^ 2 = x ^ 4 - 2 * x ^ 2 + 1 := by
  sorry

theorem exercise2b (x y z : ℝ) (h1 : y = x ^ 2) (h2 : z = y + 1) :
    z ^ 2 - y ^ 2 - 1 = 2 * x ^ 2 := by
  sorry

theorem exercise2c (u v : ℝ) (n : ℕ) (h1 : v = u ^ 2 + 2) (h2 : u = Real.sqrt 3) :
    v ^ n = 5 ^ n := by
  sorry


-- LESSON
-- If we have a hypothesis h of the form 'a = b', then 'rw [h]' replaces a with b in the goal.
-- To replace b with a, we can use 'rw [← h]'.
-- Type '\l' to obtain the left arrow ← (l for left).

theorem example5 (x y : ℝ) (h : y ^ 2 = x ^ 2 + 1) :
    (x ^ 2 + 1) ^ 2 = y ^ 4 := by
  rw [← h]
  ring


-- EXERCISE 3
-- Replace 'sorry' with a correct proof.

theorem exercise3a (x y : ℝ) (h : x + y = 3) :
    x ^ 2 + 2 * x * y + y ^ 2 = 3 ^ 2 := by
  -- Hint: replace the '3' in the goal.
  sorry

theorem exercise3b (x y z : ℝ)
    (h1 : y = z + 1) (h2 : y = x + 2) :
    (x + 2) ^ 2 = z ^ 2 + 2 * z + 1 := by
  sorry
