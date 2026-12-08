import Mathlib

/-!
# Solutions 01 — Calculations and Identities
## Part 1 : Algebraic Identities

[Solutions video (in French)](https://youtu.be/qQUVlUC9lnA)

Solutions to `workshop01-1.lean`.
-/

-- EXERCISE 1
-- 'sorry': temporarily leave a proof to be completed.
-- Your turn: replace 'sorry'

-- SOLUTION

theorem exercise1 (x y : ℝ) :
    (x + y) ^ 3 = x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 := by
  ring


-- EXERCISE 2
-- Write a statement 'exercise2' and a proof of the identity (x^2-y^2) = ...
-- Hint: type '\R' to obtain the symbol ℝ for the real numbers

-- SOLUTION

theorem exercise2 (x y : ℝ) :
    (x ^ 2 - y ^ 2) = (x - y) * (x + y) := by
  ring


-- EXERCISE 3
-- Try to prove this "theorem"!

-- SOLUTION

-- Proposed statement: (u + v) ^ 4 = u ^ 4 + v ^ 4.
-- False: for u = v = 1, the left-hand side is 16 and the right-hand side is 2.


-- EXERCISE 4
-- Complete the statement and provide the proof
-- theorem exercise4 (x : ℝ) (m n : ℕ) :
--    x ^ (m + n) = ...

-- SOLUTION

theorem exercise4 (x : ℝ) (m n : ℕ) :
    x ^ (m + n) = x ^ m * x ^ n := by
  ring


-- EXERCISE 5
-- Here are some correct statements. Check that the 'ring' tactic does not succeed
-- 5a : |x|^2 = x^2
-- 5b: x / x = 1 (even assuming x ≠ 0)

-- SOLUTION

-- Both statements are true, but 'ring' is not enough.
-- 5a: 'ring' does not handle absolute values.
-- 5b: 'ring' does not use the hypothesis x ≠ 0 to simplify x / x.
