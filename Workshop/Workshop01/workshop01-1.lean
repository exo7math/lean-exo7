import Mathlib

/-!
# Workshop 01 — Calculations and Identities
## Part 1 : Algebraic Identities

[Lecture video (in French)](https://youtu.be/K0Zv4JPp2o4)

First examples of algebraic calculations using 'ring'.

Estimated time: 5 to 10 minutes
-/

-- LESSON
-- Here is a first theorem in Lean

theorem example1 (a b : ℝ) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

-- After 'theorem' come the theorem name, the variables with their types,
-- then ':' and the statement to prove. The proof follows ':= by'.
-- Here, 'ring' proves an equality by algebraic calculation.

-- LESSON
-- InfoView: place the cursor after 'by' to see the initial goal,
-- then at the end of a line to see the result of that step.
-- '⊢': the goal to prove. 'No goals': no goals left to prove.


-- EXERCISE 1
-- 'sorry': temporarily leave a proof to be completed.
-- Your turn: replace 'sorry'

theorem exercise1 (x y : ℝ) :
    (x + y) ^ 3 = x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 := by
  sorry


-- EXERCISE 2
-- Write a statement 'exercise2' and a proof of the identity (x^2-y^2) = ...
-- Hint: type '\R' to obtain the symbol ℝ for the real numbers


-- LESSON
-- With 'sorry', Lean temporarily accepts a statement without checking that it is true.
-- Lean cannot verify a false statement:
--   you must first give it a correct statement,
--   then provide the proof.


-- EXERCISE 3
-- Try to prove this "theorem"!

theorem exercise3 (u v : ℝ) :
    (u + v) ^ 4 = u ^ 4 + v ^ 4 := by
  sorry


-- LESSON
-- The 'ring' tactic can prove algebraic or polynomial identities


-- EXERCISE 4
-- Complete the statement and provide the proof
-- theorem exercise4 (x : ℝ) (m n : ℕ) :
--    x ^ (m + n) = ...


-- LESSON
-- 'ring' can prove certain algebraic or polynomial identities,
-- but it has limitations


-- EXERCISE 5
-- Here are some correct statements. Check that the 'ring' tactic does not succeed
-- 5a : |x|^2 = x^2
-- 5b: x / x = 1 (even assuming x ≠ 0)
