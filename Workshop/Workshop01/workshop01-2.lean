import Mathlib

/-!
# Workshop 01 — Calculations and Identities
## Part 2 : Numerical Identities

[Lecture video (in French)](https://youtu.be/OBWOx6FEiCc)

Examples of numerical calculations using 'norm_num'.

Estimated time: 5 to 10 minutes
-/

-- LESSON
-- 'norm_num' can justify a numerical calculation

theorem example1 :
    (-2 : ℤ) + 5 = 3 := by
  norm_num

theorem example2 :
    (1 / 2 : ℚ) + 1 / 3 + 1 / 4 = 13 / 12 := by
  norm_num

-- LESSON
-- You can specify the type of the numbers you are working with,
-- for example by writing '(-2 : ℤ)' or '(1 / 2 : ℚ)'.
-- Lean can also infer the type of the numbers from the context.
-- Examples:
--   Real.sqrt 2 (for the real number that is the square root of 2),
--   1 + Complex.I (for the complex number 1 + i)


-- EXERCISE 1
-- Perform the following calculations and have Lean verify them.
-- (-2) to the power of 5
-- (3/2)^2 - (1/4)^2
-- square root of (3^2 + 4^2)
-- i^2


-- LESSON
-- 'def': define a number or a function.
-- Example: 'def f (x : ℝ) : ℝ := x + 1'.
-- Type '\N', '\Z', '\Q', '\R', '\C' to obtain the symbols ℕ, ℤ, ℚ, ℝ, ℂ
-- You can obtain the type of an expression with the `#check` command,
-- and more information with `#print`.
-- Place the cursor on the command to read its output in the InfoView.


-- EXERCISE 2
-- Determine the types of the following expressions:

def x := -5

def y := (2 : ℚ) / 3

def z := (1 + Complex.I) ^ 2

def f (x : ℝ) : ℝ := x + 1

def g (n : ℤ) : ℤ := n ^ 2 + 1
