import Mathlib

/-!
# Solutions 01 — Calculations and Identities
## Part 2 : Numerical Identities

[Solutions video (in French)](https://youtu.be/9ftjBTvn7Uo)

Solutions to `workshop01-2.lean`.
-/

-- EXERCISE 1
-- Perform the following calculations and have Lean verify them.
-- (-2) to the power of 5
-- (3/2)^2 - (1/4)^2
-- square root of (3^2 + 4^2)
-- i^2

-- SOLUTION

theorem exercise1a :
    (-2 : ℤ) ^ 5 = -32 := by
  norm_num

theorem exercise1b :
    (3 / 2 : ℚ) ^ 2 - (1 / 4) ^ 2 = 35 / 16 := by
  norm_num

theorem exercise1c :
    Real.sqrt (3 ^ 2 + 4 ^ 2) = 5 := by
  norm_num

theorem exercise1d :
    Complex.I ^ 2 = -1 := by
  norm_num


-- EXERCISE 2
-- Determine the types of the following expressions:

def x := -5

def y := (2 : ℚ) / 3

def z := (1 + Complex.I) ^ 2

def f (x : ℝ) : ℝ := x + 1

def g (n : ℤ) : ℤ := n ^ 2 + 1

-- SOLUTION

#check x
#check y
#check z
#check f
#check g

-- x : ℤ
-- y : ℚ
-- z : ℂ
-- f : ℝ → ℝ
-- g : ℤ → ℤ
