import Mathlib

/-!
# Solutions 01 — Calculations and Identities
## Part 3 : Equalities

[Solutions video (in French)](https://youtu.be/sYM3ELEfPKs)

Solutions to `workshop01-3.lean`.
-/

-- EXERCISE 1

def f1 (x : ℝ) := x ^ 2 + 1

def f2 (x : ℝ) := 2 * x - 1

def f3 (t : ℝ) := t - 1

-- Complete the right-hand side of each equality below
-- and justify it with 'rfl'.

-- f1 (x + 1) = ...
-- f2 (x + 1) = ...
-- f3 (2 * t) = ... in terms of f2

-- SOLUTION

theorem exercise1a (x : ℝ) :
    f1 (x + 1) = (x + 1) ^ 2 + 1 := by
  rfl

theorem exercise1b (x : ℝ) :
    f2 (x + 1) = 2 * (x + 1) - 1 := by
  rfl

theorem exercise1c (t : ℝ) :
    f3 (2 * t) = f2 t := by
  rfl


-- EXERCISE 2
-- Replace 'sorry' with a correct proof.

-- SOLUTION

theorem exercise2a (x y : ℝ) (h : y = x ^ 2) :
    (y - 1) ^ 2 = x ^ 4 - 2 * x ^ 2 + 1 := by
  rw [h]
  ring

theorem exercise2b (x y z : ℝ) (h1 : y = x ^ 2) (h2 : z = y + 1) :
    z ^ 2 - y ^ 2 - 1 = 2 * x ^ 2 := by
  rw [h2]
  rw [h1]
  ring

theorem exercise2c (u v : ℝ) (n : ℕ) (h1 : v = u ^ 2 + 2) (h2 : u = Real.sqrt 3) :
    v ^ n = 5 ^ n := by
  -- First eliminate u and v.
  rw [h1]
  rw [h2]
  norm_num


-- EXERCISE 3
-- Replace 'sorry' with a correct proof.

-- SOLUTION

theorem exercise3a (x y : ℝ) (h : x + y = 3) :
    x ^ 2 + 2 * x * y + y ^ 2 = 3 ^ 2 := by
  rw [← h]  -- Replace 3 with x + y.
  ring

theorem exercise3b (x y z : ℝ)
    (h1 : y = z + 1) (h2 : y = x + 2) :
    (x + 2) ^ 2 = z ^ 2 + 2 * z + 1 := by
  rw [← h2]  -- Replace x + 2.
  rw [h1]    -- Then replace y.
  ring
