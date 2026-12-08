import Mathlib

/-!
# Solutions 01 — Calculations and Identities
## Part 4 : Equalities (continued)

[Solutions video (in French)](https://youtu.be/j6SwmfI7xXc)

Solutions to `workshop01-4.lean`.
-/

-- EXERCISE 1
-- Complete the proof by writing out the calculations with 'calc'.
-- Hint: first write the proof on paper

def g (x : ℝ) := x ^ 2 + x + 1

-- SOLUTION

theorem exercise1 (x : ℝ) (n : ℤ) :
    g (x + n) - g (x - n) = 2 * n * (2 * x + 1) := by
  calc
    g (x + n) - g (x - n)
      = (x + n) ^ 2 + (x + n) + 1 - ((x - n) ^ 2 + (x - n) + 1) := by rfl
    _ = 4 * n * x + 2 * n := by ring
    _ = 2 * n * (2 * x + 1) := by ring


-- EXERCISE 2
-- Complete the proof by writing out the calculations with 'calc'.

-- SOLUTION

theorem exercise2 (x y z : ℝ) (h1 : z ^ 2 = x ^ 2 + y ^ 2) (h2 : z = 2) :
    (x + y + z) ^ 2 = 2 * (x + 2) * (y + 2) := by
  calc
    -- replace z with its value
    (x + y + z) ^ 2 = (x + y + 2) ^ 2 := by rw [h2]
    -- Expand the square
    _ = x ^ 2 + y ^ 2 + 2 * x * y + 4 * x + 4 * y + 4 := by ring
    -- replace x^2 + y^2 with z^2
    _ = z ^ 2 + 2 * x * y + 4 * x + 4 * y + 4 := by rw [← h1]
    -- replace z with its value
    _ = 2 ^ 2 + 2 * x * y + 4 * x + 4 * y + 4 := by rw [h2]
    -- simplify
    _ = 2 * (x + 2) * (y + 2) := by ring


-- EXERCISE 3
-- Complete the proof using intermediate results with 'have'.
-- Hint: 'unfold F' unfolds the definition of F.

def F (x : ℝ) := 2 * x + 1

def G (x : ℝ) := x ^ 2

-- SOLUTION

theorem exercise3 (x : ℝ) :
    F (2 * x ^ 2) - G (2 * x) = 1 := by
  have h1 : F (2 * x ^ 2) = 4 * x ^ 2 + 1 := by
    unfold F
    ring
  have h2 : G (2 * x) = 4 * x ^ 2 := by
    unfold G
    ring
  rw [h1]
  rw [h2]
  ring


-- EXERCISE 4
-- Complete the proof using intermediate results with 'have'.

-- SOLUTION

theorem exercise4 (a b : ℝ)
    (h1 : a + b = 5) (h2 : a * b = 6) :
    a ^ 3 + b ^ 3 = 35 := by
  -- An identity involving a + b and a * b
  have h3 : a ^ 3 + b ^ 3 =
      (a + b) * ((a + b) ^ 2 - 3 * (a * b)) := by
    ring
  -- Calculating the second factor
  have h4 : (a + b) ^ 2 - 3 * (a * b) = 7 := by
    rw [h1, h2]
    norm_num
  -- Conclusion
  rw [h3, h4, h1]
  norm_num
