import Mathlib

/-!
# Workshop 01 — Calculations and Identities
## Part 4 : Equalities (continued)

[Lecture video (in French)](https://youtu.be/J4vSNegtVd0)

Examples of equalities and substitution using 'rw'. Introducing 'calc' and 'have'.

Estimated time: 10 to 15 minutes
-/

-- LESSON
-- Use 'calc' to write out a sequence of calculations.
-- Each line of the calculation must be justified.
-- '_' (underscore) stands for the right-hand side of the previous line.

def n : ℕ := 3

def f (x : ℝ) : ℝ := x ^ n

theorem example1 (x : ℝ) :
    f (x + n) - f x = 9 * x ^ 2 + 27 * x + 27 := by
  calc
    -- 1. replace n with 3:
    f (x + n) - f x = f (x + 3) - f x := by rfl
    -- 2. replace f with its definition:
    _ = (x + 3) ^ 3 - x ^ 3 := by rfl
    -- 3. perform the algebraic calculation:
    _ = 9 * x ^ 2 + 27 * x + 27 := by ring

theorem example2 (u v : ℤ) (k : ℕ) (h : u = 1 - k * v) :
    (u + k * v) ^ k = 1 := by
  calc
    -- Replace u with 1 - k * v
    (u + k * v) ^ k = (1 - k * v + k * v) ^ k := by rw [h]
    -- Simplify the expression
    _ = 1 ^ k := by ring
    -- Finish the calculation
    _ = 1 := by norm_num


-- EXERCISE 1
-- Complete the proof by writing out the calculations with 'calc'.
-- Hint: first write the proof on paper

def g (x : ℝ) := x ^ 2 + x + 1

theorem exercise1 (x : ℝ) (n : ℤ) :
    g (x + n) - g (x - n) = 2 * n * (2 * x + 1) := by
  sorry


-- EXERCISE 2
-- Complete the proof by writing out the calculations with 'calc'.

theorem exercise2 (x y z : ℝ) (h1 : z ^ 2 = x ^ 2 + y ^ 2) (h2 : z = 2) :
    (x + y + z) ^ 2 = 2 * (x + 2) * (y + 2) := by
  sorry


-- LESSON
-- The 'have' tactic lets you state an intermediate result.
-- This result first appears as a subgoal to prove.
-- Once proved, it becomes a hypothesis for the rest of the proof.
-- Indentation delimits the proof of each intermediate result.

theorem example3 (a b x : ℝ)
    (h1 : a = x + 1) (h2 : b = x - 1) :
    (a + b) ^ 2 + (a - b) ^ 2 = 4 * x ^ 2 + 4 := by
  -- Calculating the sum
  have h3 : a + b = 2 * x := by
    rw [h1]
    rw [h2]
    ring
  -- Calculating the difference
  have h4 : a - b = 2 := by
    rw [h1]
    rw [h2]
    ring
  -- Using both results
  rw [h3]
  rw [h4]
  ring


-- EXERCISE 3
-- Complete the proof using intermediate results with 'have'.
-- Hint: 'unfold F' unfolds the definition of F.

def F (x : ℝ) := 2 * x + 1

def G (x : ℝ) := x ^ 2

theorem exercise3 (x : ℝ) :
    F (2 * x ^ 2) - G (2 * x) = 1 := by
  -- Calculating F (2 * x ^ 2)
  have h1 : F (2 * x ^ 2) = 4 * x ^ 2 + 1 := by
    unfold F
    sorry
  -- Calculating G (2 * x)
  have h2 : G (2 * x) = 4 * x ^ 2 := by
    sorry
  -- Finishing the calculation
  sorry


-- EXERCISE 4
-- Complete the proof using intermediate results with 'have'.

theorem exercise4 (a b : ℝ)
    (h1 : a + b = 5) (h2 : a * b = 6) :
    a ^ 3 + b ^ 3 = 35 := by
  -- An identity involving a + b and a * b
  have h3 : a ^ 3 + b ^ 3 =
      (a + b) * ((a + b) ^ 2 - 3 * (a * b)) := by
    sorry
  -- Calculating the second factor
  have h4 : (a + b) ^ 2 - 3 * (a * b) = 7 := by
    sorry
  -- Conclusion
  sorry
