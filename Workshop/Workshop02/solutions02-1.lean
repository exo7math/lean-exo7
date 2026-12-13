import Mathlib

/-!
# Solutions 02 — Induction and Finite Sums
## Part 1 : Induction

[Solutions video (in French)](https://youtu.be/0at9-DLSjO0)

Solutions to `workshop02-1.lean`.
-/

-- EXERCISE 1
-- Complete the proof of the result by induction

-- SOLUTION

theorem exercise1 (n : ℕ) :
    30 ^ n = 2 ^ n * 3 ^ n * 5 ^ n := by
  -- proof by induction on n
  induction n with
  -- case n = 0
  | zero =>
    ring
  -- case n + 1, assuming ih: the formula holds at n
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    rw [ih]
    ring


-- EXERCISE 2
-- Show by induction that exp(n x) = (exp x)^n
-- Hints:
--   exp(x) is written as Real.exp x,
--   exp(a+b) = exp(a)*exp(b) is the theorem Real.exp_add
--   You can use exp(0) = 1: Real.exp_zero
--   On the line after '| succ n ih =>', write 'push_cast'

-- SOLUTION

theorem exercise2 (x : ℝ) (n : ℕ) :
    Real.exp (n * x) = (Real.exp x) ^ n := by
  induction n with
  | zero =>
    norm_num
  | succ n ih =>
    push_cast
    have h : (n + 1) * x = n * x + x := by ring
    rw [h]
    rw [Real.exp_add]
    rw [ih]
    ring
