import Mathlib

/-!
# Solutions 02 — Induction and Finite Sums
## Part 5 : Calculating Sums

[Solutions video (in French)](https://youtu.be/rqGLMlWQDGY)

Solutions to `workshop02-5.lean`.
-/

-- Enable the ∑ and ∏ notation.
open scoped BigOperators


-- EXERCISE 1
-- 1.a Calculate 1 + 2 + 3 + ... + 10
-- 1.b Calculate 1 - 2 ^ 2 + 3 ^ 2 - 4 ^ 2 ... - 10 ^ 2

-- SOLUTION

#eval (∑ k ∈ Finset.range 11, k)

theorem exercise1a :
    (∑ k ∈ Finset.range 11, k) = 55 := by
  norm_num

#eval ( ∑ k ∈ Finset.range 11, ((- 1) ^ (k + 1) * k ^ 2 : ℤ) )

theorem exercise1b :
    (∑ k ∈ Finset.range 11, ((- 1) ^ (k + 1) * k ^ 2) : ℤ) = -55 := by
  norm_num


-- EXERCISE 2
-- We want to show that 1 + 2 + ... + n = n(n+1)/2.
-- To avoid division, we multiply this identity by 2.
-- Prove the following theorem by induction:
-- 2 * (0 + 1 + ... + n) = n * (n + 1)

-- SOLUTION

theorem exercise2 (n : ℕ) :
    2 * (∑ k ∈ Finset.range (n+1), k) = n * (n + 1) := by
  induction n with
  | zero =>
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [mul_add]
    rw [ih]
    ring_nf


-- EXERCISE 3
-- State and prove the formula for the sum of a geometric sequence:
-- 1 + q + ... + q^n
-- Hint: state and prove a formula without a quotient!

-- SOLUTION

theorem exercise3 (q : ℝ) (n : ℕ) :
    (1 - q) * (∑ k ∈ Finset.range (n + 1), (q ^ k)) = 1 - q ^ (n + 1) := by
  induction n with
  | zero =>
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [mul_add]
    rw [ih]
    ring
