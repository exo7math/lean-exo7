import Mathlib

/-!
# Workshop 02 — Induction and Finite Sums
## Part 5 : Calculating Sums

[Lecture video (in French)](https://youtu.be/n5wlnKrUnJc)

Calculating sums.

Estimated time: 10 to 15 minutes
-/

-- Enable the ∑ and ∏ notation.
open scoped BigOperators


-- LESSON
-- ∑ k ∈ Finset.range n, f k
-- represents f 0 + f 1 + ... + f (n - 1).
-- ∑ is the summation symbol sigma, obtained by typing '\sum' (and ∈ by typing '\in')
-- Finset.range n is the set of integers {0,1,2,..., n-1}
-- note that it stops at n-1 (rather than n)
-- f k denotes the value f(k) of a function applied to k,
-- note that ∑ first specifies the indices k, then the expression to sum


-- Here is the calculation of 0^2 + 1^2 + 2^2 + 3^2

theorem example1 :
    (∑ k ∈ Finset.range 4, (k ^ 2)) = 14 := by
  norm_num

-- #eval asks Lean to display the value (in InfoView's messages)

#eval (∑ k ∈ Finset.range 4, (k ^ 2))

-- the index k is in ℕ. If we calculate in ℤ, ℚ or ℝ, we need to specify this

#eval (∑ k ∈ Finset.range 4, (1 / (k + 1) : ℚ))


-- EXERCISE 1
-- 1.a Calculate 1 + 2 + 3 + ... + 10
-- 1.b Calculate 1 - 2 ^ 2 + 3 ^ 2 - 4 ^ 2 ... - 10 ^ 2


-- LESSON
-- There is an obvious but crucial identity:
--   the sum of the terms with indices from 0 to n
--   equals the sum of the terms with indices from 0 to n-1 plus f(n)
-- this is the theorem 'Finset.sum_range_succ'

theorem example2 (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), f k) =
    (∑ k ∈ Finset.range n, f k) + f n := by
  rw [Finset.sum_range_succ]


-- EXAMPLE
-- if we add the constant c a total of n times, we obtain n * c
-- an empty sum (when n=0) is 0 by definition

theorem example3 (c : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (c : ℝ)) = n * c := by
  induction n with
  | zero =>
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [ih]
    push_cast
    ring


-- EXERCISE 2
-- We want to show that 1 + 2 + ... + n = n(n+1)/2.
-- To avoid division, we multiply this identity by 2.
-- Prove the following theorem by induction:
-- 2 * (0 + 1 + ... + n) = n * (n + 1)


-- EXERCISE 3
-- State and prove the formula for the sum of a geometric sequence:
-- 1 + q + ... + q^n
-- Hint: state and prove a formula without a quotient!
