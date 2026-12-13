import Mathlib

/-!
# Workshop 02 — Induction and Finite Sums
## Challenge : Induction and Finite Sums

Calculating sums.

Estimated time: 30 to 45 minutes
-/

-- Enable the ∑ and ∏ notation.
open scoped BigOperators


-- EXERCISE 1
-- Consider the sequence defined recursively by
--   u(0) = 0
--   u(n+1) = 3 u(n) + 2
-- 1.a Define the sequence u(n) in Lean
-- 1.b Calculate u(1), u(2), u(3), u(4) using Lean
-- 1.c Conjecture a closed formula for u(n) + 1.
-- 1.d State and prove the corresponding theorem using Lean.


-- EXERCISE 2
-- Prove the following identities:
-- 2.a a + 2 * a * b = a * (2 * b + 1)
-- 2.b x * y * x = y * x ^ 2
-- 2.c x ^ (n + 1) + x ^ n = (1 + x) * x ^ n

-- Use only the following lemmas:
-- add_xxx, mul_xxx, pow_xxx ...
-- Do not use automated calculation tactics:
-- norm_num, ring, simp, ...


-- EXERCISE 3
-- Prove the following theorems
-- without ever changing the final goal.
-- You may only modify hypotheses or add new ones.
-- Use 'have', 'congrArg', 'rw [...] at h' and 'exact'.
-- You may use 'norm_num' and 'ring'

theorem exercise3a (x y : ℝ)
    (h1 : x + y = 3) (h2 : x * y = 2) :
    x ^ 2 + y ^ 2 = 5 := by
  sorry

theorem exercise3b (x y : ℝ)
    (h1 : x ^ 2 = y ^ 2) (h2 : x + y = 4) :
    x = y := by
  sorry


-- EXERCISE 4
-- For a given natural number n, consider the sum
-- S(x,n) = 1 + 2*x + 3*x^2 + ... + (n+1)*x^n
-- The aim is to give a simple formula for S(x,n).
-- To avoid complications, we may assume x ∈ ℕ

-- 4.a Define a function S1 that calculates S(x,n) recursively.
-- 4.b Define a function S2 that calculates S(x,n) using a sum.
-- (Check that your two formulas agree)
-- Now fix x = 2.
-- 4.c Using either S1 or S2, prove the following formula by induction:
--   S(2,n) = n*2^(n+1) + 1
