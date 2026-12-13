import Mathlib

/-!
# Solutions 02 — Induction and Finite Sums
## Challenge : Induction and Finite Sums

Solutions to `workshop02-challenge.lean`.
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

-- SOLUTION

-- 1.a

def u : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * u n + 2

-- 1.b

#eval u 0 + 1
#eval u 1 + 1
#eval u 2 + 1
#eval u 3 + 1
#eval u 4 + 1

-- 1.c
-- Conjecture u(n) + 1 = 3 ^ n

-- 1.d

theorem exercise1 (n : ℕ) :
    u n + 1 = 3 ^ n := by
  induction n with
  | zero =>
    unfold u
    norm_num
  | succ n ih =>
    unfold u
    have hu : 3 * u n + 2 + 1 = 3 * (u n + 1) := by ring
    rw [hu]
    rw [ih]
    rw [mul_comm, pow_succ]


-- EXERCISE 2
-- Prove the following identities:
-- 2.a a + 2 * a * b = a * (2 * b + 1)
-- 2.b x * y * x = y * x ^ 2
-- 2.c x ^ (n + 1) + x ^ n = (1 + x) * x ^ n

-- Use only the following lemmas:
-- add_xxx, mul_xxx, pow_xxx ...
-- Do not use automated calculation tactics:
-- norm_num, ring, simp, ...

-- SOLUTION

theorem exercise2a (a b : ℝ) :
    a + 2 * a * b = a * (2 * b + 1) := by
  -- on the right-hand side
  rw [mul_add, mul_one]
  rw [add_comm _ a, ← mul_assoc a]
  rw [mul_comm a 2]

theorem exercise2b (x y : ℝ) :
    x * y * x = y * x ^ 2 := by
  rw [mul_comm, ← mul_assoc, pow_two, mul_comm]

theorem exercise2c (x : ℝ) (n : ℕ) :
    x ^ (n + 1) + x ^ n = (1 + x) * x ^ n := by
  -- on the left-hand side
  rw [pow_succ, add_comm, mul_comm]
  -- on the right-hand side
  rw [add_mul, one_mul]


-- EXERCISE 3
-- Prove the following theorems
-- without ever changing the final goal.
-- You may only modify hypotheses or add new ones.
-- Use 'have', 'congrArg', 'rw [...] at h' and 'exact'.
-- You may use 'norm_num' and 'ring'

-- SOLUTION

theorem exercise3a (x y : ℝ)
    (h1 : x + y = 3) (h2 : x * y = 2) :
    x ^ 2 + y ^ 2 = 5 := by
  -- work on h1
  have h3 : (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
  rw [h1] at h3
  rw [h2] at h3
  let f (x : ℝ) : ℝ := x - 4
  have h4 := congrArg f h3
  unfold f at h4
  ring_nf at h4
  exact h4.symm


theorem exercise3b (x y : ℝ)
    (h1 : x ^ 2 = y ^ 2) (h2 : x + y = 4) :
    x = y := by
  have h3 : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
  rw [h2] at h3
  rw [h1] at h3
  let f (x : ℝ) : ℝ := x / 4
  have h4 := congrArg f h3
  unfold f at h4
  norm_num at h4
  let g (x : ℝ) : ℝ := x + y
  have h5 := congrArg g h4
  unfold g at h5
  ring_nf at h5
  exact h5.symm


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

-- SOLUTION

-- 4.a

def S1 (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => S1 x n + (n + 2) * x ^ (n + 1)

-- 4.b

def f (x : ℕ) (k : ℕ) := (k + 1) * x ^ k
def S2 (x : ℕ) (n : ℕ) :=
  (∑ k ∈ Finset.range (n + 1), (f x k))

-- Let us compare our formulas at x = 2, for example

#eval (S1 2 0 = S2 2 0)
#eval (S1 2 1 = S2 2 1)
#eval (S1 2 2 = S2 2 2)
#eval (S1 2 3 = S2 2 3)


-- 4.c
-- Using S1

theorem exercise4cS1 (n : ℕ) :
    S1 2 n = n * 2 ^ (n + 1) + 1 := by
  induction n with
  | zero =>
    unfold S1
    norm_num
  | succ n ih =>
    unfold S1
    rw [ih]
    ring

-- Using S2

theorem exercise4cS2 (n : ℕ) :
    S2 2 n = n * 2 ^ (n + 1) + 1 := by
  induction n with
  | zero =>
    unfold S2
    unfold f
    norm_num
  | succ n ih =>
    unfold S2
    rw [Finset.sum_range_succ]
    rw [← S2]
    rw [ih]
    unfold f
    ring
