import Mathlib

/-!
# Workshop 02 — Induction and Finite Sums
## Part 1 : Induction

[Lecture video (in French)](https://youtu.be/0GamATMJCPQ)

How to write an induction proof using 'induction'.

Estimated time: 5 to 10 minutes
-/

-- LESSON
-- 'induction' lets you write a proof by induction
-- induction n with: start an induction on n
-- | zero =>: provide a proof of the base case
-- | succ n ih =>: inductive step:
-- assume that the formula holds at n,
-- this formula is stored in the induction hypothesis 'ih'
-- we must prove it at n+1 ('succ n')
-- we will need pow_succ a: a^(n+1) = a^n * a

theorem example1 (x : ℝ) (n : ℕ) :
    2 ^ n * x ^ n = (2 * x) ^ n := by
  -- proof by induction on n
  induction n with
  -- case n = 0
  | zero =>
    -- we must prove the formula at n = 0
    rw  [pow_zero, pow_zero, pow_zero, mul_one] -- ignore this for now
  -- case n + 1, assuming ih: the formula holds at n
  | succ n ih =>
    -- we must prove the formula at n + 1
    -- ih is the induction hypothesis (the formula at n)
    rw [pow_succ, pow_succ, pow_succ]
    rw [← ih]
    -- Rearrange the products
    -- Ignore this for now
    rw [mul_assoc (2 ^n), mul_assoc (2 ^n)]
    rw [mul_comm 2, mul_comm 2 x , ← mul_assoc (x ^n)]


-- An induction proof therefore has two subgoals to prove.
-- The base-case subgoal (the formula at n = 0) is often very easy.
-- The inductive-step subgoal.
-- For this second case, look carefully at InfoView
-- by moving your cursor just after '| succ n ih =>'
-- A new hypothesis 'ih' appears
-- this is your induction hypothesis
--   ih : 2 ^ n * x ^ n = (2 * x) ^ n
-- and the new subgoal is to prove the formula at n+1,
-- here:
--    ⊢ 2 ^ (n + 1) * x ^ (n + 1) = (2 * x) ^ (n + 1)
-- the proof then mainly consists of transforming (2 * x)^(n+1)
-- into (2 * x) ^ n * (2 * x) to apply the induction hypothesis

-- Summary of an induction proof:
-- you must prove two subgoals:
--   the base case (n=0),
--   and the inductive step (from n to n+1).


-- EXERCISE 1
-- Complete the proof of the result by induction

theorem exercise1 (n : ℕ) :
    30 ^ n = 2 ^ n * 3 ^ n * 5 ^ n := by
  sorry


-- LESSON
-- Going from ℕ to ℝ
-- For n : ℕ and x : ℝ, we want to calculate n * x.
-- Lean needs to treat n as a real number
-- and here it automatically inserts a cast.
-- We can make this cast explicit by writing (n : ℝ) * x.
-- Note: n remains a natural number; only its value in this calculation
-- is cast to a real number. In (Real.exp x) ^ n, the exponent remains in ℕ.
--
-- During an induction proof, we will need to cast the successor of n.
-- The push_cast tactic transforms the cast of n + 1
-- into the sum (n : ℝ) + 1, so that we can continue calculating in ℝ.


-- EXERCISE 2
-- Show by induction that exp(n x) = (exp x)^n
-- Hints:
--   exp(x) is written as Real.exp x,
--   exp(a+b) = exp(a)*exp(b) is the theorem Real.exp_add
--   You can use exp(0) = 1: Real.exp_zero
--   On the line after '| succ n ih =>', write 'push_cast'
