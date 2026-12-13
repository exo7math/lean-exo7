import Mathlib

/-!
# Workshop 02 — Induction and Finite Sums
## Part 3 : Applying Functions

[Lecture video (in French)](https://youtu.be/qQVGpTBuNbI)

Applying functions to an equality.

Estimated time: 10 to 15 minutes
-/

-- LESSON
-- def f (x : ℝ) : ℝ := x ^ 2 + 1: global definition of a function
-- but you cannot then define another function with the same name 'f'

-- let f (x : ℝ) : ℝ := x ^ 2 + 1: local definition of a function
-- inside a proof

-- For any function f, we always have:
-- if a = b, then f(a) = f(b)

-- In Lean: congrArg

def f (x : ℝ) : ℝ := x ^ 2 + 1

theorem example1 (a b : ℝ) (h : a = b) :
    a ^ 2 + 1 = b ^ 2 + 1 := by
  have h1 : f a = f b := congrArg f h
  -- or more simply: have h1 := congrArg f h
  unfold f at h1
  exact h1


-- The notation:
--  h1 := congrArg f h
-- is actually much more convenient.
-- Lean infers the statement of h1 itself


-- EXERCISE 1
-- Write the proof using the function F.

theorem exercise1 (a b : ℝ) (h : a ^ 2 = 2 * b) :
    a ^ 4 = 4 * b ^ 2 := by
  let F (x : ℝ) : ℝ := x ^ 2
  sorry


-- EXERCISE 2
-- State and prove the theorem:
-- if exp(x) = exp(y), then x = y
-- Recall that ln(exp(x)) = x: Real.log_exp x


-- LESSON
-- Remark: another way to apply a function
-- 'apply_fun f at h', which replaces the hypothesis h

theorem example2 (a b : ℝ) (h : a = b) :
    a ^ 2 + 1 = b ^ 2 + 1 := by
  apply_fun f at h
  exact h


-- LESSON
-- There are two approaches to the inductive step in an induction proof.
-- Start from what we want to prove at n+1
-- and then try to bring in the induction hypothesis at n.
-- This is often the best approach.
-- Or start from the induction hypothesis at n and try to transform it
-- step by step to obtain the required formula at n+1.
-- Experience helps you decide which method works best in each situation.


-- EXERCISE 3
-- Prove the following theorem by induction on n.
-- In the inductive step, apply the function f(t) = 2t^2-1 to ih
-- inspired by the lemma:
-- cos(2*t) = 2*cos(t)^2 - 1 : Real.cos_two_mul

theorem exercise3 (x : ℝ) (h : Real.cos x = 1) (n : ℕ) :
    Real.cos ((2 : ℝ) ^ n * x) = 1 := by
  sorry
