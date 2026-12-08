import Mathlib

/-!
# Solutions 01 — Calculations and Identities
## Challenge : Exponential and Logarithm

Solutions to `workshop01-challenge.lean`.
-/

noncomputable def e : ℝ := Real.exp 1

-- EXERCISE 1
-- 1.a Define the function f in Lean
-- 1.b Calculate f(0), ln(e), ln(f(3)) (using Lean)
-- 1.c Verify that f(x+1) = exp(x^2+2*x+1)

-- SOLUTION

noncomputable def f (x : ℝ) : ℝ := Real.exp (x ^ 2)

theorem exercise1b1 :
    f 0 = 1 := by
  unfold f
  norm_num

theorem exercise1b2 :
    Real.log e = 1 := by
  unfold e
  rw [Real.log_exp]

theorem exercise1b3 :
    Real.log (f 3) = 9 := by
  unfold f
  rw [Real.log_exp]
  norm_num

theorem exercise1c (x : ℝ) :
    f (x + 1) = Real.exp (x ^ 2 + 2 * x + 1) := by
  unfold f
  ring_nf


-- EXERCISE 2
-- 2.a Show that f is an even function.
-- 2.b Calculate ln(f(x)).
-- 2.c Deduce that ln(f(x+y)) - ln(f(x-y)) = 4xy.

-- SOLUTION

theorem exercise2a (x : ℝ) :
    f x = f (-x) := by
  unfold f
  ring_nf

theorem exercise2b (x : ℝ) :
    Real.log (f x) = x ^ 2 := by
  unfold f
  rw [Real.log_exp]

theorem exercise2c (x y : ℝ) :
    Real.log (f (x + y)) - Real.log (f (x - y)) = 4 * x * y := by
  rw [exercise2b, exercise2b]
  ring


-- EXERCISE 3
-- 3.a Show that exp(2x) = (exp(x))^2.
-- 3.b Hence calculate ln((exp(x))^2).

-- SOLUTION

theorem exercise3a (x : ℝ) :
    Real.exp (2 * x) = (Real.exp x) ^ 2 := by
  have h : 2 * x =  x + x := by ring
  rw [h]
  rw [Real.exp_add]
  ring

theorem exercise3b (x : ℝ) :
    Real.log ((Real.exp x) ^ 2) = 2 * x := by
  rw [← exercise3a]
  rw [Real.log_exp]


-- EXERCISE 4
-- Show that f(x+y)f(x-y) = (f(x)f(y))^2.

-- SOLUTION

theorem exercise4 (x y : ℝ) :
    f (x + y) * f (x - y) = (f x * f y) ^ 2 := by
  unfold f
  rw [← Real.exp_add, ← Real.exp_add]
  rw [← exercise3a]
  ring_nf
