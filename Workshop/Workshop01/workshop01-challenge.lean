import Mathlib

/-!
# Workshop 01 — Calculations and Identities
## Challenge : Exponential and Logarithm

Estimated time: 30 minutes
-/

-- LESSON
-- Exponential and logarithm functions:
--   exp(x) : Real.exp x
--   ln(x) : Real.log x
-- The exponential is 1 at 0:
--   exp(0) = 1 : Real.exp_zero
-- Identities:
--   exp(x+y) = exp(x)*exp(y) : Real.exp_add
--   ln(exp(x)) = x : Real.log_exp

-- Notation e = exp(1):
noncomputable def e : ℝ := Real.exp 1

-- The aim of this problem is to study the function f defined by
-- f(x) = exp(x^2)


-- EXERCISE 1
-- 1.a Define the function f in Lean
-- 1.b Calculate f(0), ln(e), ln(f(3)) (using Lean)
-- 1.c Verify that f(x+1) = exp(x^2+2*x+1)

-- 1.a

noncomputable def f (x : ℝ) : ℝ := by
  sorry

-- 1.b

theorem exercise1b1 :
    f 0 = 1 := by
  sorry

theorem exercise1b2 :
    Real.log e = 1 := by
  sorry

theorem exercise1b3 :
    Real.log (f 3) = 9 := by
  sorry

-- 1.c

theorem exercise1c (x : ℝ) :
    f (x + 1) = Real.exp (x ^ 2 + 2 * x + 1) := by
  sorry


-- EXERCISE 2
-- 2.a Show that f is an even function.
-- 2.b Calculate ln(f(x)).
-- 2.c Deduce that ln(f(x+y)) - ln(f(x-y)) = 4xy.

theorem exercise2a (x : ℝ) :
    f x = f (-x) := by
  sorry

theorem exercise2b (x : ℝ) :
    Real.log (f x) = x ^ 2 := by
  sorry

theorem exercise2c (x y : ℝ) :
    Real.log (f (x + y)) - Real.log (f (x - y)) = 4 * x * y := by
  sorry


-- EXERCISE 3
-- 3.a Show that exp(2x) = (exp(x))^2.
-- 3.b Hence calculate ln((exp(x))^2).

theorem exercise3a (x : ℝ) :
    Real.exp (2 * x) = (Real.exp x) ^ 2 := by
  sorry

theorem exercise3b (x : ℝ) :
    Real.log ((Real.exp x) ^ 2) = 2 * x := by
  sorry


-- EXERCISE 4
-- Show that f(x+y)f(x-y) = (f(x)f(y))^2.

theorem exercise4 (x y : ℝ) :
    f (x + y) * f (x - y) = (f x * f y) ^ 2 := by
  sorry
