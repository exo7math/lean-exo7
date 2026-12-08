import Mathlib

/-!
# Solutions 01 — Calculations and Identities
## Part 5 : Equalities (conclusion)

[Solutions video (in French)](https://youtu.be/160INqnRiTU)

Solutions to `workshop01-5.lean`.
-/

-- EXERCISE 1
-- Using the preceding theorems,
-- derive the following trigonometric identities:
  -- sin(2x) = 2 * sin(x) * cos(x)
  -- cos(2x) = cos(x)^2 - sin(x)^2 = 1 - 2 sin(x)^2 = 2 cos(x)^2 - 1

-- Hint: introduce a subproof h of 2*x = x+x.

-- SOLUTION

theorem doublesin (x : ℝ) :
    Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := by
  have h : 2 * x = x + x := by ring
  rw [h]
  rw [Real.sin_add]
  ring

theorem doublecos1 (x : ℝ) :
    Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 := by
  have h : 2 * x = x + x := by ring
  rw [h]
  rw [Real.cos_add x x]
  ring

theorem doublecos2 (x : ℝ) :
    Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  rw [doublecos1]
  rw [← Real.cos_sq_add_sin_sq x]
  ring

theorem doublecos3 (x : ℝ) :
    Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  rw [doublecos1]
  rw [← Real.cos_sq_add_sin_sq x]
  ring


-- EXERCISE 2
-- Prove the following identities
-- using only the preceding theorems
-- cos(x + 2π) = cos(x)
-- sin(x + 2π) = sin(x) [optional]
-- cos(-x) = cos(x) [Hint: -x = 0 + (-x)!]
-- sin(-x) = - sin(x)
-- cos(π/2 - x) = sin(x)
-- sin(π/2 - x) = cos(x) [optional]

-- SOLUTION

theorem cos_add_two_pi (x : ℝ) :
    Real.cos (x + 2 * Real.pi) = Real.cos x := by
  rw [Real.cos_add]
  rw [Real.cos_two_pi, Real.sin_two_pi]
  norm_num

theorem cos_minus (x : ℝ) :
    Real.cos (-x) = Real.cos x := by
  have h : -x = 0 + (-x) := by ring
  rw [h]
  rw [Real.cos_add]
  rw [Real.cos_zero, Real.sin_zero]
  norm_num

theorem sin_minus (x : ℝ) :
    Real.sin (-x) = - Real.sin x := by
  have h : -x = 0 + (-x) := by ring
  rw [h]
  rw [Real.sin_add]
  rw [Real.cos_zero, Real.sin_zero]
  norm_num

theorem cos_pi_div_two_sub (x : ℝ) :
    Real.cos (Real.pi / 2 - x) = Real.sin x := by
  have h : Real.pi / 2 - x = Real.pi / 2 + (-x) := by ring
  rw [h]
  rw [Real.cos_add]
  rw [cos_minus, sin_minus]
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

-- Optional identities

theorem sin_add_two_pi (x : ℝ) :
    Real.sin (x + 2 * Real.pi) = Real.sin x := by
  rw [Real.sin_add]
  rw [Real.cos_two_pi, Real.sin_two_pi]
  norm_num

theorem sin_pi_div_two_sub (x : ℝ) :
    Real.sin (Real.pi / 2 - x) = Real.cos x := by
  have h : Real.pi / 2 - x = Real.pi / 2 + (-x) := by ring
  rw [h]
  rw [Real.sin_add]
  rw [cos_minus, sin_minus]
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num
