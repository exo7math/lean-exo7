import Mathlib

/-!
# Workshop 01 — Calculations and Identities
## Part 5 : Equalities (conclusion)

[Lecture video (in French)](https://youtu.be/6g1Z3DN0aBE)

Using earlier results with 'rw'.

Estimated time: 15 to 20 minutes
-/

-- LESSON
-- To prove a new result, we often use known results.
-- 'rw [mytheorem]' lets you use an equality proved in 'mytheorem'.

theorem example1 (x y : ℝ) :
    x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by
  ring

theorem example2 (a b : ℝ) (h : a - b = 1) :
    a ^ 3 - b ^ 3 = a ^ 2 + a * b + b ^ 2 := by
  -- Factor the difference of cubes to bring out a - b.
  rw [example1 a b]
  -- Replace a - b with 1.
  rw [h]
  ring

-- LESSON
-- There are hundreds of theorems that have already been proved.
-- We will use some known trigonometric identities
-- to prove new ones.

-- The trigonometric functions are 'Real.sin', 'Real.cos' and 'Real.tan'.

-- Three theorems from Mathlib:
-- cos(x)^2 + sin(x)^2 = 1 : Real.cos_sq_add_sin_sq x
-- cos(x+y) = cos(x) * cos(y) − sin(x) * sin(y) : Real.cos_add x y
-- sin(x+y) = sin(x) * cos(y) + cos(x) * sin(y) : Real.sin_add x y

-- You can write 'rw [Real.sin_add x y]', specifying the arguments,
-- or simply 'rw [Real.sin_add]' when Lean can infer them.
-- The arrow '←' lets you use the equality in the reverse direction.


-- EXERCISE 1
-- Using the preceding theorems,
-- derive the following trigonometric identities:
  -- sin(2x) = 2 * sin(x) * cos(x)
  -- cos(2x) = cos(x)^2 - sin(x)^2 = 1 - 2 sin(x)^2 = 2 cos(x)^2 - 1

-- Hint: introduce a subproof h of 2*x = x+x.

theorem doublesin (x : ℝ) :
    Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := by
  sorry

theorem doublecos1 (x : ℝ) :
    Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 := by
  sorry

theorem doublecos2 (x : ℝ) :
    Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  sorry

theorem doublecos3 (x : ℝ) :
    Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  sorry


-- LESSON
-- In Lean, π is written as 'Real.pi'.
-- Lean/Mathlib knows the sine and cosine values at standard angles:
--   cos(0) = 1 : Real.cos_zero
--   cos(π/6) = sqrt(3)/2 : Real.cos_pi_div_six
--   cos(π/4) = sqrt(2)/2 : Real.cos_pi_div_four
--   cos(π/3) = 1/2 : Real.cos_pi_div_three
--   cos(π/2) = 0 : Real.cos_pi_div_two
--   cos(π) = −1 : Real.cos_pi
--   cos(2π) = 1 : Real.cos_two_pi
-- Likewise for sine.

-- We use these theorems to calculate exact values.

theorem example3 (α : ℝ) (h : α = Real.pi / 4) :
    Real.cos α + Real.sin α = Real.sqrt 2 := by
  rw [h]
  rw [Real.cos_pi_div_four]
  rw [Real.sin_pi_div_four]
  norm_num


-- EXERCISE 2
-- Prove the following identities
-- using only the preceding theorems
-- cos(x + 2π) = cos(x)
-- sin(x + 2π) = sin(x) [optional]
-- cos(-x) = cos(x) [Hint: -x = 0 + (-x)!]
-- sin(-x) = - sin(x)
-- cos(π/2 - x) = sin(x)
-- sin(π/2 - x) = cos(x) [optional]

theorem cos_add_two_pi (x : ℝ) :
    Real.cos (x + 2 * Real.pi) = Real.cos x := by
  sorry

theorem cos_minus (x : ℝ) :
    Real.cos (-x) = Real.cos x := by
  sorry

theorem sin_minus (x : ℝ) :
    Real.sin (-x) = - Real.sin x := by
  sorry

theorem cos_pi_div_two_sub (x : ℝ) :
    Real.cos (Real.pi / 2 - x) = Real.sin x := by
  sorry
