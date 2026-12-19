import Mathlib

/-!
# Workshop 03 — Logic I
## Part 2 : Inequalities

[Lecture video (in French)](https://youtu.be/5xPTR3Nn77c)

An interlude on inequalities

Estimated time: 15 to 20 minutes
-/


-- LESSON
-- How does Lean handle inequalities?
-- Here is how to write non-strict and strict inequalities
-- x ≤ y (type \le for 'less than or equal' to obtain ≤)
-- x < y
-- x ≥ y ('\ge') (equivalent to y ≤ x)
-- x > y (equivalent to y < x)

-- Like equalities, inequalities must be justified by a proof:
-- numerical inequalities (e.g. '2 + 1 / 3 ≥ 3 / 2') with 'norm_num'
-- standard properties of equalities and inequalities with:
--    'linarith'
-- (for 'linear' operations)
-- Lean tries to use the current hypotheses.
-- Sometimes we need to help by building intermediate equalities or inequalities.

-- Variants
--   'nlinarith' (for non-linear calculations, e.g. squares and simple products)
--   'positivity' (to prove an expression is nonnegative or strictly positive)


theorem example1a :
    2 + (1 : ℚ) / 3 ≥ 3 / 2 := by
  norm_num

theorem example1b (x y : ℝ) (h : 2 * x < y) :
    4 * x + 1 < 2 * y + 1 := by
  linarith

theorem example1c (u : ℝ) (h : u ≥ 2) :
    u ^ 2 ≥ 4 := by
  nlinarith

theorem example1d (x y : ℝ) :
    x ^ 2 + y ^ 2 ≥ 0 := by
  positivity


-- LESSON
-- Sometimes we need to guide it by specifying
-- which hypotheses or theorems to use

-- Specific theorems also provide inequalities.
-- Examples:
--   x^2 ≥ 0 : sq_nonneg
--   exp(x) > 0 : Real.exp_pos

-- Finally, linarith and nlinarith also handle equalities

theorem example2a (x : ℝ) :
    2 * (Real.cos x) ^ 2 - 1 =
      1 - 2 * (Real.sin x) ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq x]

-- We told it to use
-- sin(x)^2 + cos(x)^2 = 1 : Real.sin_sq_add_cos_sq x


-- For every real x, we want to prove:
-- (1-x^2)/(1+exp(x)) ≤ 1
-- The denominator 1 + exp(x) is strictly positive.
-- To avoid the fraction, it is therefore enough to prove:
-- 1-x^2 ≤ 1 + exp(x)

theorem example2b (x : ℝ) :
    1 - x ^ 2 ≤ 1 + Real.exp x := by
  -- Upper bound for the numerator
  have h1 : 0 ≤ x ^ 2 := by
    exact sq_nonneg x
  have h2 : 1 - x ^ 2 ≤ 1 := by
    linarith
  -- Lower bound for the denominator
  have h3 : 0 < Real.exp x := by
    exact Real.exp_pos x
  have h4 : 1 ≤ 1 + Real.exp x := by
    linarith
  -- we now have enough inequalities
  -- for Lean to finish on its own:
  linarith


-- EXERCISE 1
-- 1.a For x = 22/7, decide whether 113*x is greater or less than 355.
-- Background: 22/7 and 355/113 are good approximations of π


theorem exercise1a (x : ℚ) (h : x = 22 / 7) :
    113 * x - 355 > 0 := by
  sorry

-- 1.b Assume x > 4 and 1 < y < 2
-- What lower bound can you give for x^2 - y^2?
-- Hints:
--  1 < y < 2 must be split into two inequalities.
-- use 'have' to obtain intermediate inequalities

theorem exercise1b (x y : ℝ) (hx : x > 4) (hy1 : 1 < y) (hy2 : y < 2) :
    x ^ 2 - y ^ 2 > 12 := by
  sorry

-- 1.c Help Lean by building intermediate inequalities with 'have'.
theorem exercise1c (x y z : ℝ) (h1 : x < y) (h2 : x ≥ 1) :
    x ^ 2 + y ^ 2 * (1 + Real.exp z) > 2 := by
  sorry


-- LESSON
-- linarith, nlinarith and positivity are advanced Mathlib tactics
-- that try to finish a proof of an equality or inequality automatically.
-- Just as ring, norm_num, etc. did for identities.

-- There are also more basic theorems
-- for elementary manipulations.

-- Here is how to obtain some inequalities using elementary theorems.
-- For a b c d : ℝ

-- Reflexivity
-- le_refl a
-- a ≤ a

-- Transitivity
-- le_trans (h1 : a ≤ b) (h2 : b ≤ c) :
--   a ≤ c

-- Antisymmetry: two opposite inequalities give an equality
-- le_antisymm (h1 : a ≤ b) (h2 : b ≤ a) :
--   a = b

-- Adding two inequalities
-- add_le_add (h1 : a ≤ b) (h2 : c ≤ d) :
--   a + c ≤ b + d

-- Multiplying by a nonnegative number
-- mul_le_mul_of_nonneg_left (h : a ≤ b) (hc : 0 ≤ c) :
--   c * a ≤ c * b

-- A square is nonnegative
-- sq_nonneg (a : ℝ) :
--   0 ≤ a ^ 2

-- Sign of a difference
-- sub_nonneg :
--   0 ≤ a - b ↔ b ≤ a


theorem example3 (a b : ℝ) (ha : a ≥ 0) (hab : a ≤ b) :
    b ^ 2 - a * b ≥ 0 := by
  -- First, transform the goal into b * b ≥ b * a
  rw [mul_comm, pow_two]
  apply sub_nonneg.mpr
  -- We can easily show that b is nonnegative
  have hb : b ≥ 0 := by
    exact le_trans ha hab
  -- Multiply the inequality a ≤ b by b.
  exact mul_le_mul_of_nonneg_left hab hb


-- EXERCISE 2
-- Prove the inequality in the following theorem
-- without using linarith, nlinarith or positivity.

theorem exercise2 (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) :
    2 * a + 1 ≤ 2 * c + 1 := by
  sorry

-- Throughout the rest of the course, we will allow
-- the advanced tactics linarith, nlinarith and positivity
-- which automate many elementary manipulations
-- to obtain equalities and inequalities more quickly.


-- Tips:
-- You will sometimes need to justify that a number is nonnegative:
-- have h1 : 0 ≤ 2 := by norm_num
-- But if you are calculating with real numbers, remember to specify this
-- have h1 : (0 : ℝ) ≤ 2 := by norm_num

-- EXERCISE 3
-- State and prove that the following sequence is nondecreasing
-- Give a proof by induction


noncomputable def u : ℕ → ℝ
  | 0 => 0
  | n + 1 => 3 * Real.exp (u n) - 2

-- Monotonicity of the exponential function
-- Real.exp_le_exp :
--   Real.exp x ≤ Real.exp y ↔ x ≤ y
