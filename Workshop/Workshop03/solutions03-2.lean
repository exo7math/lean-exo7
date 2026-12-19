import Mathlib

/-!
# Solutions 03 — Logic I
## Part 2 : Inequalities

[Lecture video (in French)](https://youtu.be/5xPTR3Nn77c)

Solutions to `workshop03-2.lean`.
-/

noncomputable def u : ℕ → ℝ
  | 0 => 0
  | n + 1 => 3 * Real.exp (u n) - 2


-- EXERCISE 1
-- 1.a For x = 22/7, decide whether 113*x is greater or less than 355.
-- Background: 22/7 and 355/113 are good approximations of π

-- SOLUTION

theorem exercise1a (x : ℚ) (h : x = 22 / 7) :
    113 * x - 355 > 0 := by
  rw [h]
  norm_num

-- 1.b Assume x > 4 and 1 < y < 2
-- What lower bound can you give for x^2 - y^2?
-- Hints:
--  1 < y < 2 must be split into two inequalities.
-- use 'have' to obtain intermediate inequalities

theorem exercise1b (x y : ℝ) (hx : x > 4) (hy1 : 1 < y) (hy2 : y < 2) :
    x ^ 2 - y ^ 2 > 12 := by
  have h1 : x ^ 2 > 16 := by nlinarith
  have h2 : y ^ 2 < 4 := by nlinarith
  linarith

-- 1.c Help Lean by building intermediate inequalities with 'have'.

theorem exercise1c (x y z : ℝ) (h1 : x < y) (h2 : x ≥ 1) :
    x ^ 2 + y ^ 2 * (1 + Real.exp z) > 2 := by
  have hx : x ^ 2 ≥ 1 := by nlinarith
  have hy : y ^ 2 ≥ 1 := by nlinarith
  have hz : Real.exp z > 0 := by exact Real.exp_pos z
  nlinarith


-- EXERCISE 2
-- Prove the inequality in the following theorem
-- without using linarith, nlinarith or positivity.

-- SOLUTION

theorem exercise2 (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) :
    2 * a + 1 ≤ 2 * c + 1 := by
  have h3 : a ≤ c := by exact le_trans h1 h2
  have h4 : 0 ≤ 2 := by exact Nat.zero_le 2
  have h5 : 2 * a ≤ 2 * c := by exact mul_le_mul_of_nonneg_left h3 h4
  have h6 : 1 ≤ 1 := by exact le_refl 1
  have h7 : 2 * a + 1 ≤ 2 * c + 1 := by exact add_le_add h5 h6
  exact h7


-- EXERCISE 3
-- State and prove that the following sequence is nondecreasing
-- Give a proof by induction

-- SOLUTION

theorem exercise3 (n : ℕ) :
    u (n + 1) ≥ u n := by
  induction n with
  | zero =>
    unfold u
    unfold u
    norm_num
  | succ n ih =>
    unfold u
    have h1 := Real.exp_le_exp.mpr ih
    linarith
