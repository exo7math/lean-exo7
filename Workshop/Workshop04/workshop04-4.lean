import Mathlib

/-!
# Workshop 04 — Arithmetic I
## Part 4: Z/nZ

[Lecture video (in French)](https://youtu.be/ZNY5cnwmhoA)

Duration: 15 to 20 minutes
-/

-- LESSON

-- Consider the ring Z/nZ of integers modulo n.
-- Two integers a and b have the same class in Z/nZ if and only if
-- a % n = b % n. These are calculations modulo n.

-- Examples modulo n = 12:
-- Addition:
--   20 + 10 = 6 (because 30 = 2 * 12 + 6)
--   23 = -1 (because 23 = 2 * 12 - 1: they differ by a multiple of 12)
-- Multiplication:
--   3 * 6 = 6
--   5 ^ 2 = 1

-- In Lean, we specify 'a : ZMod n'.
-- If a, b and n are numerical values,
-- 'decide' can perform the calculations:
--   have h : (4 * 5 + 6 : ZMod 19) = 7 := by decide
-- 'rw', 'ring' and 'linear_combination' also apply.


-- If we have an identity in ℤ, for example 'h : 3 * a + 5 * b = 0',
-- we can use it to calculate modulo n.
-- For example, 'simp [h]' simplifies '((3 * a + 5 * b : ℤ) : ZMod n)' to 0.

theorem exemple1 (a b : ZMod 7) (ha : a + 12 * b = 10) (hb : b = 20) :
    a = 1 := by
  rw [hb] at ha
  have h1 : (12 * 20 : ZMod 7) = 2 := by decide
  rw [h1] at ha
  have h2 : a = 10 - 2 := by linear_combination ha
  have h3 : (10 - 2 : ZMod 7) = 1 := by decide
  rw [h3] at h2
  exact h2


-- EXERCISE 1

-- 1.a Show that x = 2, 4, 8, 10 are solutions of the equation x^2 = 4 modulo 12.
-- One theorem or one line per solution.


-- 1.b Show the following result.
theorem exercice1b (k : ZMod 20) :
    (10 * k + 3) ^ 2 = 9 := by
  -- Expand the square
  have h1 : (10 * k + 3) ^ 2 = 100 * k ^ 2 + 60 * k + 9 := by ring
  sorry

-- Also try using 'simp'.


-- LESSON

-- To check that the function f(x) = x^2 - 2 never vanishes in Z/3Z,
-- the simplest way is to consider all cases: x = 0, x = 1, x = 2.
-- Here is how:

theorem exemple2 (x : ZMod 3) :
    x ^ 2 - 2 ≠ 0 := by
  -- Obtain the three possible cases:
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
    revert x; decide
  -- Handle each case one by one:
  rcases hx with h0 | h1 | h2
  · -- x = 0
    rw [h0]
    decide
  · -- x = 1
    rw [h1]
    decide
  · -- x = 2
    rw [h2]
    decide


-- EXERCISE 2

-- 2.a
-- Here is one way to state that the product of two consecutive integers is always even:
theorem exercice2a (k : ZMod 2) :
    k * (k + 1) = 0 := by
  have hk : k = 0 ∨ k = 1 := by
    revert k; decide
  rcases hk with h0 | h1
  · -- k = 0
    sorry
  · -- k = 1
    sorry

-- 2.b
-- The sum of two squares is never 3 modulo 4.

-- Consider 16 cases (4 cases for x and 4 subcases for y in each case).
-- Not clever, but it works.

theorem exercice2b (x y : ZMod 4) :
    x ^ 2 + y ^ 2 ≠ 3 := by
  -- Four possibilities for each variable
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    revert x
    decide
  have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by
    revert y
    decide
  -- Consider the cases for x, then for y.
  rcases hx with hx | hx | hx | hx
  · -- x = 0
    sorry
  · -- x = 1
    sorry
  · -- x = 2
    sorry
  · -- x = 3
    sorry

-- Of course, there is a less repetitive way to do this.
-- When there are finitely many cases, Lean can check them one by one.
-- Here, 'revert x y' puts x and y back in the goal as a "for all",
-- then 'decide' checks all the cases.


theorem exercice2bshort (x y : ZMod 4) :
    x ^ 2 + y ^ 2 ≠ 3 := by
  sorry


-- LESSON
-- a = 0 modulo n if and only if n divides a.
-- We will see the theorem in the next worksheet.
-- It is often much more efficient to calculate modulo n
-- to prove divisibility.

-- EXERCISE 3

-- 3.a We want to show the following result:
-- "For every odd integer a, a^2 - 1 is divisible by 4."
-- First turn this result into a statement about Z/nZ,
-- then prove it.

-- Here are the hypotheses of the theorem:
-- theorem exercice3a (a : ZMod 4) (h : Odd a) :


-- Optional
-- 3.b Show that for odd a, a^2 - 1 is always divisible by 8.
-- This is obviously better than 3.a (but a little harder to justify).
-- You can come back to this after the next worksheet.

theorem exercice3b (a : ZMod 8) (h : Odd a) :
    a ^ 2 - 1 = 0 := by
  rw [Odd] at h
  obtain ⟨k, hk⟩ := h
  rw [hk]
  -- Tip:
  have h1 : (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 := by ring
  rw [h1]
  -- To finish: use the fact that k * (k + 1) is even.
  sorry


-- LESSON

-- Example: we can define functions.
-- Example f : Z/5Z → Z/5Z, f(x) = x ^ 2 - 2
def f (x : ZMod 5) : ZMod 5 := x ^ 2 - 2
-- Test some values:
#eval f 3
-- You can check that f never vanishes.
-- You can also check that the same expression, f(x) = x^2 - 2, on Z/7Z
-- has zeros this time.

-- If n is any integer,
-- we can define the general ring Z/nZ,
-- as in the example below:

/-
theorem exemple3 (n : ℕ) (a b : ZMod n) :
    blabla
-/
