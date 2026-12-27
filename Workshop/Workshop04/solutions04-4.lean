import Mathlib

/-!
# Solutions 04 — Arithmetic I
## Part 4: Z/nZ

[Lecture video (in French)](https://youtu.be/ZNY5cnwmhoA)

Solutions to `workshop04-4.lean`.
-/

-- EXERCISE 1

-- 1.a Show that x = 2, 4, 8, 10 are solutions of the equation x^2 = 4 modulo 12.
-- One theorem or one line per solution.

-- SOLUTION
example : (2 ^ 2 : ZMod 12) = 4 := by decide

example : (4 ^ 2 : ZMod 12) = 4 := by decide

theorem exercice1a :
    (8 ^ 2 : ZMod 12) = 4 := by decide

example : (10 ^ 2 : ZMod 12) = 4 := by decide


-- 1.b Show the following result.

-- SOLUTION
theorem exercice1b (k : ZMod 20) :
    (10 * k + 3) ^ 2 = 9 := by
  -- Expand the square.
  have h1 : (10 * k + 3) ^ 2 = 100 * k ^ 2 + 60 * k + 9 := by ring
  rw [h1]
  have h100 : (100 : ZMod 20) = 0 := by decide
  have h60 : (60 : ZMod 20) = 0 := by decide
  rw [h100, h60]
  ring

-- We can also conclude with 'simp'.
theorem exercice1b_simp (k : ZMod 20) :
    (10 * k + 3) ^ 2 = 9 := by
  have h1 : (10 * k + 3) ^ 2 = 100 * k ^ 2 + 60 * k + 9 := by ring
  have h100 : (100 : ZMod 20) = 0 := by decide
  have h60 : (60 : ZMod 20) = 0 := by decide
  rw [h1]
  simp [h100, h60]


-- EXERCISE 2

-- SOLUTION
theorem exercice2a (k : ZMod 2) :
    k * (k + 1) = 0 := by
  have hk : k = 0 ∨ k = 1 := by
    revert k; decide
  rcases hk with h0 | h1
  · -- k = 0
    rw [h0]
    decide
  · -- k = 1
    rw [h1]
    decide

-- The sum of two squares is never 3 modulo 4.
-- Consider 16 cases (4 cases for x and 4 subcases for y in each case).
-- Not clever, but it works.

-- SOLUTION
theorem exercice2b (x y : ZMod 4) :
    x ^ 2 + y ^ 2 ≠ 3 := by
  -- Four possibilities for each variable
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    revert x
    decide
  have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by
    revert y
    decide
  -- Consider the 16 cases
  rcases hx with hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
  · rcases hy with hy | hy | hy | hy
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
  · rcases hy with hy | hy | hy | hy
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
  · rcases hy with hy | hy | hy | hy
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide

-- A less repetitive way: Lean checks all the cases with 'decide'.
theorem exercice2bshort (x y : ZMod 4) :
    x ^ 2 + y ^ 2 ≠ 3 := by
  revert x y
  decide


-- EXERCISE 3

-- 3.a We want to show the following result:
-- "For every odd integer a, a^2 - 1 is divisible by 4."
-- First turn this result into a statement about Z/nZ,
-- then prove it.

-- Here are the hypotheses of the theorem:
-- theorem exercice3a (a : ZMod 4) (h : Odd a) :

-- SOLUTION
theorem exercice3a (a : ZMod 4) (h : Odd a) :
    a ^ 2 - 1 = 0 := by
  rw [Odd] at h
  obtain ⟨k, hk⟩ := h
  rw [hk]
  have h1 : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
  rw [h1]
  have h2 : (4 : ZMod 4) = 0 := by decide
  rw [h2]
  ring


-- Optional
-- 3.b Show that for odd a, a^2 - 1 is always divisible by 8.
-- This is obviously better than 3.a (but a little harder to justify).
-- You can come back to this after the next worksheet.

-- SOLUTION
theorem exercice3b (a : ZMod 8) (h : Odd a) :
    a ^ 2 - 1 = 0 := by
  rw [Odd] at h
  obtain ⟨k, hk⟩ := h
  rw [hk]
  -- Tip:
  have h1 : (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 := by ring
  rw [h1]
  -- The product of two consecutive integers is even.
  -- We can check it here by considering all cases modulo 8:
  have hpair : ∀ m : ZMod 8, ∃ l : ZMod 8, m * (m + 1) = l + l := by
    decide
  obtain ⟨l, hl⟩ := hpair k
  have h8 : (8 : ZMod 8) = 0 := by decide
  have h2 : (4 : ZMod 8) * k * (k + 1) = 0 := by
    rw [mul_assoc, hl]
    calc
      (4 : ZMod 8) * (l + l) = 8 * l := by ring
      _ = 0 := by
        rw [h8]
        ring
  rw [h2]
  ring


-- The function f on Z/5Z never vanishes.
def f (x : ZMod 5) : ZMod 5 := x ^ 2 - 2

example (x : ZMod 5) : f x ≠ 0 := by
  revert x
  decide

-- The same expression on Z/7Z has a zero:
example : ∃ x : ZMod 7, x ^ 2 - 2 = 0 := by
  use 3
  decide
