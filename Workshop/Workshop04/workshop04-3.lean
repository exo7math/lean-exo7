import Mathlib

/-!
# Workshop 04 — Arithmetic I
## Part 3: Euclidean Division

[Lecture video (in French)](https://youtu.be/FZ6nN5j1u-I)

Duration: 15 to 20 minutes
-/

-- In this worksheet, we mainly work with natural numbers (ℕ).

-- LESSON
-- Euclidean division

-- q = a / b: quotient of the Euclidean division of a by b
-- r = a % b: remainder of this division

-- WARNING
-- If a and b are integers (in ℕ or ℤ), then
-- a / b is an integer.
-- Example:
#check 5 / 2  -- returns its type, here ℕ
#eval 5 / 2   -- returns its value, here 2

-- A feature of Lean: division by 0 is allowed and returns 0:
#eval 5 / 0   -- returns 0

-- Pitfall: 2 * (5 / 2) is not equal to 5! Because 5 / 2 is 2.

-- To work with rational numbers, you must tell Lean explicitly:
#check (5 : ℚ) / 2   -- returns its type, here ℚ
#eval (5 : ℚ) / 2    -- returns its value, here 5/2


-- Similarly, be careful with subtraction:
-- Lean allows the calculation 3 - 5 in ℕ, but returns 0!
#check 3 - 5  -- returns its type, here ℕ
#eval 3 - 5   -- returns 0


-- LESSON
-- Euclidean division (part I: existence)
-- For all natural numbers a and b,
-- there exist q, r such that
-- a = b * q + r
-- where q = a / b and r = a % b.

-- Moreover, if b > 0, then r < b.

-- These properties are Lean theorems.
--   a % b + b * (a / b) = a : Nat.mod_add_div
--   if b > 0, then a % b < b : Nat.mod_lt

theorem exemple1a (a b : ℕ) :
    a % b + b * (a / b) = a := by
  exact Nat.mod_add_div a b

theorem exemple1b (a b : ℕ) (hb : 0 < b) :
    a % b < b := by
  exact Nat.mod_lt a hb

theorem exemple1c (a b : ℕ) :
    (a % b = 0) → (b ∣ a) := by
  intro h
  have h1 := Nat.mod_add_div a b
  rw [h, zero_add] at h1
  rw [dvd_def]
  use (a / b)
  exact h1.symm

-- Note: the converse is true (see below).


-- EXERCISE 1

-- Show that if a1 % b = a2 % b, then b divides a1 - a2.

-- Hint: write the two equalities given by Euclidean division
-- and subtract them.

-- Useful theorems:
--   (k + n) - (k + m) = n - m : Nat.add_sub_add_left
--   k * (n - m) = k * n - k * m : Nat.mul_sub_left_distrib

theorem exercice1 (a1 a2 b : ℕ) (h : a1 % b = a2 % b) :
    b ∣ (a1 - a2) := by
  sorry


-- LESSON

-- In mathematics, when we say "there exists x such that P(x)",
-- this actually means "there exists at least one x such that P(x)".
-- If we want "there exists a **unique** x such that P(x)",
-- we must add the following condition to existence:
--   if P(x) and P(y) hold, then x = y.
-- In other words, if it holds for two elements,
-- then those elements are actually identical.
-- This means that only one element is possible.


-- EXERCISE 2
-- Our goal is to study the uniqueness of Euclidean division.
-- We start with a simpler case:
-- uniqueness of the quotient in the case of divisibility,
-- that is, if a = b * q, then q is unique.
-- This can be restated:
-- if a = b * q1 and a = b * q2 then q1 = q2.
-- Be careful: b must also be nonzero.

-- In the Lean statement below, we work in ℤ
-- and the divisor is called a, so a must be nonzero.

-- Hint:
-- Here is how to cancel a with 'mul_right_cancel₀' if a is nonzero.
-- The subscript ₀ recalls the hypothesis: it is entered with '\0'.
example (a x y : ℝ) (h0 : a ≠ 0) (h : x * a = y * a) :
    x = y := by
  exact mul_right_cancel₀ h0 h

theorem exercice2 (a b q1 q2 : ℤ)
    (h0 : a ≠ 0)
    (h1 : b = q1 * a)
    (h2 : b = q2 * a) :
    q1 = q2 := by
  sorry


-- LESSON 3

-- Euclidean division (part II: uniqueness)
-- The quotient q and remainder r in Euclidean division
-- are unique, with r < b.
-- We also need b > 0 for this uniqueness.

-- This is the theorem 'Nat.div_mod_unique'
-- to be used as in the example below:

theorem exemple3 (a b q r : ℕ) (hb : b > 0) :
    (a / b = q ∧ a % b = r) ↔
      (r + b * q = a ∧ r < b) := by
  exact Nat.div_mod_unique hb

-- It should be understood as follows:
-- The only way to have a = b * q + r with r < b is that
--   q = a / b and r = a % b.


-- EXERCISE 3
-- State and prove the converse of example 1.c.
-- Hints:
--   Under the hypothesis b ∣ a, find q and r such that a = b * q + r and r < b.
--   Use uniqueness.
--   Assume b > 0 to make things easier.
