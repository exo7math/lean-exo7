import Mathlib

/-!
# Solutions 04 — Arithmetic I
## Part 5: Conversions

[Lecture video (in French)](https://youtu.be/VpBkC1kNKGs)

Solutions to `workshop04-5.lean`.
-/

-- EXERCISE 1

-- 1.a
-- For each expression, say whether Lean accepts it, give its type
-- and specify whether Lean makes a conversion automatically.
-- Then calculate its value for a = 1, b = 1 / 2 and c = 'Real.exp 1'.

-- SOLUTION

section
variable (a : ℕ) (b : ℚ) (c : ℝ)

-- 'a - 5': ℕ, without conversion. For a = 1, the value is 0,
-- because subtraction in ℕ is truncated at 0.
#check a - 5

-- 'a + b': ℚ, with conversion of a to a rational number. The value is 3 / 2.
#check a + b

-- 'a + 3 / 4': ℕ, without conversion. The value is 1,
-- because the division 3 / 4 is calculated in ℕ and equals 0.
#check a + 3 / 4

-- 'a + (3 / 4 : ℚ)': ℚ, with conversion of a to a rational number.
-- The value is 7 / 4.
#check a + (3 / 4 : ℚ)

-- 'b + c': ℝ, with conversion of b to a real number. The value is 1 / 2 + exp(1).
#check b + c

-- 'a + Real.pi': ℝ, with conversion of a to a real number. The value is 1 + π.
#check a + Real.pi

-- '(c : ℚ) + b' is not accepted: there is no automatic conversion
-- from an arbitrary real number to ℚ.
-- #check (c : ℚ) + b

end

#eval (1 : ℕ) - 5
#eval (1 : ℕ) + (1 / 2 : ℚ)
#eval (1 : ℕ) + 3 / 4
#eval (1 : ℕ) + (3 / 4 : ℚ)


-- 1.b
-- Say whether the following equalities are true, false or meaningless in Lean.

-- SOLUTION

-- True: both sides equal 8 in ℚ.
example : ((3 + 5 : ℕ) : ℚ) = (3 + 5 : ℚ) := by
  norm_num

-- False: the subtraction equals 0 in ℕ, but -2 in ℚ.
example : ((3 - 5 : ℕ) : ℚ) ≠ (3 - 5 : ℚ) := by
  norm_num

-- False: the division equals 0 in ℤ, but 2 / 3 in ℝ.
-- Lean converts the left-hand side from ℚ to ℝ for comparison.
example : ((2 / 3 : ℤ) : ℚ) ≠ (2 / 3 : ℝ) := by
  norm_num

-- True: both sides equal 3 in 'ZMod 5'.
example : ((3 + 5 : ℕ) : ZMod 5) = (3 + 5 : ZMod 5) := by
  decide

-- True: Lean converts the left-hand side from ℤ to 'ZMod 5'.
-- Both sides equal 1 modulo 5.
example : (3 * 7 : ℤ) = (4 * 4 : ZMod 5) := by
  decide

-- All these equalities make sense in Lean, even the false ones.


-- EXERCISE 2

-- 2.a
-- If a and b are equal modulo 5, then a^3 - b^3 is 0 modulo 5.

-- SOLUTION

theorem exercice2a (a b : ℤ)
    (h : (a : ZMod 5) = (b : ZMod 5)) :
    ((a ^ 3 - b ^ 3 : ℤ) : ZMod 5) = 0 := by
  push_cast
  rw [h]
  rw [sub_self]


-- 2.b Recover an equality in ℤ from information in ℝ.

-- SOLUTION

example (a b : ℤ)
    (h1 : (a : ℝ) ^ 2 + (b ^ 2 : ℝ) = 2)
    (h2 : (a : ℝ) * (b : ℝ) = 1) :
    (a + b) ^ 2 = 4 := by
  norm_cast at h1
  norm_cast at h2
  have h3 : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
  rw [h3]
  rw [h1, mul_assoc, h2]
  norm_num


-- 2.c Obtain an equality in ℝ from an equality in ℤ.

-- SOLUTION

theorem exercice2c (a b c : ℤ) (x : ℝ)
    (h1 : c = a * b)
    (h2 : (b : ℝ) = x) :
    c = a * x := by
  rw [← h2]
  exact_mod_cast h1


-- EXERCISE 3

-- 3.a
-- Show that an integer is even if and only if its class modulo 2 is zero.

-- SOLUTION

theorem exercice3a (k : ℤ) :
    Even k ↔ (k : ZMod 2) = 0 := by
  rw [Even]
  simp only [← two_mul]
  rw [← dvd_def]
  symm
  exact ZMod.intCast_zmod_eq_zero_iff_dvd k 2


-- 3.b
-- Here is the modulo 2 version of the result:
-- "the product of two consecutive integers is always even".
-- It suffices to check the two possible values of k.

-- SOLUTION

theorem exercice3b (k : ZMod 2) :
    k * (k + 1) = 0 := by
  have hk : k = 0 ∨ k = 1 := by
    revert k
    decide
  rcases hk with h0 | h1
  · -- k = 0
    rw [h0]
    decide
  · -- k = 1
    rw [h1]
    decide


-- 3.c
-- Now show the original version:
-- "the product of two consecutive integers is always even".
-- Hints: 'push_cast', 'norm_cast', 'exact_mod_cast' and 3.a, 3.b.

-- SOLUTION

theorem exercice3c (k : ℤ) :
    Even (k * (k + 1)) := by
  have h := exercice3b (k : ZMod 2)
  norm_cast at h
  rw [← exercice3a] at h
  exact h
