import Mathlib

/-!
# Workshop 04 — Arithmetic I
## Part 5: Conversions

[Lecture video (in French)](https://youtu.be/VpBkC1kNKGs)

Duration: 20 to 30 minutes
-/

-- We now turn to the technical and sometimes tedious part of Lean:
-- conversion between different types.


-- LESSON
-- Types and conversions

-- In Lean, every term has a type.
-- For example, 'a : ℕ' is read "a has type ℕ",
-- in other words "a is a natural number".

-- In mathematics, we write the same symbol 2 in ℕ, ℤ, ℚ, ℝ
-- and even in ℤ/5ℤ. Lean uses the context to assign a type to 2.

-- This notion of type is very important in computer science.
-- In Python, the type is often not specified in the program.
-- In C, Rust and Lean, types are checked before execution,
-- with particularly strict rules in Lean.


-- We can specify this type in parentheses.

#check (2 : ℕ)
#check (2 : ℤ)
#check (2 : ℚ)
#check (2 : ℝ)
#check (2 : ZMod 5)

section

variable (a b : ℕ)

-- The variable a already has a type: ℕ.
-- We can use a as an integer by writing '(a : ℤ)',
-- or as a real number by writing '(a : ℝ)'.
-- In the InfoView, Lean displays the conversion with an arrow: '↑a'.

#check a        -- A natural number.
#check (a : ℤ)  -- The corresponding integer.
#check (a : ℝ)  -- The corresponding real number.
#check a        -- The variable a still has type ℕ.

-- These three terms represent the same number in three different types.
-- The conversion applies only where the converted term is used.

-- For 'a : ℕ', the expression '(a : ℤ)' denotes the integer corresponding to a.
-- Lean calls this change a "coercion" ("coercition" in French)
-- and displays it as '↑a'.
-- The word "conversion" can be confusing, because a keeps its type ℕ
-- and the expression '(a : ℤ)' denotes the corresponding integer.


-- Fortunately, Lean often understands, from the context,
-- which type to assign to a number or which conversion to make.

-- Below, the function expects a real number. Lean automatically converts
-- the natural number a to a real number before applying the function.
-- In the definition, 2 is already a real number, according to the context.

def double_reel (x : ℝ) : ℝ := 2 * x

#check double_reel a

-- We can also convert the result of a calculation.
-- In the next two lines, the final result has type ℝ.
-- In which type is the addition performed?

#check ((a + b : ℕ) : ℝ)    -- We add in ℕ, then convert.
#check ((a : ℝ) + (b : ℝ))  -- We convert, then add in ℝ.


-- What about the other direction?
-- If we define c as a real number equal to 2, then c has type ℝ.
-- Writing '(c : ℤ)' causes a type error, even though c equals 2.

def c := (2 : ℝ)
#check c
-- #check (c : ℤ)  -- error
#check (Int.floor c)

-- To go from a real number to an integer, we can for example
-- take its floor with 'Int.floor'.

end


-- EXERCISE 1

-- 1.a
-- Here are three variables.

section
variable (a : ℕ) (b : ℚ) (c : ℝ)

-- For each expression below, say whether Lean accepts it as written.
-- If so, give the type of the result and say whether Lean makes
-- a conversion automatically.
-- Then check your answers with '#check'.

--   a - 5
--   a + b
--   a + 3 / 4
--   a + (3 / 4 : ℚ)
--   b + c
--   a + Real.pi
--   (c : ℚ) + b

-- Now take a = 1, b = 1 / 2 and c = 'Real.exp 1'.
-- Give the exact value of each valid expression
-- (calculate mentally or with '#eval').

end


-- 1.b
-- Say whether the following equalities are true, false or meaningless in Lean:
-- ((3 + 5 : ℕ) : ℚ) = (3 + 5 : ℚ)
-- ((3 - 5 : ℕ) : ℚ) = (3 - 5 : ℚ)
-- ((2 / 3 : ℤ) : ℚ) = (2 / 3 : ℝ)
-- ((3 + 5 : ℕ) : ZMod 5) = (3 + 5 : ZMod 5)
-- (3 * 7 : ℤ) = (4 * 4 : ZMod 5)


-- LESSON
-- Rewriting conversions

-- 'push_cast' pushes the conversion inward: '↑(a + b)' becomes '↑a + ↑b'.
theorem exemple2a (a b : ℤ) :
    ((a + b : ℤ) : ℝ) = (a : ℝ) + (b : ℝ) := by
  push_cast
  rfl

-- 'norm_cast' combines conversions and eliminates them when possible.
-- Look at h in the InfoView: the inequality moves from ℝ to ℤ.
theorem exemple2b (a b : ℤ) (h : (a : ℝ) * (b : ℝ) < 100) :
    b * a < 100 := by
  -- Look at the InfoView here: 'h : ↑a * ↑b < 100' in ℝ.
  norm_cast at h
  -- Look at the InfoView here: 'h : a * b < 100' in ℤ.
  rw [mul_comm b a]
  exact h


-- 'exact_mod_cast h' simplifies conversions in the goal and in
-- the type of h, then concludes like 'exact'.

-- A very common use: a nonzero integer remains nonzero in ℝ.
theorem exemple2c (q : ℕ) (hq : q ≠ 0) :
    (q : ℝ) ≠ 0 := by
  exact_mod_cast hq

-- Another example:
theorem exemple2d (a b : ℤ) (h : a < b) :
    (a : ℝ) < (b : ℝ) := by
  exact_mod_cast h


-- EXERCISE 2

-- 2.a
-- If a and b are equal modulo 5, then a^3 - b^3 is 0 modulo 5.

theorem exercice2a (a b : ℤ)
    (h : (a : ZMod 5) = (b : ZMod 5)) :
    ((a ^ 3 - b ^ 3 : ℤ) : ZMod 5) = 0 := by
  sorry


-- 2.b Recover an equality in ℤ from information in ℝ.
example (a b : ℤ)
    (h1 : (a : ℝ) ^ 2 + (b ^ 2 : ℝ) = 2)
    (h2 : (a : ℝ) * (b : ℝ) = 1) :
    (a + b) ^ 2 = 4 := by
  sorry


-- 2.c Obtain an equality in ℝ from an equality in ℤ.
theorem exercice2c (a b c : ℤ) (x : ℝ)
    (h1 : c = a * b)
    (h2 : (b : ℝ) = x) :
    c = a * x := by
  sorry


-- LESSON
-- We apply conversion to arithmetic
-- to calculate modulo n, then conclude in ℤ.

-- Basic theorem: a modulo n is zero if and only if n divides a.

-- This equivalence lets us translate a calculation in 'ZMod n'
-- into a divisibility statement in ℤ.
-- This is the theorem with the fearsome name:
--   'ZMod.intCast_zmod_eq_zero_iff_dvd a n'

theorem exemple3 (a : ℤ) (n : ℕ) :
    (a : ZMod n) = 0 ↔ (n : ℤ) ∣ a := by
  exact ZMod.intCast_zmod_eq_zero_iff_dvd a n


-- EXERCISE 3

-- 3.a
-- Show that an integer is even if and only if its class modulo 2 is zero.

theorem exercice3a (k : ℤ) :
    Even k ↔ (k : ZMod 2) = 0 := by
  sorry


-- 3.b
-- Here is the modulo 2 version of the result:
-- "the product of two consecutive integers is always even".
-- It suffices to check the two possible values of k.

theorem exercice3b (k : ZMod 2) :
    k * (k + 1) = 0 := by
  sorry


-- 3.c
-- Now show the original version:
-- "the product of two consecutive integers is always even".
-- Hints: 'push_cast', 'norm_cast', 'exact_mod_cast' and 3.a, 3.b.

theorem exercice3c (k : ℤ) :
    Even (k * (k + 1)) := by
  sorry


-- LESSON

-- A few final remarks in no particular order.

-- A.
-- Note that the same symbol '+' represents
-- different functions depending on the context:
#check fun (a b : ℕ) => a + b  -- ℕ → ℕ → ℕ
#check fun (a b : ℝ) => a + b  -- ℝ → ℝ → ℝ


-- B.
-- The beginning of a theorem's name often indicates the type involved,
-- as in 'Nat.succ_ne_zero' for ℕ, 'Int.mul_comm' for ℤ
-- or 'Real.exp_add' for ℝ.


-- C.
-- 'simp' can replace 'push_cast' or 'exact_mod_cast'.
-- Example below: 'simp [h]' replaces a by b + 1 under the conversion,
-- then rewrites the sum in ℝ.

theorem exemple6c (a b : ℤ) (h : a = b + 1) :
    (a : ℝ) = (b : ℝ) + 1 := by
  simp [h]


-- D.
-- 'congrArg' also lets us transform equalities.
-- Here y = x+1 (over ℤ) becomes exp(y) = exp(x+1) (in ℝ).

theorem exemple6d (x y : ℤ) (h : y = x + 1) :
    Real.exp (y : ℝ) = Real.exp (x + 1 : ℝ) := by
  have h' : (y : ℝ) = (x + 1 : ℝ) := by exact_mod_cast h
  let f (t : ℝ) : ℝ := Real.exp t
  have hf : f y = f (x + 1) := congrArg f h'
  unfold f at hf
  exact hf


-- E.
-- Obviously, we can transport a statement only if it
-- remains true after conversion.
-- For example, 3 * 4 ≠ 0 in ℤ. You cannot transport
-- this inequality to 'ZMod 6' (because '(3 * 4 : ZMod 6) = 0').
