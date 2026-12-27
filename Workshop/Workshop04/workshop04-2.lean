import Mathlib

/-!
# Workshop 04 — Arithmetic I
## Part 2: For All

[Lecture video (in French)](https://youtu.be/KqmeagFT2Lk)

Duration: 15 to 20 minutes
-/


-- LESSON
-- The symbol ∀, for "for all", is entered with '\forall'.
-- The assertion
--   ∀ x : E, P(x)
-- means that P(x) holds for every element x of E.

-- To prove an assertion with a "for all",
-- you must provide Lean with a proof valid for any x,
-- which you introduce with 'intro x'.


-- Here is the statement "for every real number, its square is nonnegative".
theorem exemple1 :
    (∀ x : ℝ, x ^ 2 ≥ 0) := by
  -- Let x be arbitrary but fixed:
  intro x
  -- I must give a proof for this x:
  exact sq_nonneg x

  -- In the statement, x is a bound variable.
  -- After 'intro x', x becomes a concrete variable.

-- Note that there is only a difference in form from the following version,
-- in which we declare an arbitrary variable x
-- and the statement concerns that variable.
theorem exemple1bis (x : ℝ) :
    x ^ 2 ≥ 0 := by
  exact sq_nonneg x


-- EXERCISE 1
-- 1.a Show that for every real number x, exp(2 * x) = exp(x)^2.
-- Hint: use 'Real.exp_add'.

theorem exercice1a :
    ∀ x : ℝ, Real.exp (2 * x) = (Real.exp x) ^ 2 := by
  intro x
  sorry

-- 1.b Show that, for any real numbers a and b,
-- we have a ^ 2 + 2 * b ^ 2 + 2 * a * b ≥ 0.
-- Tip: recognize (a + b)^2 in the left-hand side.

-- Note: use whichever form you prefer:
-- '∀ a : ℝ, ∀ b : ℝ' is like '∀ a b : ℝ'.

theorem exercice1b :
    ∀ a : ℝ, ∀ b : ℝ, a ^ 2 + 2 * b ^ 2 + 2 * a * b ≥ 0 := by
  intro a
  intro b
  sorry

-- 1.c Show that for every integer n, if n is odd, then n^2 is odd.
theorem exercice1c :
    ∀ n : ℤ, Odd n → Odd (n ^ 2) := by
  -- Introduce the variable n:
  intro n
  -- Now introduce the hypothesis "n is odd":
  intro hn
  sorry


-- LESSON
-- Using a "for all" is quite simple:
-- just say which value you want to apply the statement to.

-- Example: suppose we have the hypothesis:
--   h : ∀ x : ℝ, f x ≥ x
-- Then we obtain the proposition for the value of our choice:
--   h 3         -- f 3 ≥ 3
--   h 5         -- f 5 ≥ 5
--   h (a + 1)   -- f (a + 1) ≥ a + 1

-- Here is a complete example.
-- Note the use of a "for all" in a hypothesis here.


theorem exemple2 (a : ℤ)
    (h : ∀ x : ℤ, a * x ≥ 0) :
    a = 0 := by
  -- For x = 1, we obtain a ≥ 0:
  have h1 : a * 1 ≥ 0 := h 1
  -- For x = -1, we obtain a ≤ 0:
  have h2 : a * (-1) ≥ 0 := h (-1)
  -- Therefore a = 0:
  linarith


-- EXERCISE 2

-- 2.a
theorem exercice2a (f g : ℤ → ℤ)
    (h : ∀ x : ℤ, f (x ^ 3) ≥ (g (x)) ^ 2) :
    f (8) ≥ 0 := by
  sorry


-- 2.b
theorem execice2b (f : ℤ → ℤ)
    (h : ∀ x y : ℤ, f (x + y) = f (x) + f (y)) :
    f (0) = 0 := by
  sorry


-- EXERCISE 3
-- We mix "for all" in the hypothesis and conclusion
-- with the "there exists" implicit in divisibility.

-- We will prove:
-- If a divides every product of two consecutive integers,
-- then a divides every integer of the form 2 * m.

-- This result may seem complicated,
-- but in fact the mathematics is quite simple.

-- Here, think on paper about what a can be,
-- by taking very simple values of n...


theorem exercice3 (a : ℤ)
    (h : ∀ n : ℤ, a ∣ n * (n + 1)) :
    ∀ m : ℤ, a ∣ 2 * m := by
  intro m
  sorry

-- This is also one of the dangers of Lean:
-- obtaining a result that looks interesting, or even difficult,
-- because it is poorly formulated,
-- when it is mathematically trivial.

-- Optional: under the same hypothesis, give a much more convincing
-- mathematical statement.


-- EXERCISE 4

-- When there are two quantifiers, pay close attention to their order.
-- You can swap the order of two quantifiers, except in one particular case.

-- 4.a Find this case!
-- 4.b (Optional.) For the other cases, prove that swapping them is valid
-- (more difficult).


-- Reminder: one of the "theorems" below cannot be proved, because it is FALSE!

-- Swapping two "for all" quantifiers
-- Does
--   ∀ x ∈ ℝ, ∀ y ∈ ℝ, P(x, y)
-- imply
--   ∀ y ∈ ℝ, ∀ x ∈ ℝ, P(x, y) ?

theorem exercice4a (P : ℝ → ℝ → Prop)
    (h : ∀ x : ℝ, ∀ y : ℝ, P x y) :
    ∀ y : ℝ, ∀ x : ℝ, P x y := by
  sorry

-- Swapping two "there exists" quantifiers
theorem exercice4b (P : ℝ → ℝ → Prop)
    (h : ∃ x : ℝ, ∃ y : ℝ, P x y) :
    ∃ y : ℝ, ∃ x : ℝ, P x y := by
  sorry

-- Swapping "for all/there exists"
theorem exercice4c (P : ℝ → ℝ → Prop)
    (h : ∀ x : ℝ, ∃ y : ℝ, P x y) :
    ∃ y : ℝ, ∀ x : ℝ, P x y := by
  sorry

-- Swapping "there exists/for all"
theorem exercice4d (P : ℝ → ℝ → Prop)
    (h : ∃ x : ℝ, ∀ y : ℝ, P x y) :
    ∀ y : ℝ, ∃ x : ℝ, P x y := by
  sorry
