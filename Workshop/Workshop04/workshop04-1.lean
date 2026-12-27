import Mathlib

/-!
# Workshop 04 — Arithmetic I
## Part 1: Divisibility & There Exists

[Lecture video (a) (in French)](https://youtu.be/q--b-OfoKH0)
[Lecture video (b) (in French)](https://youtu.be/Et27dAY1jcM)

Duration: 20 to 30 minutes
-/

-- LESSON
-- "There exists", denoted by ∃, is entered with '\exists'.
-- The assertion
--   ∃ x : E, P(x)
-- means that there exists an element x of E such that P(x) holds.

-- To prove an assertion with a "there exists",
-- you must provide Lean with a *witness* x satisfying the property.

-- Tip: don't forget the final 's' in '\exists'!

-- Here is the statement "there exists a real number whose square is 4".
theorem exemple1a :
    (∃ x : ℝ, x ^ 2 = 4) := by
  -- Just take x = 2!
  use 2
  norm_num

  -- Note that you do not have to declare x as a variable.
  -- Here x is a bound variable, introduced by "there exists".

-- Here is the theorem:
-- "for an integer n, one can find an integer m strictly greater than n^2".
theorem exemple1b (n : ℤ) :
    (∃ m : ℤ, m > n ^ 2) := by
  use n ^ 2 + 1
  linarith

-- Here is the statement that ℚ is dense in ℝ (but not the proof!).
theorem exemple1c (a b : ℝ) (h : a < b) :
    ∃ q : ℚ, (q > a) ∧ (q < b) := by
  sorry

-- This is a fundamental mathematical theorem, already in Mathlib.
-- You can replace 'sorry' with:
--   exact exists_rat_btwn h


-- EXERCISE 1

-- 1.a Show that x^2 - 4x + 3 vanishes on ℝ.
-- Give the statement and its proof.

-- 1.b For ε > 0, find an element strictly between 0 and ε.
-- The symbol 'ε' is entered with '\e' or '\epsilon'.
theorem exercice1b (ε : ℝ) (h : ε > 0) :
    ∃ x : ℝ, (x > 0) ∧ (x < ε) := by
  sorry

-- 1.c Prove this theorem, which introduces two "there exists" quantifiers.
-- Give the witnesses in their order of appearance (from left to right).
theorem exercice1c :
    ∃ x : ℤ, ∃ y : ℤ, x ^ 2 - y ^ 2 = 16 := by
  sorry

-- Note:
-- '∃ x : ℤ, ∃ y : ℤ, ...' can also be written '∃ x y : ℤ, ...'.


-- LESSON
-- In this chapter, we study arithmetic.
-- "Integer" will mean, depending on the context, a natural number (ℕ) or an integer (ℤ).

-- In this first worksheet, we work with integers (ℤ).

-- For integers a and b, we say that a divides b
-- if there exists an integer q such that b = a * q.

-- In Lean, we write 'a ∣ b'.
-- The "divides" symbol is entered with '\dvd'.

-- WARNING:
-- the vertical bar for absolute value |
-- (on the '6' key of your keyboard)
-- is **not** the right symbol: | and ∣ are different,
-- even if it is almost invisible to the naked eye.
-- Unfortunately, that's how it is.

-- Here is the definition of divisibility and the corresponding Lean theorem 'dvd_def':
--   a ∣ b ↔ ∃ q : ℤ, b = a * q : dvd_def

theorem exemple2 (n : ℤ) (h : n = 12) :
    6 ∣ n := by
  rw [dvd_def]
  rw [h]
  use 2
  norm_num

-- Notes (prove them in Lean if you like):
--   1 and -1 divide any integer n.
--   0 is divisible by any integer n.


-- EXERCISE 2

-- 2.a Show that (a - b) divides a^3 - b^3.
-- Hint: a^3 - b^3 = (a - b)(...)
theorem exercice2a (a b : ℤ) :
    (a - b) ∣ (a ^ 3 - b ^ 3) := by
  sorry

-- 2.b
-- State and prove the following "theorem":
-- there exists an integer n such that n^2 + 1 is divisible by 25.

-- Hint: use
--   simp only [dvd_def]
-- instead of 'rw [dvd_def]',
-- because 'rw' cannot always rewrite under a quantifier.


-- LESSON
-- Using a "there exists"
-- If you have the hypothesis h: "there exists x such that P(x)",
-- you obtain a witness k and a hypothesis P(k) with:
--   obtain ⟨k, hk⟩ := h
-- You now have P(k) at your disposal.

-- If a is the exponential of a real number, then a > 0.
theorem exemple3a (a : ℝ) (h : ∃ x : ℝ, Real.exp x = a) :
    a > 0 := by
  obtain ⟨x, hx⟩ := h
  rw [← hx]
  exact Real.exp_pos x

-- If a divides b and a divides c, then a divides b + c.
-- We use two "there exists" statements (the two divisibility assumptions)
-- and prove a third (for the conclusion).
theorem exemple3b (a b c : ℤ) (hb : a ∣ b) (hc : a ∣ c) :
    a ∣ b + c := by
  rw [dvd_def] at hb
  obtain ⟨k, hk⟩ := hb
  rw [dvd_def] at hc
  obtain ⟨l, hl⟩ := hc
  use k + l
  rw [hk, hl]
  rw [mul_add]

-- EXERCISE 3

-- 3.a
-- For real numbers a and b, if there exists x such that a = cos x and b = sin x,
-- then a^2 + b^2 = 1.
-- Hint: use one 'obtain' to retrieve x,
-- then a second 'obtain' to retrieve both sides of the "and".
theorem exercice3a (a b : ℝ)
    (h : ∃ x : ℝ, (Real.cos x = a) ∧ (Real.sin x = b)) :
    a ^ 2 + b ^ 2 = 1 := by
  sorry

-- 3.b
-- If a function f vanishes somewhere, then the function
-- obtained by multiplying f by g also vanishes.
theorem exercice3b (f g : ℝ → ℝ)
    (h : ∃ x : ℝ, f x = 0) :
    ∃ x : ℝ, f x * g x = 0 := by
  sorry

-- 3.c
-- If a divides b or a divides c, then a divides b * c.
theorem exercice3c (a b c : ℤ) (h : (a ∣ b) ∨ (a ∣ c)) :
    a ∣ b * c := by
  sorry

-- LESSON
-- Being even/odd
-- Here are the definitions of even and odd in Lean:
--   n even : ∃ k : ℤ, n = k + k     -- 'Even n'
--   n odd  : ∃ k : ℤ, n = 2 * k + 1 -- 'Odd n'

-- For example:
#eval Even 4   -- returns 'true'
#eval Odd 8    -- returns 'false'

-- If n is even, then n + 3 is odd.
theorem exemple4 (n : ℤ) :
    Even n → Odd (n + 3) := by
  -- Assume n is even:
  intro h
  -- So there exists l such that n = l + l:
  rw [Even] at h
  obtain ⟨l, hl⟩ := h
  -- I will write n + 3 = 2 * (l + 1) + 1:
  rw [Odd]
  use l + 1
  rw [hl]
  linarith

-- EXERCISE 4
-- Many things seem mathematically obvious,
-- but still need to be explained to Lean.

-- State and prove that an integer is even if and only if it is divisible by 2.

-- That is why there are hundreds of theorems in Lean/Mathlib.
-- Many are just fairly elementary rewrites.


-- LESSON
-- For some proofs, you need to distinguish several possible cases,
-- for example whether x is zero or not, positive or not, etc.

-- Another example: either n is even or it is odd.
-- For this, we use an elementary Lean theorem
-- that lets us distinguish the two cases.

-- Here 'Int.even_or_odd' states that an integer is either even or odd:
/-
  rcases Int.even_or_odd n with hpair | himpair
  · -- Here hpair : Even n
    sorry
  · -- Here himpair : Odd n
    sorry
-/


-- EXERCISE 5
-- For any integer n, the product n * (n + 1) is even.

-- Here is the proof structure to complete.
theorem exercice5 :
    ∀ n : ℤ, Even (n * (n + 1)) := by
  intro n
  rcases Int.even_or_odd n with h_pair | h_impair
  · -- 1st case. Here n is even
    sorry
  · -- 2nd case. Here n is odd
    sorry

-- Note: 'norm_num' could shorten the proof
-- by directly recognizing that certain integers are even or odd.
