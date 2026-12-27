import Mathlib

/-!
# Workshop 04 — Arithmetic I
## Challenge

Duration: 30 to 40 minutes
-/



-- EXERCISE 1
-- Theorem: if the integer n is the sum of two squares,
-- then so is 2*n.
-- Hint: if n = a^2 + b^2,
-- calculate (a+b)^2 + (a-b)^2.

theorem exerice1 (n : ℤ)
    (h : ∃ a b : ℤ, n = a ^ 2 + b ^ 2) :
    ∃ c d : ℤ, 2 * n = c ^ 2 + d ^ 2 := by
  sorry




-- EXERCISE 2

-- We want to show that 3^2027 + 1 is even.
-- To do so, state and prove the following results.

-- 2.a The product of two odd integers is odd.
-- Name the theorem 'impair_mul'.

-- 2.b Every natural-number power of an odd integer is odd.
-- Name the theorem 'impair_pow' and use question 2.a.

-- 2.c An integer is odd if and only if its successor is even.
-- Name the theorem 'impair_pair'.

-- 2.d Deduce that 3^n + 1 is even for n = 2027.
-- Give the statement and proof of the theorem.



-- EXERCISE 3
-- ℝ is Archimedean

theorem archimedien :
    ∀ x : ℝ, ∃ n : ℕ, n > x := by
  intro x
  exact exists_nat_gt x


-- 3.a State this theorem in a sentence in English.

-- 3.b Deduce that for every ε > 0, there exists a natural number n
-- such that 0 < 1/n < ε. Give the statement and proof.

-- Remark: this is a very simplified case of the density of ℚ in ℝ
-- (here just around 0).

-- Help: to simplify your work, you may prove
-- only the "1/n < ε" part (but do not take n = 0).

-- Useful theorems are listed below.

-- Hints:
-- * Write '1 / (n : ℝ)' and not '1 / n'
-- * You need to construct intermediate inequalities
--   with 'positivity' and 'linarith' to obtain the desired inequalities
-- * You may just prove 1/n < ε; that is already quite good

-- Useful theorems:
-- 1 / (1 / x) = x : one_div_one_div
-- 1 / b < 1 / a : one_div_lt_one_div_of_lt h1 h2
--   with h1 : 0 < a and h2 : a < b

-- Simplified version: just "1/n < ε", without choosing n = 0.
theorem exercice3 (ε : ℝ) (he : ε > 0) :
    ∃ n : ℕ, 1 / (n : ℝ) < ε := by
  sorry
