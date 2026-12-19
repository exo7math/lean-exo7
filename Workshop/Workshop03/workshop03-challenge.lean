import Mathlib

/-!
# Workshop 03 — Logic I
## Challenge

Estimated time: 30 to 40 minutes
-/


-- EXERCISE 1
-- 1.a
-- Among the following hypotheses,
-- only one is useful for proving that x ^ 2 ≤ 4.
-- Which one?
-- h1 : (x ≥ 0) ∨ (x ≤ 2)
-- h2 : (x > 0) ∧ (x ≤ 1)
-- h3 : (x = 2) → (x ^ 2 = 4)
-- h4 : (x ^ 2 = 0) ↔ (x = 0)
-- Write the statement with the right hypothesis and give the proof.
-- The proof can be completed with 'nlinarith'.


-- 1.b
-- Among the following hypotheses, only one is unnecessary.
-- Which one?
-- Then give the proof.

theorem exercise1b (P Q R : Prop)
    (h1 : P)
    (h2 : R ↔ Q)
    (h3 : Q → P)
    (h4 : P → Q) :
    R := by
  sorry


-- 1.c
-- Among the following hypotheses,
-- keep only those that are useful.
-- And complete the proof.

theorem exercise1c (P Q R : Prop)
    (h1 : Q)
    (h2 : P ∨ Q)
    (h3 : Q ∧ R)
    (h4 : R ↔ P)
    (h5 : P → Q) :
    P := by
  sorry


-- EXERCISE 2
-- Let f : ℝ → ℝ and let x be real.
-- If f(-x) = f(x) and f(-x) = -f(x), prove that f(x) = 0.
-- In other words, a function that is both even and odd is the zero function.

theorem exercise2 (f : ℝ → ℝ) (x : ℝ) :
    ((f (-x) = f x) ∧ (f (-x) = -f x)) → (f x = 0) := by
  sorry


-- EXERCISE 3
-- We will prove that if the distance between x and l is at most r,
-- then x belongs to the interval [l - r, l + r].

-- Hint:
--   |x| ≤ a ↔ -a ≤ x ∧ x ≤ a : abs_le

theorem exercise3 (x l r : ℝ) :
    (|x - l| ≤ r) → ((x ≥ l - r) ∧ (x ≤ l + r)) := by
  sorry


-- EXERCISE 4

def f (x : ℝ) : ℝ := x ^ 2

-- 4.a Prove that f is nondecreasing on [0, +∞).

theorem exercise4a (x y : ℝ) :
    ((x ≥ 0) ∧ (x ≤ y)) → f x ≤ f y := by
  sorry


def u (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => f (u a n)

-- 4.b
-- If a = 0 or a = 1, prove by induction that the sequence (u_n) is constant.

theorem exercise4b (a : ℝ) (n : ℕ) :
    ((a = 0) ∨ (a = 1)) → (u a n = u a (n + 1)) := by
  sorry


-- 4.c
-- Prove that if 0 < a < 1, then the sequence is nonincreasing.
-- Give a statement and its proof by induction.
-- You may use question 4.a.


-- For information: if a > 1, then the sequence (u_n) is nondecreasing.
