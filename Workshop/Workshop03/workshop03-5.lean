import Mathlib

/-!
# Workshop 03 — Logic I
## Part 5 : Proving an Implication

[Lecture video (in French)](https://youtu.be/EZvrh5daEvk)

How to prove an implication and an equivalence.

Estimated time: 15 to 20 minutes
-/

-- LESSON
-- To prove P → Q,
-- assume P is True and then prove that Q is True.
-- In Lean, when the goal is 'P → Q',
-- the keyword 'intro'
--   . adds the hypothesis P
--   . changes the goal to Q


theorem example1 (a b : ℝ) :
    (a = 0) → (a * b = 0) := by
  intro h
  -- We now have h : a = 0
  -- The new goal is a*b = 0:
  rw [h]
  rw [zero_mul]

-- LESSON
-- Proving the implication 'P → Q' is the same
-- as proving 'Q' under the hypothesis 'h : P'
-- The proof is the same,
-- only the presentation changes.

/-
-- "Hypothesis-Conclusion" form
theorem example (h : P) : Q := by
  ... proof

-- "Implication" form
theorem example : P → Q := by
  intro h
  ... same proof
-/


-- EXERCISE 1
-- Give the (easy) proofs of these three theorems.

theorem exercise1a (x y : ℝ) :
    (x = -y) → (|x| = |y|) := by
  sorry

theorem exercise1b (P Q : Prop) : P → (P ∨ Q) := by
  sorry

theorem exercise1c (n : ℕ) :
    ((n ≥ 2) ∧ (n ≤ 10)) → ((n ^ 2 ≥ 4) ∧ (n ^ 2 ≤ 100)) := by
  sorry

-- LESSON
-- By definition,
-- P ↔ Q means (P → Q) and (Q → P)
-- So we prove an equivalence in Lean
-- just as we prove a logical "and"
-- joining two implications

theorem example2 (x y : ℝ) :
    (y = 2 * x - 3) ↔ (6 * (x - 1) - 3 * y = 3) := by
  constructor
  -- Forward direction → (mp)
  · intro hmp
    rw [hmp]
    ring
  -- Backward direction ← (mpr)
  · intro hmpr
    linarith


-- EXERCISE 2
-- Prove the following equivalence.
-- Hint:
--   exp(x) > 0 : Real.exp_pos

theorem exercise2a (x : ℝ) :
    (x * (Real.exp x) = 0) ↔ (x = 0) := by
  sorry

-- EXERCISE 3

-- Here is a theorem and its proof
-- Comment on the statement, the blocks and each line,
-- as well as the theorems used

-- Write one line of commentary for each line of code,
-- so that someone reading a printed copy of the code
-- could understand it.


theorem exercise3 (x y : ℝ) :
    (|x - y| = 0) ↔ (x = y) := by
  constructor
  swap
  · intro h2
    rw [h2]
    norm_num
  · intro h1
    rw [← abs_zero] at h1
    have hor := abs_eq_abs.mp h1
    rcases hor with hor1 | hor2
    · rw [sub_eq_zero] at hor1
      exact hor1
    · rw [neg_zero, sub_eq_zero] at hor2
      exact hor2


-- EXERCISE 4
-- Optional: much more abstract and fairly long
-- State and prove this equivalence:
--   ((P ∨ Q) → (P ∧ Q)) ↔ (P ↔ Q)
-- where P and Q are two propositions (P Q : Prop).

-- Requires a good understanding of implication, equivalence, "and" and "or"
