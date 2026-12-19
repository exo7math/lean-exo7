import Mathlib

/-!
# Workshop 03 — Logic I
## Part 3 : Logical "And"

[Lecture video (in French)](https://youtu.be/OnvIeNqJ11Q)

Estimated time: 10 to 15 minutes
-/


-- LESSON
-- If P and Q are propositions, the new proposition
--   "P and Q"
-- is true exactly when P is true and Q is true.

-- In logic and in Lean, "and" is written "∧" (\and).

-- Using an "and" is easy.
-- If we have "h : P ∧ Q", then P and Q are available
-- as h.1 and h.2 respectively
-- or by writing 'obtain ⟨hP, hQ⟩ := h'
-- These are angle brackets, not parentheses
-- type '\<' and '\>' to obtain them


theorem example1 (x y : ℝ) (h : (x = 2) ∧ (3 * x + 2 * y = 1)) :
    y = -5 / 2 := by
  -- extract the two parts of the "and"
  obtain ⟨hP, hQ⟩ := h
  -- use these new hypotheses
  rw [hP] at hQ
  linarith [hQ]


-- We recover modus ponens, of course
theorem example2 (P Q : Prop) (h : P ∧ (P → Q)) :
    Q := by
  obtain ⟨hP, himp⟩ := h
  apply himp
  exact hP


-- LESSON
-- A theorem can also provide an "and", for example
-- antisymmetry of an order relation
--	x = y ↔ ((x ≤ y) ∧ (y ≤ x)) : le_antisymm_iff


-- EXERCISE 1
-- 1.a Extract the two parts of the "and" and complete the proof.

theorem exercise1a (x y : ℝ) (h : (x ^ 2 + y ^ 2 = 25) ∧ (x ^ 2 = 16)) :
    y ^ 2 = 9 := by
  sorry

-- 1.b
-- Use this equivalence involving the absolute value,
--  |x| ≤ a ↔ -a ≤ x ∧ x ≤ a : abs_le
-- to prove the theorem:

theorem exercise1b (x : ℝ) (h : |x - 2| ≤ 1) :
    x ≥ 0 := by
  sorry

-- 1.c
-- Can you give a proof for this more abstract question?
-- Hint: 'obtain' extracts all the hypotheses
-- even when there are several "and" connectives

theorem exercise1c (P Q R S : Prop) (h : P ∧ (P → (Q ∧ R)) ∧ (R ↔ S)) :
    S := by
  sorry


-- LESSON
-- How do we prove a proposition containing "and"?
-- We must provide *two* proofs,
-- one for the left-hand side and one for the right-hand side
-- Use the keyword 'constructor'
-- followed by the two proofs
-- These two proof blocks start with '·' (a middle dot)
-- obtained by typing '\.' or '\dot'


theorem example3 (x y : ℝ) (h : x + y = 2) :
    ((x + y) ^ 2 = 4) ∧ (x * y ≤ 1) := by
  constructor
  -- First prove the left-hand side of the "and":
  · rw [h]
    norm_num
  -- Then the right-hand side:
  · have hxy : 4 * x * y = (x + y) ^ 2 - (x - y) ^ 2 := by ring
    rw [h] at hxy
    have hsquare : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
    linarith

-- LESSON
-- All work done in a block is "local",
-- the goal of the block and the hypotheses added to it
-- are left behind when moving to the next block.
-- The global hypotheses remain available in every block.


-- EXERCISE 2
-- 2.a Prove the following theorem.
-- Start by splitting the proof in two with 'constructor'

theorem exercise2a (x y : ℝ) (h : y = (x - 1) ^ 2 + 2) :
    (y = x ^ 2 - 2 * x + 3) ∧ (y ≥ 2) := by
  sorry

-- 2.b Here is an "and" to prove.
-- One side is a simple substitution,
-- for the other, use an implication

theorem exercise2b (x : ℝ) (f g : ℝ → ℝ)
    (hx : x = 2)
    (h1 : x ≥ 1 → f x = 0)
    (h2 : g x = x ^ 2 - 4) :
    (f x = 0) ∧ (g x = 0) := by
  sorry

-- 2.c Let x be a real number such that -3 ≤ x ≤ 2.
-- State and prove bounds for |x-1|
-- using these hypotheses.

-- Hints: use this theorem
--  |x| ≤ a ↔ -a ≤ x ∧ x ≤ a : abs_le
-- and 'linarith' will finish very quickly.


-- LESSON
-- Tip. To change the order in which you give
-- the proofs of 'P ∧ Q',
-- add the keyword 'swap' after 'constructor'
/-
  constructor
  swap
  · sorry -- proof of Q
  · sorry -- proof of P
-/


-- EXERCISE 3
-- I had written a proof that:
-- if x^2 + y^2 = 0, then x = 0 and y = 0
-- but the lines were shuffled and the indentation was lost.
-- Reconstruct this theorem!

/-
constructor
exact sq_eq_zero_iff.mp hx
exact sq_eq_zero_iff.mp hy
· have hx : x ^ 2 = 0 := by
· have hy : y ^ 2 = 0 := by
linarith [sq_nonneg x, sq_nonneg y]
linarith [sq_nonneg x, sq_nonneg y]
theorem exercise3 (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) :
(x = 0) ∧ (y = 0) := by
-/
