import Mathlib

/-!
# Solutions 03 — Logic I
## Part 5 : Proving an Implication

[Lecture video (in French)](https://youtu.be/EZvrh5daEvk)

Solutions to `workshop03-5.lean`.
-/


-- EXERCISE 1
-- Give the (easy) proofs of these three theorems.

-- SOLUTION

theorem exercise1a (x y : ℝ) :
    (x = -y) → (|x| = |y|) := by
  intro h
  rw [h]
  norm_num

theorem exercise1b (P Q : Prop) : P → (P ∨ Q) := by
  intro hP
  -- Hypothesis: hP : P
  -- Goal: P ∨ Q
  left
  -- Goal: P
  exact hP

theorem exercise1c (n : ℕ) :
    ((n ≥ 2) ∧ (n ≤ 10)) → ((n ^ 2 ≥ 4) ∧ (n ^ 2 ≤ 100)) := by
  intro h
  obtain ⟨h1, h2⟩ := h
  constructor
  · nlinarith
  · nlinarith


-- EXERCISE 2
-- Prove the following equivalence.
-- Hint:
--   exp(x) > 0 : Real.exp_pos

-- SOLUTION

theorem exercise2a (x : ℝ) :
    (x * (Real.exp x) = 0) ↔ (x = 0) := by
  constructor
  -- Forward direction →
  · intro h1
    have hexp : Real.exp x > 0 := Real.exp_pos x
    nlinarith
  -- Backward direction ←
  · intro h2
    rw [h2]
    rw [zero_mul]


-- EXERCISE 3
-- Comment on the statement, the blocks, each line and the theorems used.

-- SOLUTION

-- For real x and y, we will prove:
--  (|x - y| = 0) ↔ (x = y)
-- In other words, the distance between x and y is zero
-- if and only if x = y.
-- We immediately see that the backward direction is obvious.
-- The forward direction is the interesting part.

-- Here are the theorems we will use:
--   |0| = 0 : abs_zero
--   |x| = |y| ↔ (x = y) ∨ (x = -y) : abs_eq_abs
--   a - b = 0 ↔ a = b : sub_eq_zero
--   -0 = 0 : neg_zero

theorem exercise3 (x y : ℝ) :
    (|x - y| = 0) ↔ (x = y) := by
  -- proof of both implications:
  constructor
  -- start with the backward direction, which is easier:
  swap
  -- Backward direction ←
  · -- Assume x = y:
    intro h2
    -- Replace x with y in |x - y| = 0:
    rw [h2]
    -- We obtain |y - y| = 0, which Lean verifies:
    norm_num
  -- Forward direction →
  · -- Assume |x - y| = 0:
    intro h1
    -- Rewrite the hypothesis h1 as |x - y| = |0|:
    rw [← abs_zero] at h1
    -- Apply the theorem about equality of two absolute values:
    have hor := abs_eq_abs.mp h1
    -- We obtain x - y = 0 or x - y = -0:
    rcases hor with hor1 | hor2
    · -- First case of the "or": x - y = 0
      -- becomes x = y:
      rw [sub_eq_zero] at hor1
      exact hor1
    · -- Second case of the "or": x - y = -0
      -- also becomes x = y:
      rw [neg_zero, sub_eq_zero] at hor2
      exact hor2


-- EXERCISE 4
-- Optional: much more abstract and fairly long
-- State and prove this equivalence:
--   ((P ∨ Q) → (P ∧ Q)) ↔ (P ↔ Q)
-- where P and Q are two propositions (P Q : Prop).

-- Requires a good understanding of implication, equivalence, "and" and "or"

-- SOLUTION

theorem exercise4 (P Q : Prop) :
    ((P ∨ Q) → (P ∧ Q)) ↔ (P ↔ Q) := by
  constructor -- to prove the main equivalence
  -- A. Forward direction →
  · intro h1
    constructor -- to prove the equivalence P ↔ Q
    -- prove P → Q
    · intro hP
      have hor : P ∨ Q := by
        left
        exact hP
      have hand : P ∧ Q := by
        apply h1
        exact hor
      obtain ⟨hPP, hQQ⟩ := hand
      exact hQQ
    -- then prove Q → P
    · intro hQ
      have hor : P ∨ Q := by
        right
        exact hQ
      have hand : P ∧ Q := by
        apply h1
        exact hor
      obtain ⟨hPP, hQQ⟩ := hand
      exact hPP
  -- B. Backward direction ←
  · intro h2
    intro hor
    rcases hor with hP | hQ
    · -- First case: we have P
      -- we must prove P ∧ Q
      constructor
      -- we have P directly
      · exact hP
      -- we have P and P → Q, so Q
      · apply h2.mp
        exact hP
    · -- Second case: we have Q
      -- we must prove P ∧ Q
      constructor
      -- We have Q and Q → P, so P
      · apply h2.mpr
        exact hQ
      -- We have Q directly
      · exact hQ
