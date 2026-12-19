import Mathlib

/-!
# Solutions 03 — Logic I
## Part 3 : Logical "And"

[Lecture video (in French)](https://youtu.be/OnvIeNqJ11Q)

Solutions to `workshop03-3.lean`.
-/


-- EXERCISE 1
-- 1.a Extract the two parts of the "and" and complete the proof.

-- SOLUTION

theorem exercise1a (x y : ℝ) (h : (x ^ 2 + y ^ 2 = 25) ∧ (x ^ 2 = 16)) :
    y ^ 2 = 9 := by
  obtain ⟨hP, hQ⟩ := h
  rw [hQ] at hP
  linarith [hP]

-- 1.b
-- Use this equivalence involving the absolute value,
-- to prove the theorem:
--  |x| ≤ a ↔ -a ≤ x ∧ x ≤ a : abs_le

theorem exercise1b (x : ℝ) (h : |x - 2| ≤ 1) :
    x ≥ 0 := by
  have hand : -1 ≤ x - 2 ∧ x - 2 ≤ 1 := by
    apply abs_le.mp
    exact h
  -- Short version
  -- have hand := abs_le.mp h
  obtain ⟨h1, h2⟩ := hand
  linarith [h1]

-- 1.c
-- Can you give a proof for this more abstract question?
-- Hint: 'obtain' extracts all the hypotheses
-- even when there are several "and" connectives

theorem exercise1c (P Q R S : Prop) (h : P ∧ (P → (Q ∧ R)) ∧ (R ↔ S)) :
    S := by
  obtain ⟨h1, h2, h3⟩ := h
  apply h3.mp
  have hR : Q ∧ R := by
    apply h2
    exact h1
  exact hR.2


-- EXERCISE 2
-- 2.a Prove the following theorem.
-- Start by splitting the proof in two with 'constructor'

-- SOLUTION

theorem exercise2a (x y : ℝ) (h : y = (x - 1) ^ 2 + 2) :
    (y = x ^ 2 - 2 * x + 3) ∧ (y ≥ 2) := by
  constructor
  · rw [h]
    ring
  · have hsquare : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
    rw [h]
    linarith

-- 2.b Here is an "and" to prove.
-- One side is a simple substitution,
-- for the other, use an implication

theorem exercise2b (x : ℝ) (f g : ℝ → ℝ)
    (hx : x = 2)
    (h1 : x ≥ 1 → f x = 0)
    (h2 : g x = x ^ 2 - 4) :
    (f x = 0) ∧ (g x = 0) := by
  constructor
  · -- Use an implication
    apply h1
    rw [hx]
    norm_num
  · -- Use an equality
    rw [h2, hx]
    norm_num

-- 2.c Let x be a real number such that -3 ≤ x ≤ 2.
-- State and prove bounds for |x-1|.

theorem exercise2c (x : ℝ) (h1 : -3 ≤ x) (h2 : x ≤ 2) :
    |x - 1| ≤ 4 := by
  apply abs_le.mpr
  constructor
  · linarith
  · linarith


-- EXERCISE 3
-- Reconstruct the theorem whose lines were shuffled.

-- SOLUTION

theorem exercise3 (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) :
    (x = 0) ∧ (y = 0) := by
  constructor
  · have hx : x ^ 2 = 0 := by
      linarith [sq_nonneg x, sq_nonneg y]
    exact sq_eq_zero_iff.mp hx
  · have hy : y ^ 2 = 0 := by
      linarith [sq_nonneg x, sq_nonneg y]
    exact sq_eq_zero_iff.mp hy
