import Mathlib

/-!
# Solutions 03 — Logic I
## Part 1 : Using an Implication

[Lecture video (in French)](https://youtu.be/dHg_5DO4jvQ)

Solutions to `workshop03-1.lean`.
-/

-- Monotonicity of the exponential function, assumed in the worksheet.
theorem exp_increasing (x y : ℝ) :
    (x < y) → (Real.exp x < Real.exp y) := by
  exact Real.exp_lt_exp.mpr


-- EXERCISE 1
-- Let n and m be natural numbers. We know:
--   n < m → n+1 < m+1 : Nat.succ_lt_succ
-- 1.a Assuming n < m, prove n+1 < m+1
-- 1.b Then prove n+2 < m+2

-- SOLUTION

theorem exercise1a (n m : ℕ) (h : n < m) :
    n + 1 < m + 1 := by
  apply Nat.succ_lt_succ
  exact h

theorem exercise1b (n m : ℕ) (h : n < m) :
    n + 2 < m + 2 := by
  -- Either repeat the whole argument
  -- have h1 : n + 1 < m + 1 := by
  --   apply Nat.succ_lt_succ
  --   exact h
  -- Or use question 1.a
  have h1 : n + 1 < m + 1 := by
    exact exercise1a n m h
  -- Then add 1 once more
  have h2 : (n + 1) + 1 < (m + 1) + 1 := by
    apply Nat.succ_lt_succ
    exact h1
  rw [add_assoc, add_assoc] at h2
  exact h2


-- EXERCISE 2
-- Complete the proof using monotonicity of the exponential function.
-- Recall: exp(0) = 1 : Real.exp_zero

-- SOLUTION

theorem exercise2 (x : ℝ) (hx : 0 < x) :
    1 < Real.exp x := by
  have h0 : Real.exp 0 < Real.exp x := by
    apply exp_increasing 0 x
    exact hx
  rw [Real.exp_zero] at h0
  exact h0


-- EXERCISE 3
-- A little abstract, but three lines are enough!

-- SOLUTION

theorem exercise3 (P Q R : Prop) (hP : P) (hPQ : P → Q) (hQR : Q → R) :
    R := by
  apply hQR
  apply hPQ
  exact hP


-- EXERCISE 4
-- Here are two equivalences
--   0 ≤ b - a ↔ a ≤ b : sub_nonneg
--   Real.exp a ≤ Real.exp b ↔ a ≤ b : Real.exp_le_exp


-- Prove the following result
-- using the appropriate implication from
-- each equivalence

-- SOLUTION

theorem exercise4 (x y : ℝ) (h : 0 ≤ y - x) :
    Real.exp x ≤ Real.exp y := by
  have hxy : x ≤ y := by
    apply sub_nonneg.mp
    exact h
  apply Real.exp_le_exp.mpr
  exact hxy


-- EXERCISE 5
-- Here is a simple equivalence
--   x^2 = 0 ↔ x = 0 : sq_eq_zero_iff
-- Use it to prove the following theorem

-- SOLUTION

theorem exercise5 (P Q : Prop) (a b : ℝ)
    (h1 : P ↔ Q) (h2 : Q) (h3 : P → (a + b) ^ 2 = 0) :
    a + b = 0 := by
  have h4 : (a + b) ^ 2 = 0 := by
    apply h3
    apply h1.mpr
    exact h2
  apply sq_eq_zero_iff.mp
  exact h4
