import Mathlib

/-!
# Solutions 02 — Induction and Finite Sums
## Part 3 : Applying Functions

[Solutions video (in French)](https://youtu.be/OGTH83_dVbM)

Solutions to `workshop02-3.lean`.
-/

-- EXERCISE 1
-- Write the proof using the function F.

-- SOLUTION

theorem exercise1 (a b : ℝ) (h : a ^ 2 = 2 * b) :
    a ^ 4 = 4 * b ^ 2 := by
  let F (x : ℝ) : ℝ := x ^ 2
  have hf := congrArg F h
  unfold F at hf
  ring_nf at hf
  rw [mul_comm] at hf
  exact hf


-- EXERCISE 2
-- State and prove the theorem:
-- if exp(x) = exp(y), then x = y
-- Recall that ln(exp(x)) = x: Real.log_exp x

-- SOLUTION

theorem exercise2 (x y : ℝ) (h : Real.exp x = Real.exp y) :
    x = y := by
  have hf := congrArg Real.log h
  rw [Real.log_exp, Real.log_exp] at hf
  exact hf


-- EXERCISE 3
-- Prove the following theorem by induction on n.
-- In the inductive step, apply the function f(t) = 2t^2-1 to ih
-- inspired by the lemma:
-- cos(2*t) = 2*cos(t)^2 - 1 : Real.cos_two_mul

-- SOLUTION

theorem exercise3 (x : ℝ) (h : Real.cos x = 1) (n : ℕ) :
    Real.cos ((2 : ℝ) ^ n * x) = 1 := by
  induction n with
  | zero =>
    norm_num
    rw [h]
  | succ n ih =>
    let f (t : ℝ) : ℝ := 2 * t ^ 2 - 1
    have h1 := congrArg f ih
    unfold f at h1
    rw [← Real.cos_two_mul] at h1
    ring_nf at h1
    ring_nf
    exact h1
