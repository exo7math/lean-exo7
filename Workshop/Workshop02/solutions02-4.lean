import Mathlib

/-!
# Solutions 02 — Induction and Finite Sums
## Part 4 : Recursively Defined Sequences

[Solutions video (in French)](https://youtu.be/T0neGKHBM7Y)

Solutions to `workshop02-4.lean`.
-/

-- EXERCISE 1
-- Prove the closed formula for (v(n))^2 for this recursively defined sequence.

def v : ℕ → ℝ
  | 0 => 1
  | n + 1 => - 2 * v n

-- Hint: you may use 'neg_sq', but you do not have to
-- (-x)^2 = x^2 : neg_sq x

-- SOLUTION

theorem exercise1 (n : ℕ) :
    (v n) ^ 2 = 4 ^ n := by
  induction n with
  | zero =>
    unfold v
    norm_num
  | succ n ih =>
    unfold v
    have hv : (- 2 * v n) ^ 2 = 4 * (v n) ^ 2 := by ring
    rw [hv]
    rw [ih]
    ring


-- EXERCISE 2
-- Geometric sequence with first term 1 and common ratio q

def g (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => q * g q n

-- The nth term of the sequence g(q,n) is written as 'g q n'

-- SOLUTION

theorem exercise2 (q : ℝ) (n : ℕ) :
    g q n = q ^ n := by
  induction n with
  | zero =>
    unfold g
    norm_num
  | succ n ih =>
    unfold g
    rw [ih]
    ring


-- EXERCISE 3
-- Arithmetic sequence with first term a0 and common difference r
-- Complete the statement and provide the proof

def a (a0 r : ℝ) : ℕ → ℝ
  | 0 => a0
  | n + 1 => a a0 r n + r

-- The nth term of the sequence is written as 'a a0 r n'

-- SOLUTION

theorem exercise3 (a0 r : ℝ) (n : ℕ) :
    a a0 r n = (n : ℝ) * r + a0 := by
  induction n with
  | zero =>
    unfold a
    norm_num
  | succ n ih =>
    unfold a
    rw [ih]
    push_cast
    ring
