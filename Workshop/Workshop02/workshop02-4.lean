import Mathlib

/-!
# Workshop 02 — Induction and Finite Sums
## Part 4 : Recursively Defined Sequences

[Lecture video (in French)](https://youtu.be/9oUAyKuDMBQ)

Studying recursively defined sequences.

Estimated time: 10 to 15 minutes
-/

-- LESSON
-- A sequence is defined recursively by giving:
--   its first term u(0)
--   and a recurrence relation defining u(n+1) in terms of u(n)

def u : ℕ → ℝ
  | 0 => 1
  | n + 1 => u (n) + 2 * n + 1

-- Note that a sequence is like a function from ℕ to ℝ.
-- It maps 0 to u(0), 1 to u(1), ...

-- Here we can find a closed formula for u(n):
-- u(n) = n^2 + 1

-- To unfold the definition, write 'unfold u' or 'rw [u]'
-- The reverse operation would be 'rw [← u]'

theorem example1 (n : ℕ) :
    u (n) = n ^ 2 + 1 := by
  induction n with
  | zero =>
    unfold u -- replace u(0) with its definition
    norm_num
  | succ n ih =>
    unfold u  -- replace u(n+1) with its definition
    rw [ih]
    push_cast
    ring


-- EXERCISE 1
-- Prove the closed formula for (v(n))^2 for this recursively defined sequence.

def v : ℕ → ℝ
  | 0 => 1
  | n + 1 => - 2 * v n

-- Hint: you may use 'neg_sq', but you do not have to
-- (-x)^2 = x^2 : neg_sq x

theorem exercise1 (n : ℕ) :
    (v n) ^ 2 = 4 ^ n := by
  sorry


-- EXERCISE 2
-- Geometric sequence with first term 1 and common ratio q

def g (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => q * g q n

-- The nth term of the sequence g(q,n) is written as 'g q n'

theorem exercise2 (q : ℝ) (n : ℕ) :
    g q n = q ^ n := by
  sorry


-- EXERCISE 3
-- Arithmetic sequence with first term a0 and common difference r
-- Complete the statement and provide the proof

def a (a0 r : ℝ) : ℕ → ℝ
  | 0 => a0
  | n + 1 => a a0 r n + r

-- The nth term of the sequence is written as 'a a0 r n'

-- theorem exercise3 (a0 r : ℝ) (n : ℕ) :
