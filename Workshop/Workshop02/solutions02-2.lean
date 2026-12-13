import Mathlib

/-!
# Solutions 02 — Induction and Finite Sums
## Part 2 : Working on the Goal and Hypotheses

[Solutions video (in French)](https://youtu.be/wY2UmaJ350I)

Solutions to `workshop02-2.lean`.
-/

-- EXERCISE 1
-- Using the list of lemmas at the end of `workshop02-2.lean`,
-- prove the following theorems
-- (without using 'ring', ...)

-- SOLUTION

theorem exercise1a (a b c : ℝ) :
    a + 1 + c * b = a + b * c + 1 := by
  -- let us work on the left-hand side:
  rw [add_assoc]
  rw [add_comm 1 (c * b)]
  rw [mul_comm]
  rw [← add_assoc]


theorem exercise1b (n : ℕ) :
    2 ^ (n + 1) * 2 ^ 0 + 2 ^ n * 3 = 2 ^ n * 5 := by
  rw [pow_zero, mul_one, pow_succ]
  rw [← mul_add]


theorem exercise1c (x y : ℝ) :
    (2 * x + 3) + y * x = x * (y + 2) + 3 := by
  -- we will transform everything into x * y + 2 * x + 3
  -- right-hand side
  rw [mul_add x y 2]
  rw [mul_comm x 2]
  -- left-hand side:
  rw [add_comm]
  rw [← add_assoc]
  rw [mul_comm x y]


-- EXERCISE 2
-- 2.a Use 'rw' with 'mul_add' and the wildcard

-- SOLUTION

theorem exercise2a (a b c d : ℝ) :
    a * (b + c) + b * (c + d) =
    a * (b + c) + (b * c + b * d) := by
  rw [mul_add b _ _]

-- 2.b Use 'nth_rw' with 'pow_two'.

theorem exercise2b (x y : ℝ) :
    x * x + y * y = x * x + y ^ 2 := by
  nth_rw 2 [← pow_two]


-- EXERCISE 3
-- We are given two functions f and g with:
--   f(u) = v
--   g(v) = 1
-- setting w = g(f(u)), show that w = 1
-- (So we need to show that g(f(u)) = 1.)

-- SOLUTION

theorem exercise3 (f g : ℝ → ℝ) (u v w : ℝ)
    (h1 : f u = v)
    (h2 : g v = 1)
    (h3 : w = g (f u)) :
    w = 1 := by
  rw [← h1] at h2
  rw [← h3] at h2
  exact h2


-- EXERCISE 4
-- Work on the hypotheses *and* the goal to prove the following theorem:

-- SOLUTION

theorem exercise4 (a b c d : ℝ) (h1 : a + b = c * d)
    (h2 : a + d * b = d) (h3 : d = -1) :
    b ^ 2 - a ^ 2 = -c := by
  -- Simplify h1 and h2 using h3
  rw [h3] at h1
  rw [h3] at h2
  ring_nf at h2
  -- Recognise a standard algebraic identity
  have h4 : b ^ 2 - a ^ 2 = - (a - b) * (a + b) := by ring
  -- change the goal
  rw [h4]
  -- recognise h1 and h2
  rw [h1, h2]
  ring
