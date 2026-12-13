import Mathlib

/-!
# Workshop 02 — Induction and Finite Sums
## Part 2 : Working on the Goal and Hypotheses

[Lecture video (a) (in French)](https://youtu.be/g9C6NVrjfVA)
[Lecture video (b) (in French)](https://youtu.be/RWOVsWPkEPQ)

How to modify the goal and hypotheses in a proof.

Estimated time: 20 to 30 minutes
-/

-- LESSON
-- Lean is very strict:
-- for two things to be equal, they need to be identical in its eyes!
-- This can be frustrating in practice

-- Example:
-- 2 + (a * 3 + c) = 3 * a + c + 2
-- requires a justification.
-- Of course, we could use 'ring' here,
-- but 'ring' is a powerful tool
-- and in some situations we will not be able to use it.
-- Lean treats as identical only expressions that are very elementary
-- or unfold to the same thing by definition (e.g. '2 + 3 = 5', 'n + 0 = n', but not '0 + n = n'!).

-- It is therefore important to develop the technical skills
-- needed to overcome these difficulties.

-- Think of these challenges as your daily Sudoku:
-- a small intellectual puzzle,
-- and with practice you will get there each time.

-- Here are some things to keep in mind:
-- a + b + c means (a + b) + c
-- even when the parentheses are not displayed, you need to picture them mentally.
-- Associativity of addition is expressed by a theorem that you can use with 'rw'
-- forwards or backwards (with ←):
-- (a + b) + c = a + (b + c) : add_assoc

-- Another example: multiplication is commutative:
-- a * b = b * a : mul_comm


-- How do we use them?
-- Consider the goal:
--   (2 + a * 3) + c = (3 * a + c) + 2
-- The instruction:
--   rw [mul_comm a 3]
-- changes the goal to:
--   (2 + 3 * a) + c = (3 * a + c) + 2

-- If we then use
--   rw [add_assoc]
-- the goal becomes:
--   2 + (3 * a + c) = (3 * a + c) + 2
-- Finally, 'rw [add_comm]' swaps the terms of the addition on the left,
-- so both sides are identical.

theorem example1 (a c : ℝ) :
    (2 + a * 3) + c = (3 * a + c) + 2 := by
  rw [mul_comm a 3]
  rw [add_assoc]
  rw [add_comm]


-- A more complete list of lemmas is given at the end of this file.


-- EXERCISE 1
-- Using the list of lemmas at the end of this file,
-- prove the following theorems
-- (without using 'ring', ...)

theorem exercise1a (a b c : ℝ) :
    a + 1 + c * b = a + b * c + 1 := by
  sorry


theorem exercise1b (n : ℕ) :
    2 ^ (n + 1) * 2 ^ 0 + 2 ^ n * 3 = 2 ^ n * 5 := by
  sorry


theorem exercise1c (x y : ℝ) :
    (2 * x + 3) + y * x = x * (y + 2) + 3 := by
  sorry


-- LESSON
-- Consider the example 'rw [mul_comm]'
-- If there are several identical occurrences, they are all replaced.
-- If there are several different occurrences (for example a * b + c * d),
-- only the first is replaced.

-- We can perform targeted rewrites:

-- 1. by specifying all the arguments
-- e.g. rw [mul_comm a b]

-- 2. using '_' as a wildcard,
-- e.g. rw [mul_comm _ b]
-- will try to transform 'x * b' into 'b * x', for the given b
-- and the first matching term 'x'

-- 3. by replacing only the nth matching occurrence
-- e.g. nth_rw 2 [mul_comm]
-- replaces 'x * y' with 'y * x' for the second product encountered.

-- Comment: once again, this is one of Lean's technical challenges;
-- you need to get past it without getting discouraged.


theorem example2a (u v w : ℝ) :
    (u + 1) * v + (u + 1) * w = (u + 1) * v + w * (u + 1) := by
  rw [mul_comm _ w]

theorem example2b (x y z : ℝ) :
    x * y + x * (z + 1) = x * y + (z + 1) * x := by
  nth_rw 2 [mul_comm]


-- EXERCISE 2
-- 2.a Use 'rw' with 'mul_add' and the wildcard

theorem exercise2a (a b c d : ℝ) :
    a * (b + c) + b * (c + d) =
    a * (b + c) + (b * c + b * d) := by
  sorry


-- 2.b Use 'nth_rw' with 'pow_two'.

theorem exercise2b (x y : ℝ) :
    x * x + y * y = x * x + y ^ 2 := by
  sorry


-- LESSON
-- So far, we have worked on the goal:
-- for example, using hypotheses to rewrite the goal with rw [h]:
-- we rewrite the goal using h.
-- Another approach is to start from a hypothesis
-- and transform it until it matches the goal.
-- rw [h2] at h1: rewrites the hypothesis h1 using h2; this changes only h1, leaving the goal unchanged.
-- If one of our hypotheses h matches the goal exactly, write 'exact h' to finish.

-- We can also apply tactics to a hypothesis,
-- for example, 'ring_nf at h1' normalises the algebraic expression in h1.


theorem example3 (x y z : ℝ) (h1 : x + y ^ 2 = z ^ 3) (h2 : y = z ^ 2) :
    x + z ^ 4 = z ^ 3 := by
  rw [h2] at h1
  ring_nf at h1
  exact h1


-- EXERCISE 3
-- We are given two functions f and g with:
--   f(u) = v
--   g(v) = 1
-- setting w = g(f(u)), show that w = 1
-- (So we need to show that g(f(u)) = 1.)

theorem exercise3 (f g : ℝ → ℝ) (u v w : ℝ)
    (h1 : f u = v)
    (h2 : g v = 1)
    (h3 : w = g (f u)) :
    w = 1 := by
  sorry


-- LESSON
-- How do we find a proof?
-- There is no secret:
-- Lean is there to check a proof that you give it.
-- But you have to provide the proof yourself.
-- So there is no magic method.

-- Here are some tips for finding a proof:
--   1. Use pencil and paper.
--   2. Are you sure you have understood the mathematics?
--   3. Split the problem into subproblems to tackle one at a time.

-- More concretely, always keep these questions in mind:
--   a. What is the goal?
--      You can modify the goal.
--   b. What are my hypotheses?
--      You can modify the hypotheses.
--   c. Which intermediate results do I need?
--      You can use existing theorems,
--      or establish intermediate results (with have h : ...)

-- Motto:
-- "Each transformation should bring the goal closer to the hypotheses, or the hypotheses closer to the goal."

-- For more complicated proofs,
-- you can start by proving intermediate theorems.

-- Finally, it is worth spending time overcoming the technical hurdles
-- involved in learning Lean:
--   * learn to use the editor
--   * learn to read InfoView (goal, hypotheses, error messages)
--   * master Lean's syntax
--   * learn to handle rewrites ((a+b)+c = a + (b+c), ...)


-- EXERCISE 4
-- Work on the hypotheses *and* the goal to prove the following theorem:

theorem exercise4 (a b c d : ℝ) (h1 : a + b = c * d)
    (h2 : a + d * b = d) (h3 : d = -1) :
    b ^ 2 - a ^ 2 = -c := by
  sorry


-- LESSON
-- Elementary lemmas: quick reference
-- You do not need to memorise this list, just know that it exists
-- Try to understand the logic behind the names
-- (example: 'zero_mul' vs 'mul_zero')

-- Commutativity and associativity:
--   add_comm       : a + b = b + a
--   add_assoc      : (a + b) + c = a + (b + c)
--   add_left_comm  : a + (b + c) = b + (a + c)
--   mul_comm       : a * b = b * a
--   mul_assoc      : (a * b) * c = a * (b * c)
--   mul_left_comm  : a * (b * c) = b * (a * c)
--
-- Distributivity (use ← to factorise):
--   mul_add        : a * (b + c) = a * b + a * c
--   add_mul        : (a + b) * c = a * c + b * c
--
-- Identity elements and multiplication by zero:
--   add_zero       : a + 0 = a
--   zero_add       : 0 + a = a
--   mul_one        : a * 1 = a
--   one_mul        : 1 * a = a
--   mul_zero       : a * 0 = 0
--   zero_mul       : 0 * a = 0
--
-- Powers (n and m are natural numbers):
--   pow_zero       : a ^ 0 = 1
--   pow_one        : a ^ 1 = a
--   pow_two        : a ^ 2 = a * a
--   pow_succ       : a ^ (n + 1) = a ^ n * a
--   pow_succ'      : a ^ (n + 1) = a * a ^ n
--   pow_add        : a ^ (n + m) = a ^ n * a ^ m
--   pow_mul        : a ^ (n * m) = (a ^ n) ^ m
--   mul_pow        : (a * b) ^ n = a ^ n * b ^ n
