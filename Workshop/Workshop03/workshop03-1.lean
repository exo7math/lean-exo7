import Mathlib

/-!
# Workshop 03 — Logic I
## Part 1 : Using an Implication

[Lecture video (in French)](https://youtu.be/dHg_5DO4jvQ)

We build proofs using implications

Estimated time: 20 to 25 minutes
-/

-- LESSON
-- In logic, we consider just two truth values: True or False.

-- A "proposition" is a mathematical statement whose value is either True
-- or False.
-- Examples:
--   "2 + 2 = 4" (True),
--   "2 * 3 = 7" (False),
--   "n > 5", for a given n, which may be True or False depending on n.

-- The Lean type of a proposition is 'Prop'
-- (short for 'Proposition').

-- Given two propositions P and Q, we define a new proposition:
-- The implication "P → Q".
-- Read as "P implies Q" or "if P, then Q".

-- A basic rule of proof
-- is the use of implications,
-- a rule called "modus ponens"
-- Modus ponens: "If P is True and P → Q, then Q is True."

-- Note that the implication alone is not enough to prove Q.


-- We will first use implications that are already known.
-- We will learn how to prove them later.

-- Let us see how to do this in Lean.


theorem example1 (x : ℝ) (f : ℝ → ℝ) (hx : x > 0) (h : x > 0 → f (x) > 0) :
    f (x) > 0 := by
  -- For now, the goal is f (x) > 0.
  -- But we have h : x > 0 → f (x) > 0,
  -- so it would be enough to prove x > 0
  apply h
  -- The goal is now x > 0.
  -- This is exactly our hypothesis hx:
  exact hx

-- LESSON
-- Type '\imp' (for implication) to obtain the arrow →,
-- or '\r' (for 'right') or '\to'

-- Remark: the arrow in ℝ → ℝ describes a function,
-- whereas the arrow in P → Q expresses an implication here.


-- LESSON

-- A theorem statement can provide an implication.
-- We can use the theorem to apply this implication.

theorem my_implication (t : ℝ) :
    t > 4 → Real.sqrt t > 2 := by
  sorry  -- we admit this proof

theorem example2 (x : ℝ) (hx : x > 4) :
    x + (Real.sqrt x) + 1 > 7 := by
  -- We look for an inequality involving the square root
  -- Using the implication from the previous theorem
  have h : Real.sqrt x > 2 := by
    apply my_implication x
    exact hx
  -- We finish with an easy calculation
  -- on inequalities (see the next worksheet)
  linarith


-- EXERCISE 1
-- Let n and m be natural numbers. We know:
--   n < m → n+1 < m+1 : Nat.succ_lt_succ
-- 1.a Assuming n < m, prove n+1 < m+1
-- 1.b Then prove n+2 < m+2


theorem exercise1a (n m : ℕ) (h : n < m) :
    n + 1 < m + 1 := by
  sorry

theorem exercise1b (n m : ℕ) (h : n < m) :
    n + 2 < m + 2 := by
  sorry

-- EXERCISE 2
-- We assume that the exponential function
-- is strictly increasing:

theorem exp_increasing (x y : ℝ) :
    (x < y) → (Real.exp x < Real.exp y) := by
  sorry  -- do not try to prove this

-- What does the statement of exercise 2 mean?
-- Complete the proof.
-- Recall:
--   exp(0) = 1 : Real.exp_zero


theorem exercise2 (x : ℝ) (hx : 0 < x) :
    1 < Real.exp x := by
  sorry


-- LESSON

-- P : Prop denotes a proposition,
-- whereas hP : P denotes a proof of this proposition,
-- in other words, P is True.
-- Declaring a proposition does not give us a proof of it

-- Here is a more abstract example, which simply
-- restates 'modus ponens' in Lean
-- we have P True and P → Q, so Q is True.

theorem example3 (P Q : Prop) (hP : P) (hPQ : P → Q) :
    Q := by
  apply hPQ
  exact hP


-- EXERCISE 3
-- A little abstract, but three lines are enough!
theorem exercise3 (P Q R : Prop) (hP : P) (hPQ : P → Q) (hQR : Q → R) :
    R := by
  sorry

-- LESSON
-- The equivalence "P ↔ Q" means "P → Q" and "Q → P".
-- We also say "P if and only if Q" (abbreviated "iff")

-- In Lean, type '\iff' to obtain '↔'.
-- Extract the forward implication with .mp (for modus ponens)
-- and the backward implication with .mpr (for modus ponens reverse)


theorem example4a (P Q : Prop) (h : P ↔ Q) :
    P → Q := by
  exact h.mp

theorem example4b (P Q : Prop) (h : P ↔ Q) :
    Q → P := by
  exact h.mpr


-- LESSON
-- When we have an equivalence,
-- how do we choose the right direction?
-- To choose .mp or .mpr, look at what we have
-- and what we want to obtain.

-- We have 'h : P ↔ Q'.
-- If the goal is Q, we want to use the arrow '→ Q',
-- so we write 'apply h.mp' to use the forward direction.
-- The goal in Lean is now to prove P
-- (indeed, proving P will prove Q, since P → Q).

-- If the goal is P, we use the arrow 'P ←'
-- in the backward direction (mpr).
-- After 'apply h.mpr', the goal will be to prove Q.

-- To recap: look at the goal,
-- and use the arrow that points towards it.


-- EXERCISE 4

-- Here are two equivalences
--   0 ≤ b - a ↔ a ≤ b : sub_nonneg
--   Real.exp a ≤ Real.exp b ↔ a ≤ b : Real.exp_le_exp


-- Prove the following result
-- using the appropriate implication from
-- each equivalence

theorem exercise4 (x y : ℝ) (h : 0 ≤ y - x) :
    Real.exp x ≤ Real.exp y := by
  sorry


-- EXERCISE 5
-- Here is a simple equivalence
--   x^2 = 0 ↔ x = 0 : sq_eq_zero_iff
-- Use it to prove the following theorem

theorem exercise5 (P Q : Prop) (a b : ℝ)
    (h1 : P ↔ Q) (h2 : Q) (h3 : P → (a + b) ^ 2 = 0) :
    a + b = 0 := by
  sorry
