import Mathlib

/-!
# Solutions 03 — Logic I
## Challenge

Solutions to `workshop03-challenge.lean`.
-/


-- EXERCISE 1
-- 1.a
-- Among the following hypotheses,
-- only one is useful for proving that x ^ 2 ≤ 4.
-- Which one?
-- h1 : (x ≥ 0) ∨ (x ≤ 2)
-- h2 : (x > 0) ∧ (x ≤ 1)
-- h3 : (x = 2) → (x ^ 2 = 4)
-- h4 : (x ^ 2 = 0) ↔ (x = 0)
-- Write the statement with the right hypothesis and give the proof.
-- The proof can be completed with 'nlinarith'.

-- SOLUTION

-- Choose h2.

theorem exercise1a (x : ℝ) (h2 : (x > 0) ∧ (x ≤ 1)) :
    x ^ 2 ≤ 4 := by
  nlinarith


-- 1.b
-- Among the following hypotheses, only one is unnecessary.
-- Which one?
-- Then give the proof.

-- SOLUTION

-- The hypothesis h3 : Q → P is unnecessary.

theorem exercise1b (P Q R : Prop)
    (h1 : P)
    (h2 : R ↔ Q)
    (h4 : P → Q) :
    R := by
  apply h2.mpr
  apply h4
  exact h1


-- 1.c
-- Among the following hypotheses,
-- keep only those that are useful.
-- And complete the proof.

-- SOLUTION

-- The hypotheses h3 and h4 suffice.

theorem exercise1c (P Q R : Prop)
    (h3 : Q ∧ R)
    (h4 : R ↔ P) :
    P := by
  apply h4.mp
  exact h3.2


-- EXERCISE 2
-- Let f : ℝ → ℝ and let x be real.
-- If f(-x) = f(x) and f(-x) = -f(x), prove that f(x) = 0.
-- In other words, a function that is both even and odd is the zero function.

-- SOLUTION

theorem exercise2 (f : ℝ → ℝ) (x : ℝ) :
    ((f (-x) = f x) ∧ (f (-x) = -f x)) → (f x = 0) := by
  intro h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  linarith


-- EXERCISE 3
-- We will prove that if the distance between x and l is at most r,
-- then x belongs to the interval [l - r, l + r].

-- Hint:
--   |x| ≤ a ↔ -a ≤ x ∧ x ≤ a : abs_le

-- SOLUTION

theorem exercise3 (x l r : ℝ) :
    (|x - l| ≤ r) → ((x ≥ l - r) ∧ (x ≤ l + r)) := by
  intro h
  have hh := abs_le.mp h
  obtain ⟨h1, h2⟩ := hh
  constructor
  · linarith
  · linarith


-- EXERCISE 4

def f (x : ℝ) : ℝ := x ^ 2

-- 4.a Prove that f is nondecreasing on [0, +∞).

-- SOLUTION

theorem exercise4a (x y : ℝ) :
    ((x ≥ 0) ∧ (x ≤ y)) → f x ≤ f y := by
  intro h
  unfold f
  nlinarith


def u (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => f (u a n)

-- 4.b
-- If a = 0 or a = 1, prove by induction that the sequence (u_n) is constant.

-- SOLUTION

theorem exercise4b (a : ℝ) (n : ℕ) :
    ((a = 0) ∨ (a = 1)) → (u a n = u a (n + 1)) := by
  intro h
  rcases h with h0 | h1
  -- Case a = 0
  · induction n with
    | zero =>
      unfold u
      unfold u
      unfold f
      rw [h0]
      norm_num
    | succ n ih =>
      unfold u
      rw [ih]
  -- Case a = 1 (the proof is the same)
  · induction n with
    | zero =>
      unfold u
      unfold u
      unfold f
      rw [h1]
      norm_num
    | succ n ih =>
      unfold u
      rw [ih]


-- 4.c
-- Prove that if 0 < a < 1, then the sequence is nonincreasing.
-- Give a statement and its proof by induction.
-- You may use question 4.a.

-- SOLUTION

theorem exercise4c (a : ℝ) (n : ℕ) :
    ((0 < a) ∧ (a < 1)) → (u a (n + 1) ≤ u a n) := by
  intro ha
  obtain ⟨ha0, ha1⟩ := ha
  induction n with
  | zero =>
    unfold u
    unfold u
    unfold f
    nlinarith
  | succ n ih =>
    -- Expand the terms using the definition of u.
    unfold u
    apply exercise4a
    constructor
    · unfold u
      unfold f
      nlinarith
    · exact ih


-- For information: if a > 1, then the sequence (u_n) is nondecreasing.
