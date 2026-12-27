import Mathlib

/-!
# Solutions 04 — Arithmetic I
## Challenge

Solutions to `workshop04-challenge.lean`.
-/

-- EXERCISE 1
-- Theorem: if the integer n is the sum of two squares,
-- then so is 2*n.
-- Hint: if n = a^2 + b^2,
-- calculate (a+b)^2 + (a-b)^2.

-- SOLUTION

theorem exerice1 (n : ℤ)
    (h : ∃ a b : ℤ, n = a ^ 2 + b ^ 2) :
    ∃ c d : ℤ, 2 * n = c ^ 2 + d ^ 2 := by
  -- Obtain the witnesses from the hypothesis:
  obtain ⟨a, b, hab⟩ := h
  -- Provide the witnesses for the conclusion:
  use a + b, a - b
  rw [hab]
  ring


-- EXERCISE 2
-- We want to show that 3^2027 + 1 is even.
-- To do so, state and prove the following results.

-- 2.a The product of two odd integers is odd.
-- Name the theorem 'impair_mul'.

-- SOLUTION

theorem impair_mul (a b : ℤ) (ha : Odd a) (hb : Odd b) :
    Odd (a * b) := by
  -- Obtain a = 2*k+1 and b = 2*l+1.
  rw [Odd] at ha
  obtain ⟨k, hk⟩ := ha
  rw [Odd] at hb
  obtain ⟨l, hl⟩ := hb
  -- Prove the goal.
  rw [Odd]
  use 2 * k * l + k + l
  rw [hk, hl]
  ring


-- 2.b Every natural-number power of an odd integer is odd.
-- Name the theorem 'impair_pow' and use question 2.a.

-- SOLUTION

theorem impair_pow (a : ℤ) (n : ℕ) (ha : Odd a) :
    Odd (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    norm_num
  | succ n hn =>
    rw [pow_succ]
    exact impair_mul (a ^ n) a hn ha


-- 2.c An integer is odd if and only if its successor is even.
-- Name the theorem 'impair_pair'.

-- SOLUTION

theorem impair_pair (a : ℤ) :
    Odd a ↔ Even (a + 1) := by
  constructor
  · -- Proof of the forward direction
    -- Work on the hypothesis:
    intro h
    rw [Odd] at h
    obtain ⟨k, hk⟩ := h
    -- Work on the conclusion:
    rw [Even]
    use k + 1
    rw [hk]
    ring
  · -- Proof of the reverse direction
    -- Work on the hypothesis:
    intro h
    rw [Even] at h
    obtain ⟨k, hk⟩ := h
    -- Work on the conclusion:
    rw [Odd]
    have hh : a = 2 * (k - 1) + 1 := by linarith
    use k - 1


-- 2.d Deduce that 3^n + 1 is even for n = 2027.
-- Give the statement and proof of the theorem 'but'.

def n := 2027

-- SOLUTION

theorem but :
    Even ((3 : ℤ) ^ n + 1) := by
  rw [← impair_pair (3 ^ n)]
  have h3 : Odd (3 : ℤ) := by norm_num
  exact impair_pow 3 n h3


-- EXERCISE 3
-- ℝ is Archimedean.

theorem archimedien :
    ∀ x : ℝ, ∃ n : ℕ, n > x := by
  intro x
  exact exists_nat_gt x

-- 3.a State this theorem in a sentence in English.

-- SOLUTION

-- For every real x, there exists a natural number n strictly greater than x.


-- 3.b Deduce that for every ε > 0, there exists a natural number n
-- such that 0 < 1/n < ε. Give the statement and proof.

-- Remark: this is a very simplified case of the density of ℚ in ℝ
-- (here just around 0).

-- Help: to simplify your work, you may prove
-- only the "1/n < ε" part (but do not take n = 0).

-- Useful theorems are listed in the worksheet.

-- SOLUTION

-- Simplified version: just "1/n < ε", without choosing n = 0.
theorem exercice3 (ε : ℝ) (he : ε > 0) :
    ∃ n : ℕ, 1 / (n : ℝ) < ε := by
  have harchi := archimedien (1 / ε)
  obtain ⟨n, hn⟩ := harchi
  use n
  have h1 : 0 < 1 / ε := by positivity
  -- Since n > 1 / ε, the chosen n is strictly positive.
  have h2 := one_div_lt_one_div_of_lt h1 hn
  rw [one_div_one_div] at h2
  exact h2

-- Full version: 0 < 1/n < ε.
theorem exercice3full (ε : ℝ) (he : ε > 0) :
    ∃ n : ℕ, (0 < 1 / (n : ℝ) ∧ (1 / n < ε)) := by
  have harchi := archimedien (1 / ε)
  obtain ⟨n, hn⟩ := harchi
  use n
  constructor
  · -- 0 < 1 / n
    have h1 : 0 < 1 / ε := by positivity
    have h2 : (n : ℝ) > 0 := by linarith
    have h3 : (1 / (n : ℝ) > 0) := by positivity
    exact h3
  · -- 1 / n < ε
    have h1 : 0 < 1 / ε := by positivity
    have h2 := one_div_lt_one_div_of_lt h1 hn
    rw [one_div_one_div] at h2
    exact h2
