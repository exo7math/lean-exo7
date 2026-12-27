import Mathlib

/-!
# Solutions 04 — Arithmetic I
## Part 1: Divisibility & There Exists

[Lecture video (a) (in French)](https://youtu.be/q--b-OfoKH0)
[Lecture video (b) (in French)](https://youtu.be/Et27dAY1jcM)

Solutions to `workshop04-1.lean`.
-/

-- Example 1.c
theorem exemple1c (a b : ℝ) (h : a < b) :
    (∃ q : ℚ, (q > a) ∧ (q < b)) := by
  exact exists_rat_btwn h


-- EXERCISE 1

-- 1.a Show that x^2 - 4x + 3 vanishes on ℝ.
-- Give the statement and its proof.

-- SOLUTION
theorem exercice1a :
    ∃ x : ℝ, x ^ 2 - 4 * x + 3 = 0 := by
  use 1 -- or 'use 3'
  norm_num

-- 1.b For ε > 0, find an element strictly between 0 and ε.
-- The symbol 'ε' is entered with '\e' or '\epsilon'.

-- SOLUTION
theorem exercice1b (ε : ℝ) (h : ε > 0) :
    ∃ x : ℝ, (x > 0) ∧ (x < ε) := by
  -- Just take ε / 2.
  use ε / 2
  constructor
  · linarith
  · linarith

-- 1.c Prove this theorem, which introduces two "there exists" quantifiers.
-- Give the witnesses in their order of appearance (from left to right).

-- SOLUTION
theorem exercice1c :
    ∃ x : ℤ, ∃ y : ℤ, x ^ 2 - y ^ 2 = 16 := by
  use 5
  use 3
  norm_num

-- Note: '∃ x : ℤ, ∃ y : ℤ, ...' can also be written '∃ x y : ℤ, ...'.


-- Notes (prove them in Lean if you like):
--   1 and -1 divide any integer n.
--   0 is divisible by any integer n.

-- SOLUTION
example (n : ℤ) : (1 : ℤ) ∣ n := by
  rw [dvd_def]
  use n
  ring

example (n : ℤ) : (-1 : ℤ) ∣ n := by
  rw [dvd_def]
  use -n
  ring

example (n : ℤ) : n ∣ 0 := by
  rw [dvd_def]
  use 0
  ring


-- EXERCISE 2

-- 2.a Show that (a - b) divides a^3 - b^3.
-- Hint: a^3 - b^3 = (a - b)(...)

-- SOLUTION
theorem exercice2a (a b : ℤ) :
    (a - b) ∣ (a ^ 3 - b ^ 3) := by
  rw [dvd_def]
  have hh : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [hh]
  use a ^ 2 + a * b + b ^ 2

-- 2.b
-- State and prove the following "theorem":
-- there exists an integer n such that n^2 + 1 is divisible by 25.

-- Hint: use
--   simp only [dvd_def]
-- instead of 'rw [dvd_def]',
-- because 'rw' cannot always rewrite under a quantifier.

-- SOLUTION
theorem exercice2b :
    ∃ n : ℤ, (25 ∣ n ^ 2 + 1) := by
  simp only [dvd_def]
  use 7 -- take n = 7 because 7^2 + 1 = 50
  use 2 -- this is the factor 2 in 50 = 25 * 2
  norm_num


-- EXERCISE 3

-- 3.a
-- For real numbers a and b, if there exists x such that a = cos x and b = sin x,
-- then a^2 + b^2 = 1.
-- Hint: use one 'obtain' to retrieve x,
-- then a second 'obtain' to retrieve both sides of the "and".

-- SOLUTION
theorem exercice3a (a b : ℝ)
    (h : ∃ x : ℝ, (Real.cos x = a) ∧ (Real.sin x = b)) :
    a ^ 2 + b ^ 2 = 1 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨ha, hb⟩ := hx
  rw [← ha, ← hb]
  rw [Real.cos_sq_add_sin_sq]

-- 3.b
-- If a function f vanishes somewhere, then the function
-- obtained by multiplying f by g also vanishes.

-- SOLUTION
theorem exercice3b (f g : ℝ → ℝ)
    (h : ∃ x : ℝ, f x = 0) :
    ∃ x : ℝ, f x * g x = 0 := by
  -- Let a denote a real number where f vanishes.
  obtain ⟨a, ha⟩ := h
  -- We now have a new hypothesis f(a) = 0.
  use a
  rw [ha, zero_mul]

-- 3.c
-- If a divides b or a divides c, then a divides b * c.

-- SOLUTION
theorem exercice3c (a b c : ℤ) (h : (a ∣ b) ∨ (a ∣ c)) :
    a ∣ b * c := by
  rw [dvd_def]
  rcases h with hb | hc
  · -- 1st case: a ∣ b
    rw [dvd_def] at hb
    obtain ⟨k, hk⟩ := hb
    use k * c
    rw [hk, mul_assoc]
  · -- 2nd case: a ∣ c
    rw [dvd_def] at hc
    obtain ⟨k, hk⟩ := hc
    use k * b
    rw [hk, mul_comm, mul_assoc]


-- EXERCISE 4
-- State and prove that an integer is even if and only if it is divisible by 2.

-- SOLUTION
theorem exercice4 (n : ℤ) :
    (Even n) ↔ (2 ∣ n) := by
  constructor
  · -- Forward implication
    intro h
    rw [Even] at h
    obtain ⟨k, hk⟩ := h
    use k
    rw [hk]
    linarith
  · -- Reverse implication
    intro h
    rw [dvd_def] at h
    obtain ⟨k, hk⟩ := h
    rw [Even]
    use k
    rw [hk]
    linarith


-- EXERCISE 5
-- For any integer n, the product n * (n + 1) is even.
-- Here is the proof structure to complete.

-- SOLUTION
theorem exercice5 :
    ∀ n : ℤ, Even (n * (n + 1)) := by
  intro n
  rcases Int.even_or_odd n with hpair | himpair
  · -- Here hpair : Even n: n is even
    -- n = k + k :
    rw [Even] at hpair
    obtain ⟨k, hk⟩ := hpair
    -- Show that n * (n + 1) is even
    rw [hk]
    rw [add_mul]
    rw [Even]
    use k * (k + k + 1)
  · -- Here himpair : Odd n: n is odd
    -- n = 2 * k + 1 :
    rw [Odd] at himpair
    obtain ⟨k, hk⟩ := himpair
    -- Show that n * (n + 1) is even
    rw [hk]
    have hkk : 2 * k + 1 + 1 = (k + 1) + (k + 1) := by
      ring
    rw [hkk]
    rw [mul_add]
    rw [Even]
    use (2 * k + 1) * (k + 1)
