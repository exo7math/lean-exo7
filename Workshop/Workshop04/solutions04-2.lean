import Mathlib

/-!
# Solutions 04 — Arithmetic I
## Part 2: For All

[Lecture video (in French)](https://youtu.be/KqmeagFT2Lk)

Solutions to `workshop04-2.lean`.
-/

-- EXERCISE 1

-- 1.a Show that for every real number x, exp(2 * x) = exp(x)^2.
-- Hint: use 'Real.exp_add'.

-- SOLUTION
theorem exercice1a :
    ∀ x : ℝ, Real.exp (2 * x) = (Real.exp x) ^ 2 := by
  intro x
  rw [two_mul]  -- 2 * x = x + x
  rw [Real.exp_add]  -- exp(x + x) = exp(x) * exp(x)
  rw [pow_two]  -- u * u = u ^ 2

-- 1.b Show that, for any real numbers a and b,
-- we have a ^ 2 + 2 * b ^ 2 + 2 * a * b ≥ 0.
-- Tip: recognize (a + b)^2 in the left-hand side.

-- Note: use whichever form you prefer:
-- '∀ a : ℝ, ∀ b : ℝ' is like '∀ a b : ℝ'.

-- SOLUTION
theorem exercice1b :
    ∀ a : ℝ, ∀ b : ℝ, a ^ 2 + 2 * b ^ 2 + 2 * a * b ≥ 0 := by
  intro a
  intro b
  have h1 : a ^ 2 + 2 * b ^ 2 + 2 * a * b = (a + b) ^ 2 + b ^ 2 := by ring
  nlinarith

-- 1.c Show that for every integer n, if n is odd, then n^2 is odd.

-- SOLUTION
theorem exercice1c :
    ∀ n : ℤ, Odd n → Odd (n ^ 2) := by
  -- Introduce the variable n:
  intro n
  -- Now introduce the hypothesis "n is odd":
  intro hn
  -- Make this hypothesis explicit: n = 2 * k + 1.
  rw [Odd] at hn
  obtain ⟨k, hk⟩ := hn
  -- We must show that "n^2 is odd".
  have h1 : n ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by
    rw [hk]
    ring
  rw [Odd]
  use 2 * k ^ 2 + 2 * k


-- EXERCISE 2

-- 2.a
-- SOLUTION
theorem exercice2a (f g : ℤ → ℤ)
    (h : ∀ x : ℤ, f (x ^ 3) ≥ (g (x)) ^ 2) :
    f (8) ≥ 0 := by
  have hh := h 2
  norm_num at hh
  -- 'nlinarith' could also finish the proof.
  have hhh : (g (2)) ^ 2 ≥ 0 := by exact sq_nonneg (g (2))
  linarith

-- 2.b
-- SOLUTION
theorem execice2b (f : ℤ → ℤ)
    (h : ∀ x y : ℤ, f (x + y) = f (x) + f (y)) :
    f (0) = 0 := by
  have hh := h 0 0
  norm_num at hh
  exact hh


-- EXERCISE 3
-- If a divides every product of two consecutive integers,
-- then a divides every integer of the form 2 * m.

-- Here, think on paper about what a can be,
-- by taking very simple values of n...

-- SOLUTION
theorem exercice3 (a : ℤ)
    (h : ∀ n : ℤ, a ∣ n * (n + 1)) :
    ∀ m : ℤ, a ∣ 2 * m := by
  intro m
  have hh := h 1
  norm_num at hh
  obtain ⟨k, hk⟩ := hh
  -- hk : 2 = a * k
  rw [dvd_def]
  use k * m
  rw [hk]
  ring

-- Optional: under the same hypothesis, give a much more convincing
-- mathematical statement.

-- SOLUTION
-- If for every integer n, a divides n * (n + 1),
-- then a must be among -2, -1, 0, 1, 2.
-- Indeed, for n = 1, a divides 1 * (1 + 1) = 2.
-- In fact, 0 does not work, because 0 does not divide 2.

theorem exercice3option (a : ℤ)
    (h : ∀ n : ℤ, a ∣ n * (n + 1)) :
    a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by
  have ha : a ∣ (2 : ℤ) := by
    have hh := h 1
    norm_num at hh
    exact hh
  -- Every divisor of 2 lies between -2 and 2.
  have hneg : -a ∣ (2 : ℤ) := (Int.neg_dvd).2 ha
  have h1 : a ≤ 2 := Int.le_of_dvd (by norm_num) ha
  have h2 : -a ≤ 2 := Int.le_of_dvd (by norm_num) hneg
  omega


-- EXERCISE 4
-- When there are two quantifiers, pay close attention to their order.
-- You can swap the order of two quantifiers, except in one particular case.

-- 4.a Find this case!
-- 4.b (Optional.) For the other cases, prove that swapping them is valid
-- (more difficult).

-- SOLUTION
-- The case that does not work is "for all/there exists": exercise 4.c.

-- Swapping two "for all" quantifiers
theorem exercice4a (P : ℝ → ℝ → Prop)
    (h : ∀ x : ℝ, ∀ y : ℝ, P x y) :
    ∀ y : ℝ, ∀ x : ℝ, P x y := by
  intro y x
  exact h x y

-- Swapping two "there exists" quantifiers
theorem exercice4b (P : ℝ → ℝ → Prop)
    (h : ∃ x : ℝ, ∃ y : ℝ, P x y) :
    ∃ y : ℝ, ∃ x : ℝ, P x y := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hxy⟩ := hx
  -- obtain ⟨x, y, hxy⟩ := h  -- in one line
  use y
  use x

-- Swapping "for all/there exists"
-- The statement of exercise 4.c is false.
-- Counterexample P(x, y): "y > x + 1"
-- For every real x, there exists y > x + 1: just take y = x + 2.
-- But there is no y that works for every x.
-- To see this, just take x = y.

theorem contre_exemple4c :
    (∀ x : ℝ, ∃ y : ℝ, y > x + 1) ∧
      ¬ (∃ y : ℝ, ∀ x : ℝ, y > x + 1) := by
  constructor
  · intro x
    use x + 2
    linarith
  · intro h
    obtain ⟨y, hy⟩ := h
    have hh := hy y
    linarith

-- Swapping "there exists/for all"
theorem exercice4d (P : ℝ → ℝ → Prop)
    (h : ∃ x : ℝ, ∀ y : ℝ, P x y) :
    ∀ y : ℝ, ∃ x : ℝ, P x y := by
  obtain ⟨x, hx⟩ := h
  intro y
  use x
  exact hx y
