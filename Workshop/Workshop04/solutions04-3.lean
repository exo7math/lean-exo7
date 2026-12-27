import Mathlib

/-!
# Solutions 04 — Arithmetic I
## Part 3: Euclidean Division

[Lecture video (in French)](https://youtu.be/FZ6nN5j1u-I)

Solutions to `workshop04-3.lean`.
-/

-- EXERCISE 1
-- Show that if a1 % b = a2 % b, then b divides a1 - a2.

-- Hint: write the two equalities given by Euclidean division
-- and subtract them.

-- Useful theorems:
--   (k + n) - (k + m) = n - m : Nat.add_sub_add_left
--   k * (n - m) = k * n - k * m : Nat.mul_sub_left_distrib

-- SOLUTION
theorem exercice1 (a1 a2 b : ℕ) (h : a1 % b = a2 % b) :
    b ∣ (a1 - a2) := by
  have h1 := Nat.mod_add_div a1 b
  have h2 := Nat.mod_add_div a2 b
  have h3 : (a1 % b + b * (a1 / b)) - (a2 % b + b * (a2 / b)) = a1 - a2 := by
    rw [h1, h2]
  have h4 : b * (a1 / b - a2 / b) = a1 - a2 := by
    rw [h] at h3
    rw [Nat.add_sub_add_left] at h3
    rw [← Nat.mul_sub_left_distrib] at h3
    exact h3
  rw [dvd_def]
  use (a1 / b - a2 / b)
  exact h4.symm


-- EXERCISE 2
-- We study uniqueness of the quotient in the case of divisibility:
-- if a = b * q1 and a = b * q2, then q1 = q2.
-- Be careful: b must also be nonzero.

-- In the Lean statement below, we work in ℤ
-- and the divisor is called a, so a must be nonzero.

-- Hint: here is how to cancel a, if a is nonzero.
--   x * a = y * a → x = y, if a ≠ 0 : mul_right_cancel₀

-- SOLUTION
theorem exercice2 (a b q1 q2 : ℤ)
    (h0 : a ≠ 0)
    (h1 : b = q1 * a)
    (h2 : b = q2 * a) :
    q1 = q2 := by
  have h3 : q1 * a = q2 * a := by
    rw [← h1, ← h2]
  have h4 : q1 = q2 := by
    exact mul_right_cancel₀ h0 h3
  exact h4


-- EXERCISE 3
-- State and prove the converse of example 1.c.
-- Hints:
--   Under the hypothesis b ∣ a, find q and r such that a = b * q + r and r < b.
--   Use uniqueness.
--   Assume b > 0 to make things easier.

-- SOLUTION
theorem exercice3 (a b : ℕ) (hb : b > 0) :
    (b ∣ a) → (a % b = 0) := by
  intro h
  rw [dvd_def] at h
  obtain ⟨q, hq⟩ := h
  let r := 0
  have heuclid : (a / b = q ∧ a % b = r) := by
    apply (Nat.div_mod_unique hb).mpr
    constructor
    · unfold r
      rw [hq]
      linarith
    · unfold r
      linarith
  have hmod := heuclid.2
  unfold r at hmod
  exact hmod
