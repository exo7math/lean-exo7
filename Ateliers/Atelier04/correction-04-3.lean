import Mathlib

/-!
# Correction 04 — Arithmétique I
## Partie 3 : Division euclidienne

[Vidéo du cours](https://youtu.be/FZ6nN5j1u-I)

Correction de `atelier-04-3.lean`.
-/

-- EXERCICE 1
-- Montrer que si a1 % b = a2 % b, alors b divise a1 - a2.

-- Indication : écrire les deux égalités données par les divisions euclidiennes
-- et faire la différence.

-- Théorèmes utiles :
--   (k + n) - (k + m) = n - m : Nat.add_sub_add_left
--   k * (n - m) = k * n - k * m : Nat.mul_sub_left_distrib

-- CORRECTION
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


-- EXERCICE 2
-- On étudie l'unicité du quotient dans le cas de la divisibilité :
-- si a = b * q1 et a = b * q2, alors q1 = q2.
-- Attention, il faut en plus que b soit non nul.

-- Dans l'énoncé Lean ci-dessous, on travaille dans ℤ
-- et le diviseur est noté a : c'est donc a qui doit être non nul.

-- Indication : voici comment simplifier par a, si a est non nul.
--   x * a = y * a → x = y, si a ≠ 0 : mul_right_cancel₀

-- CORRECTION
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


-- EXERCICE 3
-- Énoncez et démontrez la réciproque de l'exemple 1.c.
-- Indications :
--   Sous l'hypothèse b ∣ a, trouver q et r tels que a = b * q + r et r < b.
--   Utiliser l'unicité.
--   Supposer b > 0 pour vous simplifier la vie.

-- CORRECTION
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
