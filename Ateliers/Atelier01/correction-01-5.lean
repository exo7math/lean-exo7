import Mathlib

/-!
# Correction 01 — Calculs et identités
## Partie 5 : Égalités (fin)

[Vidéo de correction](https://youtu.be/160INqnRiTU)

Correction de `atelier-01-5.lean`.
-/

-- EXERCICE 1
-- En utilisant les théorèmes précédents,
-- obtenir les identités trigonométriques suivantes :
--   sin(2x) = 2 * sin(x) * cos(x)
--   cos(2x) = cos(x)^2 - sin(x)^2 = 1 - 2 sin(x)^2 = 2 cos(x)^2 - 1

-- Indication : introduire une sous-preuve h de 2 * x = x + x.

-- CORRECTION

theorem doublesin (x : ℝ) :
    Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := by
  have h : 2 * x = x + x := by ring
  rw [h]
  rw [Real.sin_add]
  ring

theorem doublecos1 (x : ℝ) :
    Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 := by
  have h : 2 * x = x + x := by ring
  rw [h]
  rw [Real.cos_add x x]
  ring

theorem doublecos2 (x : ℝ) :
    Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  rw [doublecos1]
  rw [← Real.cos_sq_add_sin_sq x]
  ring

theorem doublecos3 (x : ℝ) :
    Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  rw [doublecos1]
  rw [← Real.cos_sq_add_sin_sq x]
  ring


-- EXERCICE 2
-- Démontrer les identités suivantes
-- (en n'utilisant que les théorèmes précédents) :
--   cos(x + 2π) = cos(x)
--   sin(x + 2π) = sin(x) [optionnel]
--   cos(-x) = cos(x) [Indication : -x = 0 + (-x) !]
--   sin(-x) = - sin(x)
--   cos(π/2 - x) = sin(x)
--   sin(π/2 - x) = cos(x) [optionnel]

-- CORRECTION

theorem cos_add_two_pi (x : ℝ) :
    Real.cos (x + 2 * Real.pi) = Real.cos x := by
  rw [Real.cos_add]
  rw [Real.cos_two_pi, Real.sin_two_pi]
  norm_num

theorem cos_minus (x : ℝ) :
    Real.cos (-x) = Real.cos x := by
  have h : -x = 0 + (-x) := by ring
  rw [h]
  rw [Real.cos_add]
  rw [Real.cos_zero, Real.sin_zero]
  norm_num

theorem sin_minus (x : ℝ) :
    Real.sin (-x) = - Real.sin x := by
  have h : -x = 0 + (-x) := by ring
  rw [h]
  rw [Real.sin_add]
  rw [Real.cos_zero, Real.sin_zero]
  norm_num

theorem cos_pi_div_two_sub (x : ℝ) :
    Real.cos (Real.pi / 2 - x) = Real.sin x := by
  have h : Real.pi / 2 - x = Real.pi / 2 + (-x) := by ring
  rw [h]
  rw [Real.cos_add]
  rw [cos_minus, sin_minus]
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

-- Identités optionnelles

theorem sin_add_two_pi (x : ℝ) :
    Real.sin (x + 2 * Real.pi) = Real.sin x := by
  rw [Real.sin_add]
  rw [Real.cos_two_pi, Real.sin_two_pi]
  norm_num

theorem sin_pi_div_two_sub (x : ℝ) :
    Real.sin (Real.pi / 2 - x) = Real.cos x := by
  have h : Real.pi / 2 - x = Real.pi / 2 + (-x) := by ring
  rw [h]
  rw [Real.sin_add]
  rw [cos_minus, sin_minus]
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num
