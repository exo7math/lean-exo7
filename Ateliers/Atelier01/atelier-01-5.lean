import Mathlib

/-!
# Atelier 01 — Calculs et identités
## Partie 5 : Égalités (fin)

[Vidéo du cours](https://youtu.be/6g1Z3DN0aBE)

Utilisation de résultats précédents avec 'rw'.

Durée : 15 à 20 minutes
-/

-- COURS
-- Pour démontrer un nouveau résultat on utilise souvent des résultats connus.
-- 'rw [montheoreme]' permet d'utiliser une égalité prouvée dans 'montheoreme'.

theorem exemple1 (x y : ℝ) :
    x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by
  ring

theorem exemple2 (a b : ℝ) (h : a - b = 1) :
    a ^ 3 - b ^ 3 = a ^ 2 + a * b + b ^ 2 := by
  -- On factorise la différence des cubes pour faire apparaître a - b.
  rw [exemple1 a b]
  -- On remplace a - b par 1.
  rw [h]
  ring


-- COURS
-- Il existe des centaines de théorèmes déjà prouvés.
-- On va utiliser certaines égalités trigonométriques connues
-- afin d'en démontrer de nouvelles.

-- Les fonctions trigonométriques s'écrivent 'Real.sin', 'Real.cos' et 'Real.tan'.

-- Trois théorèmes de Mathlib :
-- cos(x)^2 + sin(x)^2 = 1 : Real.cos_sq_add_sin_sq x
-- cos(x+y) = cos(x) * cos(y) − sin(x) * sin(y) : Real.cos_add x y
-- sin(x+y) = sin(x) * cos(y) + cos(x) * sin(y) : Real.sin_add x y

-- On peut écrire 'rw [Real.sin_add x y]' en précisant les arguments,
-- ou simplement 'rw [Real.sin_add]' lorsque Lean peut les déterminer.
-- La flèche '←' permet d'utiliser l'égalité dans l'autre sens.


-- EXERCICE 1
-- En utilisant les théorèmes précédents,
-- obtenir les identités trigonométriques suivantes :
--   sin(2x) = 2 * sin(x) * cos(x)
--   cos(2x) = cos(x)^2 - sin(x)^2 = 1 - 2 sin(x)^2 = 2 cos(x)^2 - 1

-- Indication : introduire une sous-preuve h de 2 * x = x + x.

theorem doublesin (x : ℝ) :
    Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := by
  sorry

theorem doublecos1 (x : ℝ) :
    Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 := by
  sorry

theorem doublecos2 (x : ℝ) :
    Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  sorry

theorem doublecos3 (x : ℝ) :
    Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  sorry


-- COURS
-- En Lean, π s'écrit 'Real.pi'.
-- Lean/Mathlib connaît les valeurs de sinus et cosinus aux angles classiques :
--   cos(0) = 1 : Real.cos_zero
--   cos(π/6) = sqrt(3)/2 : Real.cos_pi_div_six
--   cos(π/4) = sqrt(2)/2 : Real.cos_pi_div_four
--   cos(π/3) = 1/2 : Real.cos_pi_div_three
--   cos(π/2) = 0 : Real.cos_pi_div_two
--   cos(π) = −1 : Real.cos_pi
--   cos(2π) = 1 : Real.cos_two_pi
-- Idem pour sinus.

-- On utilise ces théorèmes pour faire des calculs explicites.

theorem exemple3 (α : ℝ) (h : α = Real.pi / 4) :
    Real.cos α + Real.sin α = Real.sqrt 2 := by
  rw [h]
  rw [Real.cos_pi_div_four]
  rw [Real.sin_pi_div_four]
  norm_num


-- EXERCICE 2
-- Démontrer les identités suivantes
-- (en n'utilisant que les théorèmes précédents) :
--   cos(x + 2π) = cos(x)
--   sin(x + 2π) = sin(x) [optionnel]
--   cos(-x) = cos(x) [Indication : -x = 0 + (-x) !]
--   sin(-x) = - sin(x)
--   cos(π/2 - x) = sin(x)
--   sin(π/2 - x) = cos(x) [optionnel]

theorem cos_add_two_pi (x : ℝ) :
    Real.cos (x + 2 * Real.pi) = Real.cos x := by
  sorry

theorem cos_minus (x : ℝ) :
    Real.cos (-x) = Real.cos x := by
  sorry

theorem sin_minus (x : ℝ) :
    Real.sin (-x) = - Real.sin x := by
  sorry

theorem cos_pi_div_two_sub (x : ℝ) :
    Real.cos (Real.pi / 2 - x) = Real.sin x := by
  sorry
