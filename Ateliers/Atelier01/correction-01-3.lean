import Mathlib

/-!
# Correction 01 — Calculs et identités
## Partie 3 : Égalités

[Vidéo de correction](https://youtu.be/sYM3ELEfPKs)

Correction de `atelier-01-3.lean`.
-/

-- EXERCICE 1

def f1 (x : ℝ) := x ^ 2 + 1

def f2 (x : ℝ) := 2 * x - 1

def f3 (t : ℝ) := t - 1

-- Compléter le membre de droite de chaque égalité ci-dessous
-- et justifier l'égalité par 'rfl'.

-- f1 (x + 1) = ...
-- f2 (x + 1) = ...
-- f3 (2 * t) = ... en fonction de f2

-- CORRECTION

theorem exercice1a (x : ℝ) :
    f1 (x + 1) = (x + 1) ^ 2 + 1 := by
  rfl

theorem exercice1b (x : ℝ) :
    f2 (x + 1) = 2 * (x + 1) - 1 := by
  rfl

theorem exercice1c (t : ℝ) :
    f3 (2 * t) = f2 t := by
  rfl


-- EXERCICE 2
-- Remplacer le 'sorry' par une preuve correcte.

-- CORRECTION

theorem exercice2a (x y : ℝ) (h : y = x ^ 2) :
    (y - 1) ^ 2 = x ^ 4 - 2 * x ^ 2 + 1 := by
  rw [h]
  ring

theorem exercice2b (x y z : ℝ) (h1 : y = x ^ 2) (h2 : z = y + 1) :
    z ^ 2 - y ^ 2 - 1 = 2 * x ^ 2 := by
  rw [h2]
  rw [h1]
  ring

theorem exercice2c (u v : ℝ) (n : ℕ) (h1 : v = u ^ 2 + 2) (h2 : u = Real.sqrt 3) :
    v ^ n = 5 ^ n := by
  -- Faire d'abord disparaître u et v :
  rw [h1]
  rw [h2]
  norm_num


-- EXERCICE 3
-- Remplacer le 'sorry' par une preuve correcte.

-- CORRECTION

theorem exercice3a (x y : ℝ) (h : x + y = 3) :
    x ^ 2 + 2 * x * y + y ^ 2 = 3 ^ 2 := by
  rw [← h]  -- remplace 3 par x + y
  ring

theorem exercice3b (x y z : ℝ)
    (h1 : y = z + 1) (h2 : y = x + 2) :
    (x + 2) ^ 2 = z ^ 2 + 2 * z + 1 := by
  rw [← h2]  -- remplace x + 2
  rw [h1]    -- puis remplace y
  ring
