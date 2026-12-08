import Mathlib

/-!
# Correction 01 — Calculs et identités
## Partie 2 : Identités numériques

[Vidéo de correction](https://youtu.be/9ftjBTvn7Uo)

Correction de `atelier-01-2.lean`.
-/

-- EXERCICE 1
-- Calculer et faire vérifier les calculs suivants par Lean.
-- (-2) puissance 5
-- (3/2)^2 - (1/4)^2
-- racine carrée de (3^2 + 4^2)
-- i^2

-- CORRECTION

theorem exercice1a :
    (-2 : ℤ) ^ 5 = -32 := by
  norm_num

theorem exercice1b :
    (3 / 2 : ℚ) ^ 2 - (1 / 4) ^ 2 = 35 / 16 := by
  norm_num

theorem exercice1c :
    Real.sqrt (3 ^ 2 + 4 ^ 2) = 5 := by
  norm_num

theorem exercice1d :
    Complex.I ^ 2 = -1 := by
  norm_num


-- EXERCICE 2
-- Déterminer les types des expressions suivantes :

def x := -5

def y := (2 : ℚ) / 3

def z := (1 + Complex.I) ^ 2

def f (x : ℝ) : ℝ := x + 1

def g (n : ℤ) : ℤ := n ^ 2 + 1

-- CORRECTION

#check x
#check y
#check z
#check f
#check g

-- x : ℤ
-- y : ℚ
-- z : ℂ
-- f : ℝ → ℝ
-- g : ℤ → ℤ
