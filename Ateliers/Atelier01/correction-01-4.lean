import Mathlib

/-!
# Correction 01 — Calculs et identités
## Partie 4 : Égalités (suite)

[Vidéo de correction](https://youtu.be/j6SwmfI7xXc)

Correction de `atelier-01-4.lean`.
-/

-- EXERCICE 1
-- Compléter la preuve en détaillant les calculs avec 'calc'.
-- Indication : écrire d'abord la preuve sur une feuille.

def g (x : ℝ) := x ^ 2 + x + 1

-- CORRECTION

theorem exercice1 (x : ℝ) (n : ℤ) :
    g (x + n) - g (x - n) = 2 * n * (2 * x + 1) := by
  calc
    g (x + n) - g (x - n)
      = (x + n) ^ 2 + (x + n) + 1 - ((x - n) ^ 2 + (x - n) + 1) := by rfl
    _ = 4 * n * x + 2 * n := by ring
    _ = 2 * n * (2 * x + 1) := by ring


-- EXERCICE 2
-- Compléter la preuve en détaillant les calculs avec 'calc'.

-- CORRECTION

theorem exercice2 (x y z : ℝ) (h1 : z ^ 2 = x ^ 2 + y ^ 2) (h2 : z = 2) :
    (x + y + z) ^ 2 = 2 * (x + 2) * (y + 2) := by
  calc
    -- remplacer z par sa valeur
    (x + y + z) ^ 2 = (x + y + 2) ^ 2 := by rw [h2]
    -- développer le carré
    _ = x ^ 2 + y ^ 2 + 2 * x * y + 4 * x + 4 * y + 4 := by ring
    -- remplacer x^2 + y^2 par z^2
    _ = z ^ 2 + 2 * x * y + 4 * x + 4 * y + 4 := by rw [← h1]
    -- remplacer z par sa valeur
    _ = 2 ^ 2 + 2 * x * y + 4 * x + 4 * y + 4 := by rw [h2]
    -- simplifier
    _ = 2 * (x + 2) * (y + 2) := by ring


-- EXERCICE 3
-- Compléter la preuve en utilisant des résultats intermédiaires avec 'have'.
-- Indication : 'unfold F' déplie la définition de F.

def F (x : ℝ) := 2 * x + 1

def G (x : ℝ) := x ^ 2

-- CORRECTION

theorem exercice3 (x : ℝ) :
    F (2 * x ^ 2) - G (2 * x) = 1 := by
  have h1 : F (2 * x ^ 2) = 4 * x ^ 2 + 1 := by
    unfold F
    ring
  have h2 : G (2 * x) = 4 * x ^ 2 := by
    unfold G
    ring
  rw [h1]
  rw [h2]
  ring


-- EXERCICE 4
-- Compléter la preuve en utilisant des résultats intermédiaires avec 'have'.

-- CORRECTION

theorem exercice4 (a b : ℝ)
    (h1 : a + b = 5) (h2 : a * b = 6) :
    a ^ 3 + b ^ 3 = 35 := by
  -- Une identité qui fait apparaître a + b et a * b
  have h3 : a ^ 3 + b ^ 3 =
      (a + b) * ((a + b) ^ 2 - 3 * (a * b)) := by
    ring
  -- Calcul du second facteur
  have h4 : (a + b) ^ 2 - 3 * (a * b) = 7 := by
    rw [h1, h2]
    norm_num
  -- Conclusion
  rw [h3, h4, h1]
  norm_num
