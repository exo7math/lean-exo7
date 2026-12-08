import Mathlib

/-!
# Correction 01 — Calculs et identités
## Partie 1 : Identités algébriques

[Vidéo de correction](https://youtu.be/qQUVlUC9lnA)

Correction de `atelier-01-1.lean`.
-/

-- EXERCICE 1
-- 'sorry' : laisser provisoirement une preuve à compléter.
-- À vous de jouer : remplacer 'sorry'.

-- CORRECTION

theorem exercice1 (x y : ℝ) :
    (x + y) ^ 3 = x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 := by
  ring


-- EXERCICE 2
-- Donner un énoncé 'exercice2' et une preuve de l'identité classique :
--   x ^ 2 - y ^ 2 = ...
-- On obtient le symbole ℝ de l'ensemble des réels en tapant '\R'.

-- CORRECTION

theorem exercice2 (x y : ℝ) :
    (x ^ 2 - y ^ 2) = (x - y) * (x + y) := by
  ring


-- EXERCICE 3
-- Essayer de prouver ce "théorème" !

-- CORRECTION

-- Énoncé proposé : (u + v) ^ 4 = u ^ 4 + v ^ 4.
-- Faux : pour u = v = 1, le membre de gauche vaut 16, celui de droite 2.


-- EXERCICE 4
-- Terminer l'énoncé et donner la preuve.
-- theorem exercice4 (x : ℝ) (m n : ℕ) :
--     x ^ (m + n) = ...

-- CORRECTION

theorem exercice4 (x : ℝ) (m n : ℕ) :
    x ^ (m + n) = x ^ m * x ^ n := by
  ring


-- EXERCICE 5
-- Voici des énoncés corrects. Vérifier que la tactique 'ring' n'aboutit pas.
-- 5a : |x| ^ 2 = x ^ 2
-- 5b : x / x = 1 sous l'hypothèse x ≠ 0

-- CORRECTION

-- Les deux énoncés sont vrais, mais 'ring' ne suffit pas.
-- 5a : 'ring' ne traite pas la valeur absolue.
-- 5b : 'ring' n'utilise pas l'hypothèse x ≠ 0 pour simplifier x / x.
