import Mathlib

/-!
# Atelier 01 — Calculs et identités
## Partie 2 : Identités numériques

[Vidéo du cours](https://youtu.be/OBWOx6FEiCc)

Exemples de calculs numériques avec 'norm_num'.

Durée : 5 à 10 minutes
-/

-- COURS
-- 'norm_num' permet de justifier un calcul numérique.

theorem exemple1 :
    (-2 : ℤ) + 5 = 3 := by
  norm_num

theorem exemple2 :
    (1 / 2 : ℚ) + 1 / 3 + 1 / 4 = 13 / 12 := by
  norm_num

-- COURS
-- On peut préciser à Lean le type des nombres que l'on manipule,
-- par exemple avec '(-2 : ℤ)' ou '(1 / 2 : ℚ)'.
-- Lean peut aussi comprendre le type des nombres à partir du contexte.
-- Exemples :
--   Real.sqrt 2 (pour le nombre réel, racine carrée de 2),
--   1 + Complex.I (pour le nombre complexe 1 + i)


-- EXERCICE 1
-- Calculer et faire vérifier les calculs suivants par Lean.
-- (-2) puissance 5
-- (3/2)^2 - (1/4)^2
-- racine carrée de (3^2 + 4^2)
-- i^2


-- COURS
-- 'def' : définir un nombre ou une fonction.
-- Exemple : 'def f (x : ℝ) : ℝ := x + 1'.
-- On obtient les symboles ℕ, ℤ, ℚ, ℝ, ℂ en tapant '\N', '\Z', '\Q', '\R', '\C'.
-- On peut obtenir le type d'une expression avec la commande `#check`,
-- et davantage d'informations avec `#print`.
-- Placer le curseur sur la commande pour lire son résultat dans l'InfoView.


-- EXERCICE 2
-- Déterminer les types des expressions suivantes :

def x := -5

def y := (2 : ℚ) / 3

def z := (1 + Complex.I) ^ 2

def f (x : ℝ) : ℝ := x + 1

def g (n : ℤ) : ℤ := n ^ 2 + 1
