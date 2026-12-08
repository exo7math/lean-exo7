import Mathlib

/-!
# Atelier 01 — Calculs et identités
## Partie 1 : Identités algébriques

[Vidéo du cours](https://youtu.be/K0Zv4JPp2o4)

Premiers exemples de calculs algébriques avec 'ring'.

Durée : 5 à 10 minutes
-/

-- COURS
-- Voici un premier théorème en Lean

theorem exemple1 (a b : ℝ) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

-- Après 'theorem' viennent le nom du théorème, les variables avec leurs types,
-- puis le signe ':' et l'énoncé à démontrer. La preuve suit ':= by'.
-- Ici 'ring' : démontrer une égalité par un calcul algébrique.

-- COURS
-- Dans l'InfoView, placer le curseur après 'by' pour voir le but initial,
-- puis à la fin d'une ligne pour voir le résultat de l'étape.
-- '⊢' : but à démontrer. 'No goals' : plus aucun but à prouver.


-- EXERCICE 1
-- 'sorry' : laisser provisoirement une preuve à compléter.
-- À vous de jouer : remplacer 'sorry'.

theorem exercice1 (x y : ℝ) :
    (x + y) ^ 3 = x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 := by
  sorry


-- EXERCICE 2
-- Donner un énoncé 'exercice2' et une preuve de l'identité classique :
--   x ^ 2 - y ^ 2 = ...
-- On obtient le symbole ℝ de l'ensemble des réels en tapant '\R'.


-- COURS
-- Avec 'sorry', Lean accepte provisoirement l'énoncé sans vérifier qu'il est vrai.
-- Lean ne peut pas vérifier un énoncé faux :
--   vous devez d'abord lui fournir un énoncé juste,
--   puis donner la preuve.


-- EXERCICE 3
-- Essayer de prouver ce "théorème" !

theorem exercice3 (u v : ℝ) :
    (u + v) ^ 4 = u ^ 4 + v ^ 4 := by
  sorry


-- COURS
-- La tactique 'ring' permet de prouver des identités algébriques ou polynomiales.


-- EXERCICE 4
-- Terminer l'énoncé et donner la preuve.
-- theorem exercice4 (x : ℝ) (m n : ℕ) :
--     x ^ (m + n) = ...


-- COURS
-- 'ring' permet de prouver certaines identités algébriques ou polynomiales,
-- mais elle a des limites.


-- EXERCICE 5
-- Voici des énoncés corrects. Vérifier que la tactique 'ring' n'aboutit pas.
-- 5a : |x| ^ 2 = x ^ 2
-- 5b : x / x = 1 sous l'hypothèse x ≠ 0
