import Mathlib

/-!
# Atelier 04 — Arithmétique I
## Partie 4 : Z/nZ

[Vidéo du cours](https://youtu.be/ZNY5cnwmhoA)

Durée : 15 à 20 minutes
-/

-- COURS

-- On considère l'anneau Z/nZ des entiers modulo n.
-- Deux entiers a et b ont la même classe dans Z/nZ si et seulement si
-- a % n = b % n. Ce sont les calculs modulo n.

-- Exemples modulo n = 12 :
-- Addition :
--   20 + 10 = 6 (car 30 = 2 * 12 + 6)
--   23 = -1 (car 23 = 2 * 12 - 1 : ils sont égaux à une multiple de 12 près)
-- Multiplication :
--   3 * 6 = 6
--   5 ^ 2 = 1

-- En Lean, on précise 'a : ZMod n'.
-- Si a, b et n sont des valeurs numériques,
-- 'decide' permet de faire les calculs :
--   have h : (4 * 5 + 6 : ZMod 19) = 7 := by decide
-- 'rw', 'ring' et 'linear_combination' s'appliquent aussi.


-- Si on a une identité dans ℤ, par exemple 'h : 3 * a + 5 * b = 0',
-- on peut l'utiliser pour calculer modulo n.
-- Par exemple, 'simp [h]' simplifie '((3 * a + 5 * b : ℤ) : ZMod n)' en 0.

theorem exemple1 (a b : ZMod 7) (ha : a + 12 * b = 10) (hb : b = 20) :
    a = 1 := by
  rw [hb] at ha
  have h1 : (12 * 20 : ZMod 7) = 2 := by decide
  rw [h1] at ha
  have h2 : a = 10 - 2 := by linear_combination ha
  have h3 : (10 - 2 : ZMod 7) = 1 := by decide
  rw [h3] at h2
  exact h2


-- EXERCICE 1

-- 1.a Montrer que x = 2, 4, 8, 10 sont solutions de l'équation x^2 = 4 modulo 12.
-- Un théorème ou une ligne par solution.


-- 1.b Montrer le résultat suivant.
theorem exercice1b (k : ZMod 20) :
    (10 * k + 3) ^ 2 = 9 := by
  -- On développe le carré
  have h1 : (10 * k + 3) ^ 2 = 100 * k ^ 2 + 60 * k + 9 := by ring
  sorry

-- Essayez aussi avec 'simp'.


-- COURS

-- Pour vérifier que la fonction f(x) = x^2 - 2 ne s'annule jamais dans Z/3Z,
-- le plus simple est de faire tous les cas : x = 0, x = 1, x = 2.
-- Voici comment :

theorem exemple2 (x : ZMod 3) :
    x ^ 2 - 2 ≠ 0 := by
  -- Récupérer les trois cas possibles :
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
    revert x; decide
  -- Traiter chaque cas un par un :
  rcases hx with h0 | h1 | h2
  · -- x = 0
    rw [h0]
    decide
  · -- x = 1
    rw [h1]
    decide
  · -- x = 2
    rw [h2]
    decide


-- EXERCICE 2

-- 2.a
-- Voici une façon d'énoncer que le produit de deux entiers consécutif est toujours pair :
theorem exercice2a (k : ZMod 2) :
    k * (k + 1) = 0 := by
  have hk : k = 0 ∨ k = 1 := by
    revert k; decide
  rcases hk with h0 | h1
  · -- k = 0
    sorry
  · -- k = 1
    sorry

-- 2.b
-- La somme de deux carrés ne vaut jamais 3 modulo 4.

-- Distinguer 16 cas (4 cas pour x et 4 sous-cas pour y à chaque cas).
-- Pas malin, mais ça marche.

theorem exercice2b (x y : ZMod 4) :
    x ^ 2 + y ^ 2 ≠ 3 := by
  -- Quatre possibilités pour chaque variable
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    revert x
    decide
  have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by
    revert y
    decide
  -- On distingue les cas pour x, puis pour y.
  rcases hx with hx | hx | hx | hx
  · -- x = 0
    sorry
  · -- x = 1
    sorry
  · -- x = 2
    sorry
  · -- x = 3
    sorry

-- Bien sûr, il existe une façon moins répétitive de faire.
-- Quand il y a un nombre fini de cas, Lean peut les vérifier un par un.
-- Ici, 'revert x y' remet x et y dans le but sous forme d'un "pour tout",
-- puis 'decide' vérifie tous les cas.


theorem exercice2bshort (x y : ZMod 4) :
    x ^ 2 + y ^ 2 ≠ 3 := by
  sorry


-- COURS
-- a = 0 modulo n si et seulement si n divise a.
-- On verra le théorème dans la fiche suivante.
-- C'est souvent beaucoup plus efficace de faire les calculs modulo n
-- pour prouver la divisibilité.

-- EXERCICE 3

-- 3.a On veut montrer le résultat suivant :
-- "Quel que soit l'entier a impair, a^2 - 1 est divisible par 4."
-- Transformer d'abord ce résultat en un énoncé sur Z/nZ,
-- puis le prouver.

-- Voici les hypothèses du théorème :
-- theorem exercice3a (a : ZMod 4) (h : Odd a) :


-- Optionnel
-- 3.b Montrer que pour a impair, a^2 - 1 est toujours divisible par 8.
-- C'est évidemment mieux que 3.a (mais c'est un peu plus dur à justifier).
-- Vous pouvez y revenir après la fiche suivante.

theorem exercice3b (a : ZMod 8) (h : Odd a) :
    a ^ 2 - 1 = 0 := by
  rw [Odd] at h
  obtain ⟨k, hk⟩ := h
  rw [hk]
  -- Astuce :
  have h1 : (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 := by ring
  rw [h1]
  -- À finir : utiliser le fait que k * (k + 1) est pair.
  sorry


-- COURS

-- Exemple : on peut définir des fonctions.
-- Exemple f : Z/5Z → Z/5Z, f(x) = x ^ 2 - 2
def f (x : ZMod 5) : ZMod 5 := x ^ 2 - 2
-- Testez des valeurs :
#eval f 3
-- Vous pouvez vérifier que f ne s'annule jamais.
-- Vous pouvez aussi vérifier que la même expression, f(x) = x^2 - 2, sur Z/7Z
-- possède cette fois des zéros.

-- Si n est un entier quelconque,
-- on peut définir l'anneau général Z/nZ,
-- comme dans l'exemple ci-dessous :

/-
theorem exemple3 (n : ℕ) (a b : ZMod n) :
    blabla
-/
