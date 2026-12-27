import Mathlib

/-!
# Correction 04 — Arithmétique I
## Partie 4 : Z/nZ

[Vidéo du cours](https://youtu.be/ZNY5cnwmhoA)

Correction de `atelier-04-4.lean`.
-/

-- EXERCICE 1

-- 1.a Montrer que x = 2, 4, 8, 10 sont solutions de l'équation x^2 = 4 modulo 12.
-- Un théorème ou une ligne par solution.

-- CORRECTION
example : (2 ^ 2 : ZMod 12) = 4 := by decide

example : (4 ^ 2 : ZMod 12) = 4 := by decide

theorem exercice1a :
    (8 ^ 2 : ZMod 12) = 4 := by decide

example : (10 ^ 2 : ZMod 12) = 4 := by decide


-- 1.b Montrer le résultat suivant.

-- CORRECTION
theorem exercice1b (k : ZMod 20) :
    (10 * k + 3) ^ 2 = 9 := by
  -- On développe le carré.
  have h1 : (10 * k + 3) ^ 2 = 100 * k ^ 2 + 60 * k + 9 := by ring
  rw [h1]
  have h100 : (100 : ZMod 20) = 0 := by decide
  have h60 : (60 : ZMod 20) = 0 := by decide
  rw [h100, h60]
  ring

-- On peut aussi conclure avec 'simp'.
theorem exercice1b_simp (k : ZMod 20) :
    (10 * k + 3) ^ 2 = 9 := by
  have h1 : (10 * k + 3) ^ 2 = 100 * k ^ 2 + 60 * k + 9 := by ring
  have h100 : (100 : ZMod 20) = 0 := by decide
  have h60 : (60 : ZMod 20) = 0 := by decide
  rw [h1]
  simp [h100, h60]


-- EXERCICE 2

-- CORRECTION
theorem exercice2a (k : ZMod 2) :
    k * (k + 1) = 0 := by
  have hk : k = 0 ∨ k = 1 := by
    revert k; decide
  rcases hk with h0 | h1
  · -- k = 0
    rw [h0]
    decide
  · -- k = 1
    rw [h1]
    decide

-- La somme de deux carrés ne vaut jamais 3 modulo 4.
-- Distinguer 16 cas (4 cas pour x et 4 sous-cas pour y à chaque cas).
-- Pas malin, mais ça marche.

-- CORRECTION
theorem exercice2b (x y : ZMod 4) :
    x ^ 2 + y ^ 2 ≠ 3 := by
  -- Quatre possibilités pour chaque variable
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    revert x
    decide
  have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by
    revert y
    decide
  -- On distingue les 16 cas
  rcases hx with hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
  · rcases hy with hy | hy | hy | hy
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
  · rcases hy with hy | hy | hy | hy
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
  · rcases hy with hy | hy | hy | hy
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide
    · rw [hx, hy]
      decide

-- Une façon moins répétitive : Lean vérifie tous les cas avec 'decide'.
theorem exercice2bshort (x y : ZMod 4) :
    x ^ 2 + y ^ 2 ≠ 3 := by
  revert x y
  decide


-- EXERCICE 3

-- 3.a On veut montrer le résultat suivant :
-- "Quel que soit l'entier a impair, a^2 - 1 est divisible par 4."
-- Transformer d'abord ce résultat en un énoncé sur Z/nZ,
-- puis le prouver.

-- Voici les hypothèses du théorème :
-- theorem exercice3a (a : ZMod 4) (h : Odd a) :

-- CORRECTION
theorem exercice3a (a : ZMod 4) (h : Odd a) :
    a ^ 2 - 1 = 0 := by
  rw [Odd] at h
  obtain ⟨k, hk⟩ := h
  rw [hk]
  have h1 : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
  rw [h1]
  have h2 : (4 : ZMod 4) = 0 := by decide
  rw [h2]
  ring


-- Optionnel
-- 3.b Montrer que pour a impair, a^2 - 1 est toujours divisible par 8.
-- C'est évidemment mieux que 3.a (mais c'est un peu plus dur à justifier).
-- Vous pouvez y revenir après la fiche suivante.

-- CORRECTION
theorem exercice3b (a : ZMod 8) (h : Odd a) :
    a ^ 2 - 1 = 0 := by
  rw [Odd] at h
  obtain ⟨k, hk⟩ := h
  rw [hk]
  -- Astuce :
  have h1 : (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 := by ring
  rw [h1]
  -- Le produit de deux entiers consécutifs est pair.
  -- On peut le vérifier ici en distinguant tous les cas modulo 8 :
  have hpair : ∀ m : ZMod 8, ∃ l : ZMod 8, m * (m + 1) = l + l := by
    decide
  obtain ⟨l, hl⟩ := hpair k
  have h8 : (8 : ZMod 8) = 0 := by decide
  have h2 : (4 : ZMod 8) * k * (k + 1) = 0 := by
    rw [mul_assoc, hl]
    calc
      (4 : ZMod 8) * (l + l) = 8 * l := by ring
      _ = 0 := by
        rw [h8]
        ring
  rw [h2]
  ring


-- La fonction f sur Z/5Z ne s'annule jamais.
def f (x : ZMod 5) : ZMod 5 := x ^ 2 - 2

example (x : ZMod 5) : f x ≠ 0 := by
  revert x
  decide

-- La même expression sur Z/7Z possède un zéro :
example : ∃ x : ZMod 7, x ^ 2 - 2 = 0 := by
  use 3
  decide
