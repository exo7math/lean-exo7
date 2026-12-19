import Mathlib

/-!
# Correction 03 — Logique I
## Partie 4 : Le "ou" logique

[Vidéo du cours](https://youtu.be/WZToIKSz0HQ)

Correction de `atelier-03-4.lean`.
-/


-- EXERCICE 1
-- 1.a Un "ou" à prouver à la main !

-- CORRECTION

theorem exercice1a (x y : ℝ) (h : x = y) :
    (y ^ 3 = x ^ 3) ∨ (y ^ 3 = -x ^ 3) := by
  left
  rw [h]

-- 1.b Un "ou" à récupérer d'un théorème.

theorem exercice1b (x y : ℝ) (h : y ^ 2 - x ^ 4 = 0) :
    (y = x ^ 2) ∨ (y = - x ^ 2) := by
  have h1 : y ^ 2 = (x ^ 2) ^ 2 := by
    rw [← sub_eq_zero]
    ring_nf
    exact h
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  exact h1


-- EXERCICE 2
-- Montrer que si x=a ou si x=b,
-- dans tous les cas on a (x-a)(x-b) = 0.

-- CORRECTION

theorem exercice2 (x a b : ℝ) (h : (x = a) ∨ (x = b)) :
    (x - a) * (x - b) = 0 := by
  rcases h with ha | hb
  -- 1er cas (ha : x = a)
  · rw [ha]
    have haa : a - a = 0 := by ring
    rw [haa]
    rw [zero_mul]
  -- 2nd cas (hb : x = b)
  · rw [hb]
    have hbb : b - b = 0 := by ring
    rw [hbb]
    rw [mul_zero]


-- EXERCICE 3
-- Voici une version plus théorique de l'utilisation du "ou"
-- qui s'appelle « règle d’élimination du "ou" » en logique.
--   si P ∨ Q, P → R, Q → R alors R

-- CORRECTION

theorem exercice3 (P Q R : Prop) (h1 : P ∨ Q) (h2 : P → R) (h3 : Q → R) :
    R := by
  rcases h1 with hP | hQ
  -- 1er cas (hP : P)
  · apply h2
    exact hP
  -- 2nd cas (hQ : Q)
  · apply h3
    exact hQ


-- EXERCICE 4
-- Exercice optionnel, gardez la tête froide
-- et un papier et un crayon.

-- On rappelle que 'a * b * c' c'est '(a * b) * c'
-- Par contre 'P ∨ Q ∨ R' c'est 'P ∨ (Q ∨ R)' (c'est une convention)
-- Ne serait-ce pas plus simple si on pouvait avoir le même parenthésage ?

-- CORRECTION

theorem exercice4 (a b c : ℝ) (h : a * b * c = 0) :
    (a = 0) ∨ (b = 0) ∨ (c = 0) := by
  -- Astuce : on commence par se ramener au même parenthésage
  -- Plus simple pour la suite
  rw [mul_assoc] at h
  have h1 : (a = 0) ∨ (b * c = 0) := mul_eq_zero.mp h
  rcases h1 with h2 | h3
  · left
    exact h2
  · have h4 : (b = 0) ∨ (c = 0) := mul_eq_zero.mp h3
    right
    exact h4
