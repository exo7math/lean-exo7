import Mathlib

/-!
# Atelier 03 — Logique I
## Partie 4 : Le "ou" logique

[Vidéo du cours](https://youtu.be/WZToIKSz0HQ)

Durée : 10 à 15 minutes
-/


-- COURS
-- Si P et Q sont des assertions, alors la nouvelle assertion
--   "P ou Q"
-- est vraie si P est vrai ou bien si Q est vrai.
-- En maths, le "ou" est inclusif : les deux assertions peuvent être vraies.

-- En logique et en Lean le "ou" s'écrit "∨" (\or).

-- Construire un "ou" est facile.
-- Si on veut "P ∨ Q" alors soit on prouve P, soit on prouve Q
-- Avec 'left'/'right' on précise à Lean quel côté on souhaite justifier


theorem exemple1 (n : ℕ) (h : n ≥ 10) :
    (n ^ 2 ≤ 16) ∨ (n ^ 2 ≥ 25) := by
  -- je me concentre sur le côté droit uniquement :
  right
  -- et sa preuve est immédiate :
  nlinarith

-- COURS
-- Certains théorèmes donnent naturellement un "ou"

-- Un produit est nul si et seulement si un facteur est nul :
-- x * y = 0 ↔ x = 0 ∨ y = 0 : mul_eq_zero

-- Deux carrés sont égaux si et seulement si
-- les nombres sont égaux ou opposés :
-- x ^ 2 = y ^ 2 ↔ x = y ∨ x = -y : sq_eq_sq_iff_eq_or_eq_neg

-- Deux réels de même valeur absolue sont égaux ou opposés.
-- |x| = |y| ↔ x = y ∨ x = -y : abs_eq_abs

-- COURS
-- 'rw' permet aussi de remplacer une assertion
-- par une assertion équivalente.
-- Par exemple :
--   a - b = 0 ↔ a = b : sub_eq_zero
-- Ainsi 'rw [sub_eq_zero]' remplace 'a - b = 0' par 'a = b'.
-- Cela fonctionne dans le but ou dans une hypothèse,
-- même à l'intérieur d'un "et" ou d'un "ou".

-- De façon plus générale si 'h : P ↔ Q'
-- alors rw [h] remplace P par Q dans le but,
-- et rw [← h] remplace Q par P.

theorem exemple2 (a b : ℝ) (h : (a - 2) * (b - 3) = 0) :
    (a = 2) ∨ (b = 3) := by
  -- on change h en son équivalent via 'mul_eq_zero'
  rw [mul_eq_zero] at h
  rw [sub_eq_zero, sub_eq_zero] at h
  exact h


-- EXERCICE 1
-- 1.a Un "ou" à prouver à la main !
theorem exercice1a (x y : ℝ) (h : x = y) :
    (y ^ 3 = x ^ 3) ∨ (y ^ 3 = -x ^ 3) := by
  sorry

-- 1.b Un "ou" à récupérer d'un théorème.
theorem exercice1b (x y : ℝ) (h : y ^ 2 - x ^ 4 = 0) :
    (y = x ^ 2) ∨ (y = - x ^ 2) := by
  sorry


-- COURS
-- Comment utiliser un "ou" ?
-- C'est plus délicat !
-- Il faut montrer le même objectif dans les deux cas.
-- on utilise 'rcases' qui sépare la preuve en deux sous-preuves,
-- une pour chaque cas du "ou"

theorem exemple3 (x : ℝ) (h : (x = 2) ∨ (x = -2)) :
    x ^ 2 = 4 := by
  rcases h with h1 | h2
  -- 1er cas (h1 : x = 2) : on montre x ^ 2 = 4
  · rw [h1]
    norm_num
  -- 2nd cas (h2 : x = -2) : on montre aussi x ^ 2 = 4
  · rw [h2]
    norm_num

-- COURS
-- les blocs commencent par '·' et sont délimités par indentation,
-- tout ce que l'on fait dans un bloc, reste dans ce bloc,
-- lorsqu'on passe au bloc suivant, les hypothèses locales du bloc précédent s’effacent.


-- EXERCICE 2
-- Montrer que si x=a ou si x=b,
-- dans tous les cas on a (x-a)(x-b) = 0.

theorem exercice2 (x a b : ℝ) (h : (x = a) ∨ (x = b)) :
    (x - a) * (x - b) = 0 := by
  sorry

-- EXERCICE 3
-- Voici une version plus théorique de l'utilisation du "ou"
-- qui s'appelle « règle d’élimination du "ou" » en logique.
--   si P ∨ Q, P → R, Q → R alors R

theorem exercice3 (P Q R : Prop) (h1 : P ∨ Q) (h2 : P → R) (h3 : Q → R) :
    R := by
  sorry

-- EXERCICE 4
-- Exercice optionnel, gardez la tête froide
-- et un papier et un crayon.

-- On rappelle que 'a * b * c' c'est '(a * b) * c'
-- Par contre 'P ∨ Q ∨ R' c'est 'P ∨ (Q ∨ R)' (c'est une convention)
-- Ne serait-ce pas plus simple si on pouvait avoir le même parenthésage ?

theorem exercice4 (a b c : ℝ) (h : a * b * c = 0) :
    (a = 0) ∨ (b = 0) ∨ (c = 0) := by
  sorry
