import Mathlib

/-!
# Atelier 04 — Arithmétique I
## Défi

Durée : 30 à 40 minutes
-/



-- EXERCICE 1
-- Théorème : si l'entier n est la somme de deux carrés,
-- alors 2*n l'est aussi.
-- Indication : si n = a^2 + b^2,
-- calculer (a+b)^2 + (a-b)^2.

theorem exerice1 (n : ℤ)
    (h : ∃ a b : ℤ, n = a ^ 2 + b ^ 2) :
    ∃ c d : ℤ, 2 * n = c ^ 2 + d ^ 2 := by
  sorry




-- EXERCICE 2

-- On veut montrer que 3^2027 + 1 est pair.
-- Pour cela, énoncer et démontrer les résultats suivants.

-- 2.a Le produit de deux entiers impairs est impair.
-- Nommer le théorème 'impair_mul'.

-- 2.b Toute puissance à exposant naturel d'un entier impair est impaire.
-- Nommer le théorème 'impair_pow' et utiliser la question 2.a.

-- 2.c Un entier est impair si et seulement si son successeur est pair.
-- Nommer le théorème 'impair_pair'.

-- 2.d En déduire que 3^n + 1 est pair pour n = 2027.
-- Donner l'énoncé et la preuve du théorème.



-- EXERCICE 3
-- ℝ est archimédien

theorem archimedien :
    ∀ x : ℝ, ∃ n : ℕ, n > x := by
  intro x
  exact exists_nat_gt x


-- 3.a Traduire ce théorème par une phrase en français.

-- 3.b En déduire que pour tout ε > 0, il existe un entier naturel n
-- tel que 0 < 1/n < ε. Donner l'énoncé et la preuve.

-- Remarque : c'est un cas très simplifié de la densité de ℚ dans ℝ
-- (ici juste autour de 0).

-- Aide : pour simplifier votre travail, vous pouvez démontrer
-- seulement la partie "1/n < ε" (mais ne prenez pas n = 0).

-- Les théorèmes utiles sont listés ci-dessous.

-- Indications :
-- * Écrire '1 / (n : ℝ)' et pas '1 / n'
-- * Il faut construire des inégalités intermédiaires
--   avec 'positivity' et 'linarith' pour obtenir les inégalités voulues
-- * Vous pouvez vous contenter de prouver 1/n < ε, c'est déjà pas mal

-- Théorèmes utiles :
-- 1 / (1 / x) = x : one_div_one_div
-- 1 / b < 1 / a : one_div_lt_one_div_of_lt h1 h2
--   avec h1 : 0 < a et h2 : a < b

-- Version simplifiée : juste "1/n < ε", sans choisir n = 0.
theorem exercice3 (ε : ℝ) (he : ε > 0) :
    ∃ n : ℕ, 1 / (n : ℝ) < ε := by
  sorry
