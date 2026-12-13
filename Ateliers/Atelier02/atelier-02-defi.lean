import Mathlib

/-!
# Atelier 02 — Récurrence et sommes finies
## Défi : Récurrence et sommes finies

Calculs de sommes.

Durée : 30 à 45 minutes
-/


-- EXERCICE 1
-- On considère la suite définie par récurrence
--   u(0) = 0
--   u(n+1) = 3 u(n) + 2

-- 1.a Définir la suite u(n) en Lean.
-- 1.b Calculer u(1), u(2), u(3), u(4) avec Lean.
-- 1.c Conjecturer une formule directe pour u(n) + 1.
-- 1.d Énoncer et démontrer le théorème correspondant avec Lean.


-- EXERCICE 2
-- Prouver les identités suivantes :
-- 2.a a + 2 * a * b = a * (2 * b + 1)
-- 2.b x * y * x = y * x ^ 2
-- 2.c x ^ (n + 1) + x ^ n = (1 + x) * x ^ n

-- Utiliser uniquement les lemmes suivants :
--   add_xxx, mul_xxx, pow_xxx ...
-- Ne pas utiliser les tactiques de calcul automatique :
--   norm_num, ring, simp, ...


-- EXERCICE 3
-- Démontrer les théorèmes suivants,
-- sans jamais changer le but final.
-- Vous avez juste le droit de modifier les hypothèses ou d'en ajouter.
-- Utiliser 'have', 'congrArg', 'rw [...] at h' et 'exact'.
-- Vous pouvez utiliser 'norm_num' et 'ring',...

theorem exercice3a (x y : ℝ)
    (h1 : x + y = 3)
    (h2 : x * y = 2) :
    x ^ 2 + y ^ 2 = 5 := by
  sorry

theorem exercice3b (x y : ℝ)
    (h1 : x ^ 2 = y ^ 2)
    (h2 : x + y = 4) :
    x = y := by
  sorry


-- EXERCICE 4
-- Pour n entier naturel donné, on considère la somme
--   S(x,n) = 1 + 2*x + 3*x^2 + ... + (n+1)*x^n
-- Le but est de donner une formule simple de S(x,n).
-- Pour éviter les soucis, on peut supposer x ∈ ℕ.

-- 4.a Définir une fonction S1 qui calcule S(x,n) par une formule de récurrence.
-- 4.b Définir une fonction S2 qui calcule S(x,n) à l'aide d'une somme.
-- Vérifier que vos deux formules coïncident pour quelques valeurs.
-- On fixe maintenant x = 2.
-- 4.c Par la fonction S1 ou S2 de votre choix, montrer par récurrence la formule :
--   S(2,n) = n*2^(n+1) + 1
