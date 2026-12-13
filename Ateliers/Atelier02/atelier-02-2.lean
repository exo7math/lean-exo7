import Mathlib

/-!
# Atelier 02 — Récurrence et sommes finies
## Partie 2 : Travailler sur le but et sur les hypothèses

[Vidéo du cours (a)](https://youtu.be/g9C6NVrjfVA)
[Vidéo du cours (b)](https://youtu.be/RWOVsWPkEPQ)

Comment modifier le but et les hypothèses dans une preuve ?

Durée : 20 à 30 minutes
-/

-- COURS
-- Lean est très rigide :
-- pour reconnaître une égalité sans autre justification, Lean doit voir
-- les deux membres comme identiques.
-- Cela peut être pénible à l'usage.

-- Exemple :
--   (2 + a * 3) + c = (3 * a + c) + 2
-- demande une justification.
-- Bien sûr, on pourrait ici utiliser 'ring',
-- cependant 'ring' est un outil puissant
-- et dans certaines situations, on ne pourra pas l'utiliser.
-- Lean considère identiques seulement des expressions qui sont très élémentaires
-- ou qui sont des définitions : (ex. '2 + 3 = 5', 'n + 0 = n', mais pas '0 + n = n' !).

-- Il est donc important d'acquérir la compétence technique
-- afin de passer outre ces difficultés.

-- Voyez ces soucis comme votre Sudoku quotidien,
-- c'est une petite énigme intellectuelle
-- et avec la pratique vous aboutissez dans tous les cas.

-- Voici des choses à toujours avoir en tête :
--   a + b + c signifie (a + b) + c
-- même si les parenthèses ne sont pas affichées,
-- il faut les visualiser mentalement.
-- L'associativité de l'addition se traduit par un théorème à utiliser avec 'rw'
-- dans le sens direct ou inverse (avec ←) :
--   (a + b) + c = a + (b + c) : add_assoc

-- Autre exemple, la multiplication est commutative :
--   a * b = b * a : mul_comm


-- Comment les utiliser ?
-- Considérons le théorème :
--   (2 + a * 3) + c = (3 * a + c) + 2
-- L'instruction :
--   rw [mul_comm a 3]
-- remplace a * 3 par 3 * a :
--   (2 + 3 * a) + c = (3 * a + c) + 2
--
-- Avec :
--   rw [add_assoc]
-- le membre de gauche devient :
--   2 + (3 * a + c) = (3 * a + c) + 2
--
-- Enfin, l'instruction :
--   rw [add_comm]
-- échange les deux membres de l'addition du membre de gauche,
-- qui devient ainsi identique au membre de droite.


theorem exemple1 (a c : ℝ) :
    (2 + a * 3) + c = (3 * a + c) + 2 := by
  rw [mul_comm a 3]
  rw [add_assoc]
  rw [add_comm]


-- Une liste plus complète de lemmes est donnée à la fin de ce fichier.


-- EXERCICE 1
-- En vous aidant de la liste des lemmes à la fin de ce fichier,
-- démontrer les théorèmes suivants
-- (sans utiliser 'ring', ...).

theorem exercice1a (a b c : ℝ) :
    a + 1 + c * b = a + b * c + 1 := by
  sorry


theorem exercice1b (n : ℕ) :
    2 ^ (n + 1) * 2 ^ 0 + 2 ^ n * 3 = 2 ^ n * 5 := by
  sorry


theorem exercice1c (x y : ℝ) :
    (2 * x + 3) + y * x = x * (y + 2) + 3 := by
  sorry


-- COURS
-- Prenons l'exemple de 'rw [mul_comm]'
-- S'il y a plusieurs occurrences identiques elles sont toutes remplacées.
-- S'il y a plusieurs occurrences non identiques (par exemple a * b + c * d),
-- seule la première est remplacée.

-- On peut faire des substitutions ciblées :

-- 1. en explicitant tous les arguments
-- ex. rw [mul_comm a b]

-- 2. à l'aide de '_' qui agit comme un joker,
-- ex. rw [mul_comm _ b]
-- va chercher à transformer 'x * b' en 'b * x', pour le b donné
-- et le premier terme 'x' qui correspond.

-- 3. en ne remplaçant que la n-ème occurrence correspondante
-- ex. nth_rw 2 [mul_comm]
-- remplace 'x * y' en 'y * x' pour le second produit rencontré.

-- Commentaires : encore une fois cela fait partie des difficultés techniques de Lean,
-- il faut pouvoir passer ce cap sans se décourager.


theorem exemple2a (u v w : ℝ) :
    (u + 1) * v + (u + 1) * w = (u + 1) * v + w * (u + 1) := by
  rw [mul_comm _ w]

theorem exemple2b (x y z : ℝ) :
    x * y + x * (z + 1) = x * y + (z + 1) * x := by
  nth_rw 2 [mul_comm]


-- EXERCICE 2
-- 2.a Utiliser 'rw' avec 'mul_add' et le joker.

theorem exercice2a (a b c d : ℝ) :
    a * (b + c) + b * (c + d) =
    a * (b + c) + (b * c + b * d) := by
  sorry


-- 2.b Utiliser 'nth_rw' avec 'pow_two'.

theorem exercice2b (x y : ℝ) :
    x * x + y * y = x * x + y ^ 2 := by
  sorry


-- COURS
-- Pour l'instant, on a travaillé sur le but.
-- Par exemple, 'rw [h]' réécrit le but avec l'égalité h.
-- Une autre démarche est de partir de l'hypothèse
-- et de la transformer jusqu'à ce qu'elle coïncide avec le but.
-- 'rw [h2] at h1' réécrit l'hypothèse h1 avec l'égalité h2.
-- Si une de nos hypothèses h est exactement le but souhaité, on écrit 'exact h' pour conclure.

-- On peut aussi appliquer des tactiques à une hypothèse,
-- par exemple 'ring_nf at h1' normalise l'écriture algébrique dans h1.


theorem exemple3 (x y z : ℝ) (h1 : x + y ^ 2 = z ^ 3) (h2 : y = z ^ 2) :
    x + z ^ 4 = z ^ 3 := by
  rw [h2] at h1
  ring_nf at h1
  exact h1


-- EXERCICE 3
-- On se donne deux fonctions f et g avec :
--   f(u) = v
--   g(v) = 1
-- en posant w = g(f(u)), montrer w = 1.
-- (Il s'agit donc de montrer g(f(u)) = 1.)

-- Contrainte : vous n'avez le droit de modifier que les hypothèses, pas le but.

theorem exercice3 (f g : ℝ → ℝ) (u v w : ℝ)
    (h1 : f u = v)
    (h2 : g v = 1)
    (h3 : w = g (f u)) :
    w = 1 := by
  sorry


-- COURS
-- Comment trouver une preuve ?
-- Il n'y a pas de secret,
-- Lean est là pour vérifier une preuve que vous lui donnez.
-- Mais c'est à vous de lui fournir la preuve.
-- Donc pas de méthode miracle.

-- Voici quelques conseils pour trouver une preuve :
--   1. Utiliser un papier et un crayon.
--   2. Êtes-vous sûr d'avoir bien compris les maths ?
--   3. Séparer le problème en plusieurs sous-problèmes à traiter un par un.

-- Plus concrètement, avoir toujours en tête que :
--   a. Quel est le but ?
--      Vous pouvez modifier ce but.
--   b. Quelles sont mes hypothèses ?
--      Vous pouvez modifier les hypothèses.
--   c. De quels résultats intermédiaires ai-je besoin ?
--      Vous pouvez utiliser des théorèmes existants,
--      ou établir des résultats intermédiaires (avec have h : ...)

-- Devise :
-- "Chaque transformation doit rapprocher le but des hypothèses, ou les hypothèses du but."

-- Pour les preuves plus compliquées,
-- vous pouvez commencer par établir des théorèmes intermédiaires.

-- Enfin, cela vaut le coup de passer du temps à surmonter la barre technique
-- de l'apprentissage de Lean :
--   * maîtriser l'éditeur
--   * savoir lire InfoView (but, hypothèses, messages d'erreurs)
--   * maîtriser la syntaxe de Lean
--   * savoir jongler entre les réécritures ( (a+b)+c = a+(b+c),... )


-- EXERCICE 4
-- Travailler sur les hypothèses *et* le but afin de démontrer le théorème suivant :

theorem exercice4 (a b c d : ℝ)
    (h1 : a + b = c * d)
    (h2 : a + d * b = d)
    (h3 : d = -1) :
    b ^ 2 - a ^ 2 = -c := by
  sorry


-- COURS
-- Mémento des lemmes élémentaires
-- Cette liste n'est pas à apprendre, il faut juste savoir qu'elle existe.
-- Essayer de bien comprendre la logique du nommage
-- (exemple : 'zero_mul' vs 'mul_zero')

-- Commutativité et associativité :
--   add_comm       : a + b = b + a
--   add_assoc      : (a + b) + c = a + (b + c)
--   mul_comm       : a * b = b * a
--   mul_assoc      : (a * b) * c = a * (b * c)
--
-- Distributivité (utiliser ← pour factoriser) :
--   mul_add        : a * (b + c) = a * b + a * c
--   add_mul        : (a + b) * c = a * c + b * c
--
-- Éléments neutres et produits par zéro :
--   add_zero       : a + 0 = a
--   zero_add       : 0 + a = a
--   mul_one        : a * 1 = a
--   one_mul        : 1 * a = a
--   mul_zero       : a * 0 = 0
--   zero_mul       : 0 * a = 0
--
-- Puissances (n et m sont des entiers naturels) :
--   pow_zero       : a ^ 0 = 1
--   pow_one        : a ^ 1 = a
--   pow_two        : a ^ 2 = a * a
--   pow_succ       : a ^ (n + 1) = a ^ n * a
--   pow_succ'      : a ^ (n + 1) = a * a ^ n
--   pow_add        : a ^ (n + m) = a ^ n * a ^ m
--   pow_mul        : a ^ (n * m) = (a ^ n) ^ m
--   mul_pow        : (a * b) ^ n = a ^ n * b ^ n
