import Mathlib

/-!
# Atelier 04 — Arithmétique I
## Partie 3 : Division euclidienne

[Vidéo du cours](https://youtu.be/FZ6nN5j1u-I)

Durée : 15 à 20 minutes
-/

-- Dans cette fiche, on travaille surtout avec les entiers naturels (ℕ).

-- COURS
-- Division euclidienne

-- q = a / b : quotient de la division euclidienne de a par b
-- r = a % b : reste de cette division

-- ATTENTION
-- Si a et b sont des entiers (dans ℕ ou ℤ), alors
-- a / b est un entier.
-- Exemple :
#check 5 / 2  -- renvoie son type, ici ℕ
#eval 5 / 2   -- renvoie sa valeur, ici 2

-- Spécificité de Lean : diviser par 0 n'est pas interdit et renvoie 0 :
#eval 5 / 0   -- renvoie 0

-- Piège : 2 * (5 / 2) n'est pas égal à 5 ! Car 5 / 2 vaut 2.

-- Pour travailler avec des rationnels, il faut absolument le préciser à Lean :
#check (5 : ℚ) / 2   -- renvoie son type, ici ℚ
#eval (5 : ℚ) / 2    -- renvoie sa valeur, ici 5/2


-- De même, il faut faire attention avec la différence :
-- Lean autorise le calcul 3 - 5 dans ℕ, mais renvoie 0 !
#check 3 - 5  -- renvoie son type, ici ℕ
#eval 3 - 5   -- renvoie 0


-- COURS
-- Division euclidienne (partie I : existence)
-- Pour tous a et b entiers naturels,
-- il existe q, r tels que
-- a = b * q + r
-- où q = a / b et r = a % b.

-- En plus, si b > 0, alors r < b.

-- Ces propriétés sont des théorèmes de Lean.
--   a % b + b * (a / b) = a : Nat.mod_add_div
--   si b > 0, alors a % b < b : Nat.mod_lt

theorem exemple1a (a b : ℕ) :
    a % b + b * (a / b) = a := by
  exact Nat.mod_add_div a b

theorem exemple1b (a b : ℕ) (hb : 0 < b) :
    a % b < b := by
  exact Nat.mod_lt a hb

theorem exemple1c (a b : ℕ) :
    (a % b = 0) → (b ∣ a) := by
  intro h
  have h1 := Nat.mod_add_div a b
  rw [h, zero_add] at h1
  rw [dvd_def]
  use (a / b)
  exact h1.symm

-- Remarque : la réciproque est vraie (voir plus bas).


-- EXERCICE 1

-- Montrer que si a1 % b = a2 % b, alors b divise a1 - a2.

-- Indication : écrire les deux égalités données par les divisions euclidiennes
-- et faire la différence.

-- Théorèmes utiles :
--   (k + n) - (k + m) = n - m : Nat.add_sub_add_left
--   k * (n - m) = k * n - k * m : Nat.mul_sub_left_distrib

theorem exercice1 (a1 a2 b : ℕ) (h : a1 % b = a2 % b) :
    b ∣ (a1 - a2) := by
  sorry


-- COURS

-- En mathématiques, quand on dit "il existe x tel que P(x)",
-- cela signifie en fait "il existe au moins un x tel que P(x)".
-- Si on veut "il existe un **unique** x tel que P(x)",
-- alors il faut ajouter à l'existence la condition suivante :
--   si on a P(x) et P(y) alors x = y.
-- Autrement dit, si c'est vérifié pour deux éléments,
-- alors en fait ces éléments sont identiques.
-- Cela revient à dire qu'un seul élément est possible.


-- EXERCICE 2
-- Notre but sera d'étudier l'unicité de la division euclidienne.
-- On commence par un cas plus simple :
-- l'unicité du quotient dans le cas de la divisibilité,
-- c'est-à-dire si a = b * q, alors q est unique.
-- Ce qui se reformule :
-- si a = b * q1 et a = b * q2 alors q1 = q2.
-- Attention, il faut en plus que b soit non nul.

-- Dans l'énoncé Lean ci-dessous, on travaille dans ℤ
-- et le diviseur est noté a, c'est donc a qui doit être non nul.

-- Indication :
-- Voici comment simplifier par a avec 'mul_right_cancel₀' si a est non nul.
-- L'indice ₀ rappelle l'hypothèse : il s'obtient avec '\0'.
example (a x y : ℝ) (h0 : a ≠ 0) (h : x * a = y * a) :
    x = y := by
  exact mul_right_cancel₀ h0 h

theorem exercice2 (a b q1 q2 : ℤ)
    (h0 : a ≠ 0)
    (h1 : b = q1 * a)
    (h2 : b = q2 * a) :
    q1 = q2 := by
  sorry


-- COURS 3

-- Division euclidienne (partie II : unicité)
-- Le quotient q et le reste r dans la division euclidienne
-- sont uniques, avec r < b.
-- Il faut en plus b > 0 pour avoir cette unicité.

-- C'est le théorème 'Nat.div_mod_unique'
-- à utiliser comme l'exemple ci-dessous :

theorem exemple3 (a b q r : ℕ) (hb : b > 0) :
    (a / b = q ∧ a % b = r) ↔
      (r + b * q = a ∧ r < b) := by
  exact Nat.div_mod_unique hb

-- Il faut le comprendre ainsi :
-- La seule façon d'avoir a = b * q + r avec r < b est que
--   q = a / b et r = a % b.


-- EXERCICE 3
-- Énoncez et démontrez la réciproque de l'exemple 1.c.
-- Indications :
--   Sous l'hypothèse b ∣ a, trouver q et r tels que a = b * q + r et r < b.
--   Utiliser l'unicité.
--   Supposer b > 0 pour vous simplifier la vie.
