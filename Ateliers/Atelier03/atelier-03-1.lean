import Mathlib

/-!
# Atelier 03 — Logique I
## Partie 1 : Utiliser une implication

[Vidéo du cours](https://youtu.be/dHg_5DO4jvQ)

Nous fabriquons des preuves à l'aide d'implications

Durée : 20 à 25 minutes
-/

-- COURS
-- En logique on considère deux valeurs de vérité seulement : Vrai ou Faux.

-- Une "assertion" est une phrase mathématique qui prend soit la valeur Vrai,
-- soit la valeur Faux.
-- Exemples :
--   "2 + 2 = 4" (Vrai),
--   "2 * 3 = 7" (Faux),
--   "n > 5", pour n donné, qui peut être Vrai ou Faux selon n.

-- Le type Lean d'une assertion est 'Prop'
-- (pour 'Proposition' en anglais qui est un peu un faux-ami).

-- Si P et Q sont deux assertions, on définit une nouvelle assertion :
-- L'implication "P → Q".
-- Qui se lit "P implique Q" ou bien "si P alors Q".

-- La règle principale qui régit les preuves
-- est l'utilisation des implications,
-- règle nommée "modus ponens"
-- Modus ponens : "Si P est Vrai et si P → Q, alors Q est Vrai."

-- Notez que l'implication seule ne suffit pas à avoir Q Vrai.


-- Nous allons d’abord utiliser des implications déjà connues.
-- Nous apprendrons plus tard à en démontrer.

-- Voyons comment faire en Lean.


theorem exemple1 (x : ℝ) (f : ℝ → ℝ) (hx : x > 0) (h : x > 0 → f (x) > 0) :
    f (x) > 0 := by
  -- Pour l'instant le but est f (x) > 0.
  -- Mais on a h : x > 0 → f (x) > 0,
  -- donc il suffirait de prouver x > 0
  apply h
  -- Le but est maintenant x > 0.
  -- Ça tombe bien c'est exactement l'hypothèse hx :
  exact hx

-- COURS
-- La flèche → s'obtient avec '\imp' (pour implication),
-- ou '\r' (pour 'right') ou '\to' (pour 'vers')

-- Remarque : la flèche de ℝ → ℝ décrit une fonction,
-- tandis que celle de P → Q exprime ici une implication.


-- COURS

-- L'énoncé d'un théorème peut fournir une implication.
-- On peut faire appel à ce théorème pour utiliser cette implication.

theorem monimplication (t : ℝ) :
    t > 4 → Real.sqrt t > 2 := by
  sorry  -- on admet cette preuve

theorem exemple2 (x : ℝ) (hx : x > 4) :
    x + (Real.sqrt x) + 1 > 7 := by
  -- On cherche une inégalité sur la racine carrée
  -- En utilisant l'implication du théorème précédent
  have h : Real.sqrt x > 2 := by
    apply monimplication x
    exact hx
  -- On conclut par un calcul facile
  -- sur les inégalités (voir la fiche suivante)
  linarith


-- EXERCICE 1
-- Soient n et m deux entiers naturels, on sait :
--   n < m → n+1 < m+1 : Nat.succ_lt_succ
-- 1.a On suppose n < m, montrer n+1 < m+1
-- 1.b Puis montrer n+2 < m+2


theorem exercice1a (n m : ℕ) (h : n < m) :
    n + 1 < m + 1 := by
  sorry

theorem exercice1b (n m : ℕ) (h : n < m) :
    n + 2 < m + 2 := by
  sorry

-- EXERCICE 2
-- On admet que la fonction exponentielle
-- est strictement croissante :

theorem exp_croissante (x y : ℝ) :
    (x < y) → (Real.exp x < Real.exp y) := by
  sorry  -- ne pas chercher à le démontrer

-- Que dit l'énoncé de l'exercice 2 ?
-- Terminer la preuve.
-- Rappel :
--   exp(0) = 1 : Real.exp_zero


theorem exercice2 (x : ℝ) (hx : 0 < x) :
    1 < Real.exp x := by
  sorry


-- COURS

-- P : Prop désigne une assertion,
-- tandis que hP : P désigne une preuve de cette assertion,
-- autrement dit P est Vrai.
-- Déclarer une assertion ne signifie pas disposer de sa preuve

-- Voici un exemple plus théorique qui est juste
-- la reformulation du 'modus ponens' en Lean
-- on a P Vrai et P → Q, donc Q Vrai.

theorem exemple3 (P Q : Prop) (hP : P) (hPQ : P → Q) :
    Q := by
  apply hPQ
  exact hP


-- EXERCICE 3
-- Un peu théorique, mais trois lignes suffisent !
theorem exercice3 (P Q R : Prop) (hP : P) (hPQ : P → Q) (hQR : Q → R) :
    R := by
  sorry

-- COURS
-- Équivalence "P ↔ Q" signifie "P → Q" et "Q → P".
-- On dit aussi "P si et seulement si Q" (abrégé "ssi")
-- En anglais "P if and only if Q" ("iff").

-- En Lean on obtient '↔' par '\iff'.
-- On extrait l'implication directe par .mp (pour modus ponens)
-- et l'implication réciproque par .mpr (pour modus ponens reverse)


theorem exemple4a (P Q : Prop) (h : P ↔ Q) :
    P → Q := by
  exact h.mp

theorem exemple4b (P Q : Prop) (h : P ↔ Q) :
    Q → P := by
  exact h.mpr


-- COURS
-- Quand on dispose d'une équivalence,
-- comment trouver le bon sens à utiliser ?
-- choisir .mp ou .mpr consiste à regarder ce qu’on possède
-- et ce qu’on veut obtenir.

-- On dispose de 'h : P ↔ Q'.
-- Si mon but est de prouver Q, alors je veux utiliser la flèche '→ Q',
-- donc je fais 'apply h.mp' pour utiliser le sens direct.
-- Le but dans Lean est maintenant de prouver P
-- (et en effet si je prouve P, j’aurai prouvé Q car P → Q).

-- Si mon but est de prouver P, alors j'utilise la flèche 'P ←'
-- donc dans le sens réciproque (mpr).
-- Après 'apply h.mpr' le but sera de démontrer Q.

-- Bilan : on regarde le but,
-- et on utilise le sens de la flèche qui va vers ce but.


-- EXERCICE 4

-- Voici deux équivalences
--   0 ≤ b - a ↔ a ≤ b : sub_nonneg
--   Real.exp a ≤ Real.exp b ↔ a ≤ b : Real.exp_le_exp


-- Montrer le résultat suivant
-- en utilisant la bonne implication issue de
-- chacune des équivalences

theorem exercice4 (x y : ℝ) (h : 0 ≤ y - x) :
    Real.exp x ≤ Real.exp y := by
  sorry


-- EXERCICE 5
-- Voici une équivalence facile
--   x^2 = 0 ↔ x = 0 : sq_eq_zero_iff
-- Utilisez-la pour prouver le théorème suivant

theorem exercice5 (P Q : Prop) (a b : ℝ)
    (h1 : P ↔ Q) (h2 : Q) (h3 : P → (a + b) ^ 2 = 0) :
    a + b = 0 := by
  sorry
