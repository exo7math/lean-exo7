import Mathlib

/-!
# Atelier 04 — Arithmétique I
## Partie 2 : Pour tout

[Vidéo du cours](https://youtu.be/KqmeagFT2Lk)

Durée : 15 à 20 minutes
-/


-- COURS
-- Le symbole ∀, pour "pour tout", s'obtient avec '\forall'.
-- L'assertion
--   ∀ x : E, P(x)
-- signifie que, quel que soit l'élément x de E, P(x) est vérifiée.

-- Pour justifier une assertion avec un "pour tout",
-- il faut fournir à Lean une preuve valable pour n'importe quel x,
-- que l'on introduit par 'intro x'.


-- Voici la phrase "pour tout réel, son carré est positif".
theorem exemple1 :
    (∀ x : ℝ, x ^ 2 ≥ 0) := by
  -- Soit x quelconque, mais fixé :
  intro x
  -- Je dois donner une preuve pour ce x :
  exact sq_nonneg x

  -- Dans l'énoncé, x est une variable muette.
  -- Après 'intro x', x devient une variable concrète.

-- Notez qu'il y a seulement une différence de forme avec la version suivante,
-- dans laquelle on déclare une variable x quelconque
-- et l'énoncé concerne cette variable.
theorem exemple1bis (x : ℝ) :
    x ^ 2 ≥ 0 := by
  exact sq_nonneg x


-- EXERCICE 1
-- 1.a Montrer que pour tout réel x, exp(2 * x) = exp(x)^2.
-- Indication : utiliser 'Real.exp_add'.

theorem exercice1a :
    ∀ x : ℝ, Real.exp (2 * x) = (Real.exp x) ^ 2 := by
  intro x
  sorry

-- 1.b Montrer que, quels que soient les réels a et b,
-- on a a ^ 2 + 2 * b ^ 2 + 2 * a * b ≥ 0.
-- Astuce : reconnaître (a + b)^2 dans le terme de gauche.

-- Remarque : utilisez la forme de votre choix :
-- '∀ a : ℝ, ∀ b : ℝ' c'est comme '∀ a b : ℝ'.

theorem exercice1b :
    ∀ a : ℝ, ∀ b : ℝ, a ^ 2 + 2 * b ^ 2 + 2 * a * b ≥ 0 := by
  intro a
  intro b
  sorry

-- 1.c Montrer que pour tout entier n, si n est impair, alors n^2 est impair.
theorem exercice1c :
    ∀ n : ℤ, Odd n → Odd (n ^ 2) := by
  -- On introduit la variable n :
  intro n
  -- On introduit maintenant l'hypothèse "n impair" :
  intro hn
  sorry


-- COURS
-- L'utilisation d'un "pour tout" est assez simple,
-- il suffit de dire à quelle valeur on souhaite appliquer la phrase.

-- Exemple : supposons qu'on ait l'hypothèse :
--   h : ∀ x : ℝ, f x ≥ x
-- Alors, on récupère la proposition pour la valeur de notre choix :
--   h 3         -- f 3 ≥ 3
--   h 5         -- f 5 ≥ 5
--   h (a + 1)   -- f (a + 1) ≥ a + 1

-- Voici un exemple complet.
-- Notez ici l'utilisation d'un "pour tout" dans une hypothèse.


theorem exemple2 (a : ℤ)
    (h : ∀ x : ℤ, a * x ≥ 0) :
    a = 0 := by
  -- Pour x = 1, on obtient a ≥ 0 :
  have h1 : a * 1 ≥ 0 := h 1
  -- Pour x = -1, on obtient a ≤ 0 :
  have h2 : a * (-1) ≥ 0 := h (-1)
  -- Donc a = 0 :
  linarith


-- EXERCICE 2

-- 2.a
theorem exercice2a (f g : ℤ → ℤ)
    (h : ∀ x : ℤ, f (x ^ 3) ≥ (g (x)) ^ 2) :
    f (8) ≥ 0 := by
  sorry


-- 2.b
theorem execice2b (f : ℤ → ℤ)
    (h : ∀ x y : ℤ, f (x + y) = f (x) + f (y)) :
    f (0) = 0 := by
  sorry


-- EXERCICE 3
-- On mélange les "pour tout" en hypothèse et en conclusion
-- et le "il existe" implicite dans la divisibilité.

-- On va prouver :
-- Si a divise tous les produits de deux entiers consécutifs,
-- alors a divise tous les entiers de la forme 2 * m.

-- C'est un résultat qui peut sembler compliqué,
-- mais en fait, les maths sont assez simples.

-- Ici, réfléchissez sur une feuille à ce que peut valoir a,
-- en prenant des n très simples...


theorem exercice3 (a : ℤ)
    (h : ∀ n : ℤ, a ∣ n * (n + 1)) :
    ∀ m : ℤ, a ∣ 2 * m := by
  intro m
  sorry

-- C'est aussi un des dangers de Lean :
-- obtenir un résultat qui a l'air intéressant, voire difficile,
-- parce qu'il est médiocrement formulé,
-- alors que c'est mathématiquement trivial.

-- Option : sous la même hypothèse, donner un énoncé mathématique
-- beaucoup plus convaincant.


-- EXERCICE 4

-- Quand on a deux quantificateurs, il faut bien faire attention à leur ordre.
-- On peut changer l'ordre de deux quantificateurs, sauf dans un cas précis.

-- 4.a Trouvez ce cas !
-- 4.b (Optionnel.) Pour les autres cas, démontrez que l'interversion est valide
-- (plus difficile).


-- Rappel : l'un des "théorèmes" ci-dessous n'est pas démontrable, car il est FAUX !

-- Intervertir deux "pour tout"
-- Est-ce que
--   ∀ x ∈ ℝ, ∀ y ∈ ℝ, P(x, y)
-- implique
--   ∀ y ∈ ℝ, ∀ x ∈ ℝ, P(x, y) ?

theorem exercice4a (P : ℝ → ℝ → Prop)
    (h : ∀ x : ℝ, ∀ y : ℝ, P x y) :
    ∀ y : ℝ, ∀ x : ℝ, P x y := by
  sorry

-- Intervertir deux "il existe"
theorem exercice4b (P : ℝ → ℝ → Prop)
    (h : ∃ x : ℝ, ∃ y : ℝ, P x y) :
    ∃ y : ℝ, ∃ x : ℝ, P x y := by
  sorry

-- Intervertir "pour tout/il existe"
theorem exercice4c (P : ℝ → ℝ → Prop)
    (h : ∀ x : ℝ, ∃ y : ℝ, P x y) :
    ∃ y : ℝ, ∀ x : ℝ, P x y := by
  sorry

-- Intervertir "il existe/pour tout"
theorem exercice4d (P : ℝ → ℝ → Prop)
    (h : ∃ x : ℝ, ∀ y : ℝ, P x y) :
    ∀ y : ℝ, ∃ x : ℝ, P x y := by
  sorry
