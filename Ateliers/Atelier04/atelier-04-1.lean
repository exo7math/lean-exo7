import Mathlib

/-!
# Atelier 04 — Arithmétique I
## Partie 1 : Divisibilité & Il existe

[Vidéo du cours (a)](https://youtu.be/q--b-OfoKH0)
[Vidéo du cours (b)](https://youtu.be/Et27dAY1jcM)

Durée : 20 à 30 minutes
-/

-- COURS
-- "Il existe", de symbole ∃, s'obtient avec '\exists'.
-- L'assertion
--   ∃ x : E, P(x)
-- signifie qu'il existe un élément x de E tel que P(x) soit vérifiée.

-- Pour justifier une assertion avec un "il existe",
-- il faut fournir à Lean un *témoin* x qui vérifie la propriété.

-- Astuce : n'oubliez pas le 's' final dans '\exists' !

-- Voici la phrase "il existe un réel dont le carré vaut 4".
theorem exemple1a :
    (∃ x : ℝ, x ^ 2 = 4) := by
  -- Il n'y a qu'à prendre x = 2 !
  use 2
  norm_num

  -- Notez que vous n'avez pas à déclarer x comme une variable.
  -- x est ici une variable muette, introduite par le "il existe".

-- Voici le théorème :
-- "pour un entier n, on peut trouver un entier m strictement plus grand que n^2".
theorem exemple1b (n : ℤ) :
    (∃ m : ℤ, m > n ^ 2) := by
  use n ^ 2 + 1
  linarith

-- Voici l'énoncé de la densité de ℚ dans ℝ (mais pas la preuve !).
theorem exemple1c (a b : ℝ) (h : a < b) :
    ∃ q : ℚ, (q > a) ∧ (q < b) := by
  sorry

-- C'est un théorème mathématique fondamental, déjà présent dans Mathlib.
-- Vous pouvez remplacer 'sorry' par :
--   exact exists_rat_btwn h


-- EXERCICE 1

-- 1.a Montrer que x^2 - 4x + 3 s'annule sur ℝ.
-- Donner l'énoncé et sa preuve.

-- 1.b Pour ε > 0, trouver un élément strictement compris entre 0 et ε.
-- Le symbole 'ε' s'obtient avec '\e' ou '\epsilon'.
theorem exercice1b (ε : ℝ) (h : ε > 0) :
    ∃ x : ℝ, (x > 0) ∧ (x < ε) := by
  sorry

-- 1.c Prouver ce théorème qui introduit deux "il existe".
-- Donnez les témoins dans leur ordre d'apparition (de gauche à droite).
theorem exercice1c :
    ∃ x : ℤ, ∃ y : ℤ, x ^ 2 - y ^ 2 = 16 := by
  sorry

-- Remarque :
-- '∃ x : ℤ, ∃ y : ℤ, ...' s'écrit aussi '∃ x y : ℤ, ...'.


-- COURS
-- Dans ce chapitre, on s'intéresse à l'arithmétique.
-- "Entier" signifiera, selon le contexte, entier naturel (ℕ) ou entier relatif (ℤ).

-- Dans cette première fiche, on travaille avec les entiers relatifs (ℤ).

-- Pour a et b entiers, on dit que a divise b
-- s'il existe un entier q tel que b = a * q.

-- En Lean, on note 'a ∣ b'.
-- Le symbole "divise" s'obtient avec '\dvd'.

-- ATTENTION :
-- la barre verticale pour la valeur absolue |
-- (sur la touche '6' de votre clavier)
-- n'est **pas** le bon symbole : | et ∣ sont différents,
-- même si c'est quasiment invisible à l'œil nu.
-- C'est malheureux, mais c'est comme ça.

-- Voici la définition de la divisibilité et le théorème Lean 'dvd_def' correspondant :
--   a ∣ b ↔ ∃ q : ℤ, b = a * q : dvd_def

theorem exemple2 (n : ℤ) (h : n = 12) :
    6 ∣ n := by
  rw [dvd_def]
  rw [h]
  use 2
  norm_num

-- Remarques (à prouver en Lean si vous voulez) :
--   1 et -1 divisent n'importe quel entier n.
--   0 est divisible par n'importe quel entier n.


-- EXERCICE 2

-- 2.a Montrer que (a - b) divise a^3 - b^3.
-- Indication : a^3 - b^3 = (a - b)(...)
theorem exercice2a (a b : ℤ) :
    (a - b) ∣ (a ^ 3 - b ^ 3) := by
  sorry

-- 2.b
-- Énoncer et démontrer le "théorème" suivant :
-- il existe un entier n tel que n^2 + 1 soit divisible par 25.

-- Indication : faire
--   simp only [dvd_def]
-- au lieu de 'rw [dvd_def]',
-- car 'rw' ne sait pas toujours faire un remplacement sous un quantificateur.


-- COURS
-- Utiliser un "il existe"
-- Si vous avez comme hypothèse h : "il existe x tel que P(x)",
-- vous récupérez un témoin k et une hypothèse P(k) par :
--   obtain ⟨k, hk⟩ := h
-- Vous avez donc maintenant P(k) à disposition.

-- Si a est l'exponentielle d'un réel, alors a > 0.
theorem exemple3a (a : ℝ) (h : ∃ x : ℝ, Real.exp x = a) :
    a > 0 := by
  obtain ⟨x, hx⟩ := h
  rw [← hx]
  exact Real.exp_pos x

-- Si a divise b et a divise c, alors a divise b + c.
-- On utilise deux "il existe" (les deux divisibilités de l'énoncé)
-- et on en prouve un troisième (pour la conclusion).
theorem exemple3b (a b c : ℤ) (hb : a ∣ b) (hc : a ∣ c) :
    a ∣ b + c := by
  rw [dvd_def] at hb
  obtain ⟨k, hk⟩ := hb
  rw [dvd_def] at hc
  obtain ⟨l, hl⟩ := hc
  use k + l
  rw [hk, hl]
  rw [mul_add]

-- EXERCICE 3

-- 3.a
-- Pour a et b réels, s'il existe x tel que a = cos x et b = sin x,
-- alors a^2 + b^2 = 1.
-- Indication : un 'obtain' pour récupérer ce x,
-- puis un second 'obtain' pour récupérer les deux côtés du "et".
theorem exercice3a (a b : ℝ)
    (h : ∃ x : ℝ, (Real.cos x = a) ∧ (Real.sin x = b)) :
    a ^ 2 + b ^ 2 = 1 := by
  sorry

-- 3.b
-- Si une fonction f s'annule quelque part, alors la fonction
-- obtenue par le produit de f par g s'annule aussi.
theorem exercice3b (f g : ℝ → ℝ)
    (h : ∃ x : ℝ, f x = 0) :
    ∃ x : ℝ, f x * g x = 0 := by
  sorry

-- 3.c
-- Si a divise b ou a divise c, alors a divise b * c.
theorem exercice3c (a b c : ℤ) (h : (a ∣ b) ∨ (a ∣ c)) :
    a ∣ b * c := by
  sorry

-- COURS
-- Être pair/impair
-- Voici les définitions de pair et impair avec Lean :
--   n pair   : ∃ k : ℤ, n = k + k     -- 'Even n'
--   n impair : ∃ k : ℤ, n = 2 * k + 1 -- 'Odd n'

-- Par exemple :
#eval Even 4   -- renvoie 'true'
#eval Odd 8    -- renvoie 'false'

-- Si n est pair, alors n + 3 est impair.
theorem exemple4 (n : ℤ) :
    Even n → Odd (n + 3) := by
  -- Je suppose n pair :
  intro h
  -- Il existe donc l tel que n = l + l :
  rw [Even] at h
  obtain ⟨l, hl⟩ := h
  -- Je vais écrire n + 3 = 2 * (l + 1) + 1 :
  rw [Odd]
  use l + 1
  rw [hl]
  linarith

-- EXERCICE 4
-- Il y a plein de choses qui semblent évidentes mathématiquement,
-- mais qu'il faut pourtant expliquer à Lean.

-- Énoncer et démontrer qu'un entier est pair si et seulement s'il est divisible par 2.

-- C'est pour cela qu'il existe des centaines de théorèmes dans Lean/Mathlib.
-- Beaucoup ne sont que des réécritures assez élémentaires.


-- COURS
-- Pour certaines preuves, il faut distinguer plusieurs cas possibles,
-- par exemple x est nul ou pas, x positif ou pas, etc.

-- Autre exemple : soit n est pair, soit il est impair.
-- Pour cela, on utilise un théorème élémentaire de Lean
-- qui permet de distinguer les deux cas.

-- Ici 'Int.even_or_odd' affirme qu'un entier est soit pair, soit impair :
/-
  rcases Int.even_or_odd n with hpair | himpair
  · -- Ici hpair : Even n
    sorry
  · -- Ici himpair : Odd n
    sorry
-/


-- EXERCICE 5
-- Quel que soit l'entier n, le produit n * (n + 1) est pair.

-- Voici la structure de la preuve à compléter.
theorem exercice5 :
    ∀ n : ℤ, Even (n * (n + 1)) := by
  intro n
  rcases Int.even_or_odd n with h_pair | h_impair
  · -- 1er cas. Ici n est pair
    sorry
  · -- 2nd cas. Ici n est impair
    sorry

-- Remarque : 'norm_num' permettrait de raccourcir la preuve
-- en reconnaissant directement que certains entiers sont pairs ou impairs.
