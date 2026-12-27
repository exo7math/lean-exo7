import Mathlib

/-!
# Correction 04 — Arithmétique I
## Partie 1 : Divisibilité & Il existe

[Vidéo du cours (a)](https://youtu.be/q--b-OfoKH0)
[Vidéo du cours (b)](https://youtu.be/Et27dAY1jcM)

Correction de `atelier-04-1.lean`.
-/

-- Exemple 1.c
theorem exemple1c (a b : ℝ) (h : a < b) :
    (∃ q : ℚ, (q > a) ∧ (q < b)) := by
  exact exists_rat_btwn h


-- EXERCICE 1

-- 1.a Montrer que x^2 - 4x + 3 s'annule sur ℝ.
-- Donner l'énoncé et sa preuve.

-- CORRECTION
theorem exercice1a :
    ∃ x : ℝ, x ^ 2 - 4 * x + 3 = 0 := by
  use 1 -- ou 'use 3'
  norm_num

-- 1.b Pour ε > 0, trouver un élément strictement compris entre 0 et ε.
-- Le symbole 'ε' s'obtient avec '\e' ou '\epsilon'.

-- CORRECTION
theorem exercice1b (ε : ℝ) (h : ε > 0) :
    ∃ x : ℝ, (x > 0) ∧ (x < ε) := by
  -- Il suffit de prendre ε / 2.
  use ε / 2
  constructor
  · linarith
  · linarith

-- 1.c Prouver ce théorème qui introduit deux "il existe".
-- Donnez les témoins dans leur ordre d'apparition (de gauche à droite).

-- CORRECTION
theorem exercice1c :
    ∃ x : ℤ, ∃ y : ℤ, x ^ 2 - y ^ 2 = 16 := by
  use 5
  use 3
  norm_num

-- Remarque : '∃ x : ℤ, ∃ y : ℤ, ...' s'écrit aussi '∃ x y : ℤ, ...'.


-- Remarques (à prouver en Lean si vous voulez) :
--   1 et -1 divisent n'importe quel entier n.
--   0 est divisible par n'importe quel entier n.

-- CORRECTION
example (n : ℤ) : (1 : ℤ) ∣ n := by
  rw [dvd_def]
  use n
  ring

example (n : ℤ) : (-1 : ℤ) ∣ n := by
  rw [dvd_def]
  use -n
  ring

example (n : ℤ) : n ∣ 0 := by
  rw [dvd_def]
  use 0
  ring


-- EXERCICE 2

-- 2.a Montrer que (a - b) divise a^3 - b^3.
-- Indication : a^3 - b^3 = (a - b)(...)

-- CORRECTION
theorem exercice2a (a b : ℤ) :
    (a - b) ∣ (a ^ 3 - b ^ 3) := by
  rw [dvd_def]
  have hh : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [hh]
  use a ^ 2 + a * b + b ^ 2

-- 2.b
-- Énoncer et démontrer le "théorème" suivant :
-- il existe un entier n tel que n^2 + 1 soit divisible par 25.

-- Indication : faire
--   simp only [dvd_def]
-- au lieu de 'rw [dvd_def]',
-- car 'rw' ne sait pas toujours faire un remplacement sous un quantificateur.

-- CORRECTION
theorem exercice2b :
    ∃ n : ℤ, (25 ∣ n ^ 2 + 1) := by
  simp only [dvd_def]
  use 7 -- on prend n = 7 car 7^2 + 1 = 50
  use 2 -- c'est le facteur 2 de 50 = 25 * 2
  norm_num


-- EXERCICE 3

-- 3.a
-- Pour a et b réels, s'il existe x tel que a = cos x et b = sin x,
-- alors a^2 + b^2 = 1.
-- Indication : un 'obtain' pour récupérer ce x,
-- puis un second 'obtain' pour récupérer les deux côtés du "et".

-- CORRECTION
theorem exercice3a (a b : ℝ)
    (h : ∃ x : ℝ, (Real.cos x = a) ∧ (Real.sin x = b)) :
    a ^ 2 + b ^ 2 = 1 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨ha, hb⟩ := hx
  rw [← ha, ← hb]
  rw [Real.cos_sq_add_sin_sq]

-- 3.b
-- Si une fonction f s'annule quelque part, alors la fonction
-- obtenue par le produit de f par g s'annule aussi.

-- CORRECTION
theorem exercice3b (f g : ℝ → ℝ)
    (h : ∃ x : ℝ, f x = 0) :
    ∃ x : ℝ, f x * g x = 0 := by
  -- On va noter a un réel où f s'annule.
  obtain ⟨a, ha⟩ := h
  -- On a maintenant une nouvelle hypothèse f(a) = 0.
  use a
  rw [ha, zero_mul]

-- 3.c
-- Si a divise b ou a divise c, alors a divise b * c.

-- CORRECTION
theorem exercice3c (a b c : ℤ) (h : (a ∣ b) ∨ (a ∣ c)) :
    a ∣ b * c := by
  rw [dvd_def]
  rcases h with hb | hc
  · -- 1er cas : a ∣ b
    rw [dvd_def] at hb
    obtain ⟨k, hk⟩ := hb
    use k * c
    rw [hk, mul_assoc]
  · -- 2nd cas : a ∣ c
    rw [dvd_def] at hc
    obtain ⟨k, hk⟩ := hc
    use k * b
    rw [hk, mul_comm, mul_assoc]


-- EXERCICE 4
-- Énoncer et démontrer qu'un entier est pair si et seulement s'il est divisible par 2.

-- CORRECTION
theorem exercice4 (n : ℤ) :
    (Even n) ↔ (2 ∣ n) := by
  constructor
  · -- Implication directe
    intro h
    rw [Even] at h
    obtain ⟨k, hk⟩ := h
    use k
    rw [hk]
    linarith
  · -- Implication réciproque
    intro h
    rw [dvd_def] at h
    obtain ⟨k, hk⟩ := h
    rw [Even]
    use k
    rw [hk]
    linarith


-- EXERCICE 5
-- Quel que soit l'entier n, le produit n * (n + 1) est pair.
-- Voici la structure de la preuve à compléter.

-- CORRECTION
theorem exercice5 :
    ∀ n : ℤ, Even (n * (n + 1)) := by
  intro n
  rcases Int.even_or_odd n with hpair | himpair
  · -- Ici hpair : Even n : n est pair
    -- n = k + k :
    rw [Even] at hpair
    obtain ⟨k, hk⟩ := hpair
    -- Montrer n * (n + 1) pair
    rw [hk]
    rw [add_mul]
    rw [Even]
    use k * (k + k + 1)
  · -- Ici himpair : Odd n : n est impair
    -- n = 2 * k + 1 :
    rw [Odd] at himpair
    obtain ⟨k, hk⟩ := himpair
    -- Montrer n * (n + 1) pair
    rw [hk]
    have hkk : 2 * k + 1 + 1 = (k + 1) + (k + 1) := by
      ring
    rw [hkk]
    rw [mul_add]
    rw [Even]
    use (2 * k + 1) * (k + 1)
