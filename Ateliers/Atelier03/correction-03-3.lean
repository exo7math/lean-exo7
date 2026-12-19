import Mathlib

/-!
# Correction 03 — Logique I
## Partie 3 : Le "et" logique

[Vidéo du cours](https://youtu.be/OnvIeNqJ11Q)

Correction de `atelier-03-3.lean`.
-/


-- EXERCICE 1
-- 1.a Récupérer les deux côtés du "et" et terminer la preuve.

-- CORRECTION

theorem exercice1a (x y : ℝ) (h : (x ^ 2 + y ^ 2 = 25) ∧ (x ^ 2 = 16)) :
    y ^ 2 = 9 := by
  obtain ⟨hP, hQ⟩ := h
  rw [hQ] at hP
  linarith [hP]

-- 1.b
-- Utiliser cette équivalence concernant la valeur absolue,
-- afin de prouver le théorème :
--  |x| ≤ a ↔ -a ≤ x ∧ x ≤ a : abs_le

theorem exercice1b (x : ℝ) (h : |x - 2| ≤ 1) :
    x ≥ 0 := by
  have hand : -1 ≤ x - 2 ∧ x - 2 ≤ 1 := by
    apply abs_le.mp
    exact h
  -- Version courte
  -- have hand := abs_le.mp h
  obtain ⟨h1, h2⟩ := hand
  linarith [h1]

-- 1.c
-- Saurez-vous donner la preuve pour cette question plus théorique ?
-- Indication : 'obtain' permet de récupérer toutes les hypothèses
-- même quand il y a plusieurs "et"

theorem exercice1c (P Q R S : Prop) (h : P ∧ (P → (Q ∧ R)) ∧ (R ↔ S)) :
    S := by
  obtain ⟨h1, h2, h3⟩ := h
  apply h3.mp
  have hR : Q ∧ R := by
    apply h2
    exact h1
  exact hR.2


-- EXERCICE 2
-- 2.a Prouver le théorème suivant.
-- Commencer par séparer la preuve en deux avec 'constructor'

-- CORRECTION

theorem exercice2a (x y : ℝ) (h : y = (x - 1) ^ 2 + 2) :
    (y = x ^ 2 - 2 * x + 3) ∧ (y ≥ 2) := by
  constructor
  · rw [h]
    ring
  · have hcarre : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
    rw [h]
    linarith

-- 2.b Voici un "et" à prouver.
-- Pour un côté c'est une simple substitution,
-- pour l'autre utiliser une implication

theorem exercice2b (x : ℝ) (f g : ℝ → ℝ)
    (hx : x = 2)
    (h1 : x ≥ 1 → f x = 0)
    (h2 : g x = x ^ 2 - 4) :
    (f x = 0) ∧ (g x = 0) := by
  constructor
  · -- Utiliser une implication
    apply h1
    rw [hx]
    norm_num
  · -- Utiliser une égalité
    rw [h2, hx]
    norm_num

-- 2.c Soit x réel tel que -3 ≤ x ≤ 2.
-- Énoncer et démontrer un encadrement pour |x-1|.

theorem exercice2c (x : ℝ) (h1 : -3 ≤ x) (h2 : x ≤ 2) :
    |x - 1| ≤ 4 := by
  apply abs_le.mpr
  constructor
  · linarith
  · linarith


-- EXERCICE 3
-- Reconstituer le théorème dont les lignes ont été mélangées.

-- CORRECTION

theorem exercice3 (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) :
    (x = 0) ∧ (y = 0) := by
  constructor
  · have hx : x ^ 2 = 0 := by
      linarith [sq_nonneg x, sq_nonneg y]
    exact sq_eq_zero_iff.mp hx
  · have hy : y ^ 2 = 0 := by
      linarith [sq_nonneg x, sq_nonneg y]
    exact sq_eq_zero_iff.mp hy
