import Mathlib

/-!
# Atelier 03 — Logique I
## Partie 5 : Démontrer une implication

[Vidéo du cours](https://youtu.be/EZvrh5daEvk)

Comment obtenir une implication et une équivalence.

Durée : 15 à 20 minutes
-/

-- COURS
-- Pour démontrer P → Q,
-- on suppose P Vrai et on doit alors justifier que Q est Vrai.
-- Avec Lean, lorsque le but est 'P → Q',
-- alors le mot-clé 'intro'
--   . ajoute l'hypothèse P
--   . change le but en Q


theorem exemple1 (a b : ℝ) :
    (a = 0) → (a * b = 0) := by
  intro h
  -- J'ai maintenant h : a = 0
  -- Le nouveau but est : a*b = 0 :
  rw [h]
  rw [zero_mul]

-- COURS
-- Noter que prouver l'implication 'P → Q' revient
-- au même que prouver 'Q' sous l'hypothèse 'h : P'
-- La démonstration va être la même,
-- seule la présentation change.

/-
-- Forme "Hypothèse-Conclusion"
theorem exemple (h : P) : Q := by
  ... preuve

-- Forme "Implication"
theorem exemple : P → Q := by
  intro h
  ... même preuve
-/


-- EXERCICE 1
-- Donner les preuves (faciles) de ces trois théorèmes.

theorem exercice1a (x y : ℝ) :
    (x = -y) → (|x| = |y|) := by
  sorry

theorem exercice1b (P Q : Prop) : P → (P ∨ Q) := by
  sorry

theorem exercice1c (n : ℕ) :
    ((n ≥ 2) ∧ (n ≤ 10)) → ((n ^ 2 ≥ 4) ∧ (n ^ 2 ≤ 100)) := by
  sorry

-- COURS
-- Par définition
-- P ↔ Q signifie (P → Q) et (Q → P)
-- Ainsi on démontre une équivalence en Lean
-- comme on montre un "et" logique
-- reliant deux implications

theorem exemple2 (x y : ℝ) :
    (y = 2 * x - 3) ↔ (6 * (x - 1) - 3 * y = 3) := by
  constructor
  -- Sens direct → (mp)
  · intro hmp
    rw [hmp]
    ring
  -- Sens réciproque ← (mpr)
  · intro hmpr
    linarith


-- EXERCICE 2
-- Démontrer l'équivalence suivante.
-- Indication :
--   exp(x) > 0 : Real.exp_pos

theorem exercice2a (x : ℝ) :
    (x * (Real.exp x) = 0) ↔ (x = 0) := by
  sorry

-- EXERCICE 3

-- Voici un théorème et sa preuve
-- Commenter l'énoncé, les blocs, chaque ligne
-- ainsi que les théorèmes utilisés

-- Vous devez écrire une ligne de commentaire par ligne de code,
-- afin que quelqu’un qui imprimerait le code
-- puisse le comprendre.


theorem exercice3 (x y : ℝ) :
    (|x - y| = 0) ↔ (x = y) := by
  constructor
  swap
  · intro h2
    rw [h2]
    norm_num
  · intro h1
    rw [← abs_zero] at h1
    have hor := abs_eq_abs.mp h1
    rcases hor with hor1 | hor2
    · rw [sub_eq_zero] at hor1
      exact hor1
    · rw [neg_zero, sub_eq_zero] at hor2
      exact hor2


-- EXERCICE 4
-- Optionnel : beaucoup plus théorique et assez long
-- Énoncer et démontrer cette équivalence :
--   ((P ∨ Q) → (P ∧ Q)) ↔ (P ↔ Q)
-- où P et Q sont deux assertions (P Q : Prop).

-- Demande d'avoir bien compris les implications, les équivalences, le "et" et le "ou"
