import Mathlib

/-!
# Correction 03 — Logique I
## Partie 5 : Démontrer une implication

[Vidéo du cours](https://youtu.be/EZvrh5daEvk)

Correction de `atelier-03-5.lean`.
-/


-- EXERCICE 1
-- Donner les preuves (faciles) de ces trois théorèmes.

-- CORRECTION

theorem exercice1a (x y : ℝ) :
    (x = -y) → (|x| = |y|) := by
  intro h
  rw [h]
  norm_num

theorem exercice1b (P Q : Prop) : P → (P ∨ Q) := by
  intro hP
  -- Hypothèse : hP : P
  -- But : P ∨ Q
  left
  -- But : P
  exact hP

theorem exercice1c (n : ℕ) :
    ((n ≥ 2) ∧ (n ≤ 10)) → ((n ^ 2 ≥ 4) ∧ (n ^ 2 ≤ 100)) := by
  intro h
  obtain ⟨h1, h2⟩ := h
  constructor
  · nlinarith
  · nlinarith


-- EXERCICE 2
-- Démontrer l'équivalence suivante.
-- Indication :
--   exp(x) > 0 : Real.exp_pos

-- CORRECTION

theorem exercice2a (x : ℝ) :
    (x * (Real.exp x) = 0) ↔ (x = 0) := by
  constructor
  -- Sens direct →
  · intro h1
    have hexp : Real.exp x > 0 := Real.exp_pos x
    nlinarith
  -- Sens réciproque ←
  · intro h2
    rw [h2]
    rw [zero_mul]


-- EXERCICE 3
-- Commenter l’énoncé, les blocs, chaque ligne et les théorèmes utilisés.

-- CORRECTION

-- Pour x et y réels on va montrer :
--  (|x - y| = 0) ↔ (x = y)
-- Autrement dit la distance entre x et y est nulle
-- ssi x = y.
-- On remarque tout de suite que le sens réciproque est évident.
-- C'est bien le sens direct qui est intéressant.

-- Voici les théorèmes qu'on va utiliser :
--   |0| = 0 : abs_zero
--   |x| = |y| ↔ (x = y) ∨ (x = -y) : abs_eq_abs
--   a - b = 0 ↔ a = b : sub_eq_zero
--   -0 = 0 : neg_zero

theorem exercice3 (x y : ℝ) :
    (|x - y| = 0) ↔ (x = y) := by
  -- preuve par double implication :
  constructor
  -- on commence par le sens réciproque car plus facile :
  swap
  -- Sens réciproque ←
  · -- On suppose x = y :
    intro h2
    -- On remplace x par y dans |x - y| = 0 :
    rw [h2]
    -- On obtient |y - y| = 0, que Lean valide :
    norm_num
  -- Sens direct →
  · -- On suppose |x - y| = 0 :
    intro h1
    -- On transforme l’hypothèse h1 en |x - y| = |0| :
    rw [← abs_zero] at h1
    -- On applique le théorème sur l’égalité de deux valeurs absolues :
    have hor := abs_eq_abs.mp h1
    -- On obtient x - y = 0 ou x - y = -0 :
    rcases hor with hor1 | hor2
    · -- 1er cas du "ou" : x - y = 0
      -- devient x = y :
      rw [sub_eq_zero] at hor1
      exact hor1
    · -- 2nd cas du "ou" : x - y = -0
      -- devient aussi x = y :
      rw [neg_zero, sub_eq_zero] at hor2
      exact hor2


-- EXERCICE 4
-- Optionnel : beaucoup plus théorique et assez long
-- Énoncer et démontrer cette équivalence :
--   ((P ∨ Q) → (P ∧ Q)) ↔ (P ↔ Q)
-- où P et Q sont deux assertions (P Q : Prop).

-- Demande d'avoir bien compris les implications, les équivalences, le "et" et le "ou"

-- CORRECTION

theorem exercice4 (P Q : Prop) :
    ((P ∨ Q) → (P ∧ Q)) ↔ (P ↔ Q) := by
  constructor -- pour prouver l'équivalence centrale
  -- A. Sens direct →
  · intro h1
    constructor -- pour prouver l'équivalence P ↔ Q
    -- on prouve P → Q
    · intro hP
      have hor : P ∨ Q := by
        left
        exact hP
      have hand : P ∧ Q := by
        apply h1
        exact hor
      obtain ⟨hPP, hQQ⟩ := hand
      exact hQQ
    -- puis on prouve Q → P
    · intro hQ
      have hor : P ∨ Q := by
        right
        exact hQ
      have hand : P ∧ Q := by
        apply h1
        exact hor
      obtain ⟨hPP, hQQ⟩ := hand
      exact hPP
  -- B. Sens réciproque ←
  · intro h2
    intro hor
    rcases hor with hP | hQ
    · -- 1er cas, on a P
      -- on doit montrer P ∧ Q
      constructor
      -- on a directement P
      · exact hP
      -- on a P et P → Q, donc Q
      · apply h2.mp
        exact hP
    · -- 2nd cas, on a  Q
      -- on doit montrer P ∧ Q
      constructor
      -- On a Q et Q → P, donc P
      · apply h2.mpr
        exact hQ
      -- On a directement Q
      · exact hQ
