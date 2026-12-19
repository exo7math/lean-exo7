import Mathlib

/-!
# Correction 03 — Logique I
## Partie 2 : Inégalités

[Vidéo du cours](https://youtu.be/5xPTR3Nn77c)

Correction de `atelier-03-2.lean`.
-/

noncomputable def u : ℕ → ℝ
  | 0 => 0
  | n + 1 => 3 * Real.exp (u n) - 2


-- EXERCICE 1
-- 1.a Pour x = 22/7, décider si 113*x est plus grand ou plus petit que 355.
-- Culture générale :  22/7 et 355/113 sont de bonnes approximations de π

-- CORRECTION

theorem exercice1a (x : ℚ) (h : x = 22 / 7) :
    113 * x - 355 > 0 := by
  rw [h]
  norm_num

-- 1.b On suppose x > 4 et 1 < y < 2
-- Par quoi peut-on minorer x^2 - y^2 ?
-- Indications :
--  1 < y < 2 doit être séparé en deux inégalités.
-- utiliser 'have' pour obtenir des inégalités intermédiaires

theorem exercice1b (x y : ℝ) (hx : x > 4) (hy1 : 1 < y) (hy2 : y < 2) :
    x ^ 2 - y ^ 2 > 12 := by
  have h1 : x ^ 2 > 16 := by nlinarith
  have h2 : y ^ 2 < 4 := by nlinarith
  linarith

-- 1.c Aidez Lean en construisant des inégalités intermédiaires avec 'have'.

theorem exercice1c (x y z : ℝ) (h1 : x < y) (h2 : x ≥ 1) :
    x ^ 2 + y ^ 2 * (1 + Real.exp z) > 2 := by
  have hx : x ^ 2 ≥ 1 := by nlinarith
  have hy : y ^ 2 ≥ 1 := by nlinarith
  have hz : Real.exp z > 0 := by exact Real.exp_pos z
  nlinarith


-- EXERCICE 2
-- Prouver l'inégalité du théorème suivant
-- sans utiliser linarith, nlinarith, ni positivity.

-- CORRECTION

theorem exercice2 (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) :
    2 * a + 1 ≤ 2 * c + 1 := by
  have h3 : a ≤ c := by exact le_trans h1 h2
  have h4 : 0 ≤ 2 := by exact Nat.zero_le 2
  have h5 : 2 * a ≤ 2 * c := by exact mul_le_mul_of_nonneg_left h3 h4
  have h6 : 1 ≤ 1 := by exact le_refl 1
  have h7 : 2 * a + 1 ≤ 2 * c + 1 := by exact add_le_add h5 h6
  exact h7


-- EXERCICE 3
-- Énoncer et montrer que la suite suivante est croissante
-- Faire une démonstration par récurrence

-- CORRECTION

theorem exercice3 (n : ℕ) :
    u (n + 1) ≥ u n := by
  induction n with
  | zero =>
    unfold u
    unfold u
    norm_num
  | succ n ih =>
    unfold u
    have h1 := Real.exp_le_exp.mpr ih
    linarith
