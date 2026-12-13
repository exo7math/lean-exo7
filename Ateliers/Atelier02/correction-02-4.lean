import Mathlib

/-!
# Correction 02 — Récurrence et sommes finies
## Partie 4 : Suites définies par récurrence

[Vidéo de correction](https://youtu.be/T0neGKHBM7Y)

Correction de `atelier-02-4.lean`.
-/

-- EXERCICE 1
-- Démontrer la formule directe de (v(n))^2 pour cette suite définie par récurrence.

def v : ℕ → ℝ
  | 0 => 1
  | n + 1 => - 2 * v n

-- Indication : vous pouvez (ou pas) utiliser 'neg_sq' :
--   (-x)^2 = x^2 : neg_sq x

-- CORRECTION

theorem exercice1 (n : ℕ) :
    (v n) ^ 2 = 4 ^ n := by
  induction n with
  | zero =>
    unfold v
    norm_num
  | succ n ih =>
    unfold v
    have hv : (- 2 * v n) ^ 2 = 4 * (v n) ^ 2 := by ring
    rw [hv]
    rw [ih]
    ring


-- EXERCICE 2
-- Suite géométrique de premier terme 1 et de raison q.

def g (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => q * g q n

-- Le n-ième terme de la suite g(q,n) s'obtient par 'g q n'.

-- CORRECTION

theorem exercice2 (q : ℝ) (n : ℕ) :
    g q n = q ^ n := by
  induction n with
  | zero =>
    unfold g
    norm_num
  | succ n ih =>
    unfold g
    rw [ih]
    ring


-- EXERCICE 3
-- Suite arithmétique de premier terme a0 et de raison r.
-- Compléter l'énoncé du théorème et donner la preuve.

def a (a0 r : ℝ) : ℕ → ℝ
  | 0 => a0
  | n + 1 => a a0 r n + r

-- Le n-ième terme de la suite s'obtient par 'a a0 r n'

-- CORRECTION

theorem exercice3 (a0 r : ℝ) (n : ℕ) :
    a a0 r n = (n : ℝ) * r + a0 := by
  induction n with
  | zero =>
    unfold a
    norm_num
  | succ n ih =>
    unfold a
    rw [ih]
    push_cast
    ring
