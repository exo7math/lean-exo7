import Mathlib

/-!
# Correction 02 — Récurrence et sommes finies
## Partie 1 : Récurrence

[Vidéo de correction](https://youtu.be/0at9-DLSjO0)

Correction de `atelier-02-1.lean`.
-/

-- EXERCICE 1
-- Compléter la preuve du résultat par récurrence.

-- CORRECTION

theorem exercice1 (n : ℕ) :
    30 ^ n = 2 ^ n * 3 ^ n * 5 ^ n := by
  -- preuve par récurrence sur n
  induction n with
  -- cas n = 0
  | zero =>
    ring
  -- cas n + 1, en supposant ih : vrai au rang n
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    rw [ih]
    ring


-- EXERCICE 2
-- Montrer par récurrence exp(n x) = (exp x)^n
-- Indications :
--   exp(x) se note Real.exp x,
--   exp(a+b) = exp(a)*exp(b) est le théorème Real.exp_add
--   Vous pouvez utiliser exp(0) = 1 : Real.exp_zero
--   À la ligne après '| succ n ih =>', écrire 'push_cast'

-- CORRECTION

theorem exercice2 (x : ℝ) (n : ℕ) :
    Real.exp (n * x) = (Real.exp x) ^ n := by
  induction n with
  | zero =>
    norm_num
  | succ n ih =>
    push_cast
    have h : (n + 1) * x = n * x + x := by ring
    rw [h]
    rw [Real.exp_add]
    rw [ih]
    rw [pow_succ]
