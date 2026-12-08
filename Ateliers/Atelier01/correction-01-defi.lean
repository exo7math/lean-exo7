import Mathlib

/-!
# Correction 01 — Calculs et identités
## Défi : Exponentielle et logarithme

Correction de `atelier-01-defi.lean`.
-/

noncomputable def e : ℝ := Real.exp 1

-- EXERCICE 1
-- 1.a Définir la fonction f en Lean.
-- 1.b Calculer f(0), ln(e) et ln(f(3)) avec Lean.
-- 1.c Vérifier que f(x+1) = exp(x^2+2*x+1).

-- CORRECTION

noncomputable def f (x : ℝ) : ℝ := Real.exp (x ^ 2)

theorem exercice1b1 :
    f 0 = 1 := by
  unfold f
  norm_num

theorem exercice1b2 :
    Real.log e = 1 := by
  unfold e
  rw [Real.log_exp]

theorem exercice1b3 :
    Real.log (f 3) = 9 := by
  unfold f
  rw [Real.log_exp]
  norm_num

theorem exercice1c (x : ℝ) :
    f (x + 1) = Real.exp (x ^ 2 + 2 * x + 1) := by
  unfold f
  ring_nf


-- EXERCICE 2
-- 2.a Montrer que f est une fonction paire.
-- 2.b Calculer ln(f(x)).
-- 2.c En déduire que ln(f(x+y)) - ln(f(x-y)) = 4xy.

-- CORRECTION

theorem exercice2a (x : ℝ) :
    f x = f (-x) := by
  unfold f
  ring_nf

theorem exercice2b (x : ℝ) :
    Real.log (f x) = x ^ 2 := by
  unfold f
  rw [Real.log_exp]

theorem exercice2c (x y : ℝ) :
    Real.log (f (x + y)) - Real.log (f (x - y)) = 4 * x * y := by
  rw [exercice2b, exercice2b]
  ring


-- EXERCICE 3
-- 3.a Montrer que exp(2x) = (exp(x))^2.
-- 3.b En déduire la valeur de ln(exp(x)^2).

-- CORRECTION

theorem exercice3a (x : ℝ) :
    Real.exp (2 * x) = (Real.exp x) ^ 2 := by
  have h : 2 * x = x + x := by ring
  rw [h]
  rw [Real.exp_add]
  ring

theorem exercice3b (x : ℝ) :
    Real.log ((Real.exp x) ^ 2) = 2 * x := by
  rw [← exercice3a]
  rw [Real.log_exp]


-- EXERCICE 4
-- Montrer que f(x+y)f(x-y) = (f(x)f(y))^2.

-- CORRECTION

theorem exercice4 (x y : ℝ) :
    f (x + y) * f (x - y) = (f x * f y) ^ 2 := by
  unfold f
  rw [← Real.exp_add, ← Real.exp_add]
  rw [← exercice3a]
  ring_nf
