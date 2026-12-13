import Mathlib

/-!
# Correction 02 — Récurrence et sommes finies
## Partie 3 : Appliquer des fonctions

[Vidéo de correction](https://youtu.be/OGTH83_dVbM)

Correction de `atelier-02-3.lean`.
-/

-- EXERCICE 1
-- Rédiger la preuve en utilisant la fonction F.

-- CORRECTION

theorem exercice1 (a b : ℝ) (h : a ^ 2 = 2 * b) :
    a ^ 4 = 4 * b ^ 2 := by
  let F (x : ℝ) : ℝ := x ^ 2
  have hf := congrArg F h
  unfold F at hf
  ring_nf at hf
  rw [mul_comm] at hf
  exact hf


-- EXERCICE 2
-- Énoncer et démontrer le théorème :
--   si exp(x) = exp(y) alors x = y.
-- On rappelle ln(exp(x)) = x : Real.log_exp x

-- CORRECTION

theorem exercice2 (x y : ℝ) (h : Real.exp x = Real.exp y) :
    x = y := by
  have hf := congrArg Real.log h
  rw [Real.log_exp, Real.log_exp] at hf
  exact hf


-- EXERCICE 3
-- Démontrer par récurrence sur n le théorème suivant.
-- Dans l'hérédité, appliquer la fonction f(t) = 2t^2-1 à ih
-- inspirée du lemme :
--   cos(2*t) = 2*cos(t)^2 - 1 : Real.cos_two_mul

-- CORRECTION

theorem exercice3 (x : ℝ) (h : Real.cos x = 1) (n : ℕ) :
    Real.cos ((2 : ℝ) ^ n * x) = 1 := by
  induction n with
  | zero =>
    norm_num
    rw [h]
  | succ n ih =>
    let f (t : ℝ) : ℝ := 2 * t ^ 2 - 1
    have h1 := congrArg f ih
    unfold f at h1
    rw [← Real.cos_two_mul] at h1
    ring_nf at h1
    ring_nf
    exact h1
