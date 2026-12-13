import Mathlib

/-!
# Correction 02 — Récurrence et sommes finies
## Partie 5 : Calculs de sommes

[Vidéo de correction](https://youtu.be/rqGLMlWQDGY)

Correction de `atelier-02-5.lean`.
-/


-- EXERCICE 1
-- 1.a Calculer 1 + 2 + 3 + ... + 10
-- 1.b Calculer 1 - 2 ^ 2 + 3 ^ 2 - 4 ^ 2 ... - 10 ^ 2

-- CORRECTION

#eval (∑ k ∈ Finset.range 11, k)

theorem exercice1a :
    (∑ k ∈ Finset.range 11, k) = 55 := by
  norm_num

#eval ( ∑ k ∈ Finset.range 11, ((- 1) ^ (k + 1) * k ^ 2 : ℤ) )

theorem exercice1b :
    (∑ k ∈ Finset.range 11, ((- 1) ^ (k + 1) * k ^ 2) : ℤ) = -55 := by
  norm_num


-- EXERCICE 2
-- On souhaite montrer 1 + 2 + ... + n = n(n+1)/2.
-- Pour éviter la division, on préfère multiplier cette identité par 2.
-- Montrer par récurrence le théorème suivant :
--   2 * (0 + 1 + ... + n) = n * (n + 1)

-- CORRECTION

theorem exercice2 (n : ℕ) :
    2 * (∑ k ∈ Finset.range (n+1), k) = n * (n + 1) := by
  induction n with
  | zero =>
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [mul_add]
    rw [ih]
    ring_nf


-- EXERCICE 3
-- Énoncer et démontrer la formule correspondant à la valeur de la somme d'une suite géométrique :
--   1 + q + ... + q^n
-- Indication : énoncer et démontrer une formule sans quotient !

-- CORRECTION

theorem exercice3 (q : ℝ) (n : ℕ) :
    (1 - q) * (∑ k ∈ Finset.range (n + 1), (q ^ k)) = 1 - q ^ (n + 1) := by
  induction n with
  | zero =>
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [mul_add]
    rw [ih]
    ring
