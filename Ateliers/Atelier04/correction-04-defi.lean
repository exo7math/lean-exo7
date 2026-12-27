import Mathlib

/-!
# Correction 04 — Arithmétique I
## Défi

Correction de `atelier-04-defi.lean`.
-/

-- EXERCICE 1
-- Théorème : si l'entier n est la somme de deux carrés,
-- alors 2*n l'est aussi.
-- Indication : si n = a^2 + b^2,
-- calculer (a+b)^2 + (a-b)^2.

-- CORRECTION

theorem exerice1 (n : ℤ)
    (h : ∃ a b : ℤ, n = a ^ 2 + b ^ 2) :
    ∃ c d : ℤ, 2 * n = c ^ 2 + d ^ 2 := by
  -- On récupère les témoins de l'hypothèse :
  obtain ⟨a, b, hab⟩ := h
  -- On propose les témoins pour la conclusion :
  use a + b, a - b
  rw [hab]
  ring


-- EXERCICE 2
-- On veut montrer que 3^2027 + 1 est pair.
-- Pour cela, énoncer et démontrer les résultats suivants.

-- 2.a Le produit de deux entiers impairs est impair.
-- Nommer le théorème 'impair_mul'.

-- CORRECTION

theorem impair_mul (a b : ℤ) (ha : Odd a) (hb : Odd b) :
    Odd (a * b) := by
  -- On récupère a = 2*k+1 et b = 2*l+1.
  rw [Odd] at ha
  obtain ⟨k, hk⟩ := ha
  rw [Odd] at hb
  obtain ⟨l, hl⟩ := hb
  -- On prouve le but.
  rw [Odd]
  use 2 * k * l + k + l
  rw [hk, hl]
  ring


-- 2.b Toute puissance à exposant naturel d'un entier impair est impaire.
-- Nommer le théorème 'impair_pow' et utiliser la question 2.a.

-- CORRECTION

theorem impair_pow (a : ℤ) (n : ℕ) (ha : Odd a) :
    Odd (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    norm_num
  | succ n hn =>
    rw [pow_succ]
    exact impair_mul (a ^ n) a hn ha


-- 2.c Un entier est impair si et seulement si son successeur est pair.
-- Nommer le théorème 'impair_pair'.

-- CORRECTION

theorem impair_pair (a : ℤ) :
    Odd a ↔ Even (a + 1) := by
  constructor
  · -- Preuve du sens direct
    -- On travaille sur l'hypothèse :
    intro h
    rw [Odd] at h
    obtain ⟨k, hk⟩ := h
    -- On travaille sur la conclusion :
    rw [Even]
    use k + 1
    rw [hk]
    ring
  · -- Preuve du sens réciproque
    -- On travaille sur l'hypothèse :
    intro h
    rw [Even] at h
    obtain ⟨k, hk⟩ := h
    -- On travaille sur la conclusion :
    rw [Odd]
    have hh : a = 2 * (k - 1) + 1 := by linarith
    use k - 1


-- 2.d En déduire que 3^n + 1 est pair pour n = 2027.
-- Donner l'énoncé et la preuve du théorème 'but'.

def n := 2027

-- CORRECTION

theorem but :
    Even ((3 : ℤ) ^ n + 1) := by
  rw [← impair_pair (3 ^ n)]
  have h3 : Odd (3 : ℤ) := by norm_num
  exact impair_pow 3 n h3


-- EXERCICE 3
-- ℝ est archimédien.

theorem archimedien :
    ∀ x : ℝ, ∃ n : ℕ, n > x := by
  intro x
  exact exists_nat_gt x

-- 3.a Traduire ce théorème par une phrase en français.

-- CORRECTION

-- Pour tout réel x, il existe un entier naturel n strictement supérieur à x.


-- 3.b En déduire que pour tout ε > 0, il existe un entier naturel n
-- tel que 0 < 1/n < ε. Donner l'énoncé et la preuve.

-- Remarque : c'est un cas très simplifié de la densité de ℚ dans ℝ
-- (ici juste autour de 0).

-- Aide : pour simplifier votre travail, vous pouvez démontrer
-- seulement la partie "1/n < ε" (mais ne prenez pas n = 0).

-- Les théorèmes utiles sont listés dans la fiche.

-- CORRECTION

-- Version simplifiée : juste "1/n < ε", sans choisir n = 0.
theorem exercice3 (ε : ℝ) (he : ε > 0) :
    ∃ n : ℕ, 1 / (n : ℝ) < ε := by
  have harchi := archimedien (1 / ε)
  obtain ⟨n, hn⟩ := harchi
  use n
  have h1 : 0 < 1 / ε := by positivity
  -- Comme n > 1 / ε, le choix de n est strictement positif.
  have h2 := one_div_lt_one_div_of_lt h1 hn
  rw [one_div_one_div] at h2
  exact h2

-- Version complète : 0 < 1/n < ε.
theorem exercice3full (ε : ℝ) (he : ε > 0) :
    ∃ n : ℕ, (0 < 1 / (n : ℝ) ∧ (1 / n < ε)) := by
  have harchi := archimedien (1 / ε)
  obtain ⟨n, hn⟩ := harchi
  use n
  constructor
  · -- 0 < 1 / n
    have h1 : 0 < 1 / ε := by positivity
    have h2 : (n : ℝ) > 0 := by linarith
    have h3 : (1 / (n : ℝ) > 0) := by positivity
    exact h3
  · -- 1 / n < ε
    have h1 : 0 < 1 / ε := by positivity
    have h2 := one_div_lt_one_div_of_lt h1 hn
    rw [one_div_one_div] at h2
    exact h2
