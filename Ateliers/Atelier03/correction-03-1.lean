import Mathlib

/-!
# Correction 03 — Logique I
## Partie 1 : Utiliser une implication

[Vidéo du cours](https://youtu.be/dHg_5DO4jvQ)

Correction de `atelier-03-1.lean`.
-/

-- Croissance de l’exponentielle admise dans la fiche.
theorem exp_croissante (x y : ℝ) :
    (x < y) → (Real.exp x < Real.exp y) := by
  exact Real.exp_lt_exp.mpr


-- EXERCICE 1
-- Soient n et m deux entiers naturels, on sait :
--   n < m → n+1 < m+1 : Nat.succ_lt_succ
-- 1.a On suppose n < m, montrer n+1 < m+1
-- 1.b Puis montrer n+2 < m+2

-- CORRECTION

theorem exercice1a (n m : ℕ) (h : n < m) :
    n + 1 < m + 1 := by
  apply Nat.succ_lt_succ
  exact h

theorem exercice1b (n m : ℕ) (h : n < m) :
    n + 2 < m + 2 := by
  -- Soit on recommence tout
  -- have h1 : n + 1 < m + 1 := by
  --   apply Nat.succ_lt_succ
  --   exact h
  -- Soit on utilise la question 1.a
  have h1 : n + 1 < m + 1 := by
    exact exercice1a n m h
  -- Ensuite on ajoute de nouveau 1
  have h2 : (n + 1) + 1 < (m + 1) + 1 := by
    apply Nat.succ_lt_succ
    exact h1
  rw [add_assoc, add_assoc] at h2
  exact h2


-- EXERCICE 2
-- Terminer la preuve en utilisant la croissance de l’exponentielle.
-- Rappel : exp(0) = 1 : Real.exp_zero

-- CORRECTION

theorem exercice2 (x : ℝ) (hx : 0 < x) :
    1 < Real.exp x := by
  have h0 : Real.exp 0 < Real.exp x := by
    apply exp_croissante 0 x
    exact hx
  rw [Real.exp_zero] at h0
  exact h0


-- EXERCICE 3
-- Un peu théorique, mais trois lignes suffisent !

-- CORRECTION

theorem exercice3 (P Q R : Prop) (hP : P) (hPQ : P → Q) (hQR : Q → R) :
    R := by
  apply hQR
  apply hPQ
  exact hP


-- EXERCICE 4
-- Voici deux équivalences
--   0 ≤ b - a ↔ a ≤ b : sub_nonneg
--   Real.exp a ≤ Real.exp b ↔ a ≤ b : Real.exp_le_exp


-- Montrer le résultat suivant
-- en utilisant la bonne implication issue de
-- chacune des équivalences

-- CORRECTION

theorem exercice4 (x y : ℝ) (h : 0 ≤ y - x) :
    Real.exp x ≤ Real.exp y := by
  have hxy : x ≤ y := by
    apply sub_nonneg.mp
    exact h
  apply Real.exp_le_exp.mpr
  exact hxy


-- EXERCICE 5
-- Voici une équivalence facile
--   x^2 = 0 ↔ x = 0 : sq_eq_zero_iff
-- Utilisez-la pour prouver le théorème suivant

-- CORRECTION

theorem exercice5 (P Q : Prop) (a b : ℝ)
    (h1 : P ↔ Q) (h2 : Q) (h3 : P → (a + b) ^ 2 = 0) :
    a + b = 0 := by
  have h4 : (a + b) ^ 2 = 0 := by
    apply h3
    apply h1.mpr
    exact h2
  apply sq_eq_zero_iff.mp
  exact h4
