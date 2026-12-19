import Mathlib

/-!
# Correction 03 — Logique I
## Défi

Correction de `atelier-03-defi.lean`.
-/


-- EXERCICE 1
-- 1.a
-- Parmi toutes les hypothèses suivantes,
-- une seule est utile pour démontrer que x ^ 2 ≤ 4.
-- Laquelle ?
-- h1 : (x ≥ 0) ∨ (x ≤ 2)
-- h2 : (x > 0) ∧ (x ≤ 1)
-- h3 : (x = 2) → (x ^ 2 = 4)
-- h4 : (x ^ 2 = 0) ↔ (x = 0)
-- Écrire l’énoncé avec la bonne hypothèse et donner la preuve.
-- La preuve peut se terminer par 'nlinarith'.

-- CORRECTION

-- On choisit h2.

theorem exercice1a (x : ℝ) (h2 : (x > 0) ∧ (x ≤ 1)) :
    x ^ 2 ≤ 4 := by
  nlinarith


-- 1.b
-- Parmi toutes les hypothèses suivantes, une seule est inutile.
-- Laquelle ?
-- Donner ensuite la preuve.

-- CORRECTION

-- L’hypothèse h3 : Q → P est inutile.

theorem exercice1b (P Q R : Prop)
    (h1 : P)
    (h2 : R ↔ Q)
    (h4 : P → Q) :
    R := by
  apply h2.mpr
  apply h4
  exact h1


-- 1.c
-- Parmi toutes les hypothèses suivantes,
-- ne garder que celles utiles.
-- Et terminer la preuve.

-- CORRECTION

-- Les hypothèses h3 et h4 suffisent.

theorem exercice1c (P Q R : Prop)
    (h3 : Q ∧ R)
    (h4 : R ↔ P) :
    P := by
  apply h4.mp
  exact h3.2


-- EXERCICE 2
-- Soient f : ℝ → ℝ et x réel.
-- Si f(-x) = f(x) et f(-x) = -f(x), montrer que f(x) = 0.
-- Autrement dit, si une fonction est paire et impaire alors c'est la fonction nulle.

-- CORRECTION

theorem exercice2 (f : ℝ → ℝ) (x : ℝ) :
    ((f (-x) = f x) ∧ (f (-x) = -f x)) → (f x = 0) := by
  intro h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  linarith


-- EXERCICE 3
-- Nous allons prouver que si la distance entre x et l est inférieure ou égale à r,
-- alors x appartient à l’intervalle [l - r, l + r].

-- Indication :
--   |x| ≤ a ↔ -a ≤ x ∧ x ≤ a : abs_le

-- CORRECTION

theorem exercice3 (x l r : ℝ) :
    (|x - l| ≤ r) → ((x ≥ l - r) ∧ (x ≤ l + r)) := by
  intro h
  have hh := abs_le.mp h
  obtain ⟨h1, h2⟩ := hh
  constructor
  · linarith
  · linarith


-- EXERCICE 4

def f (x : ℝ) : ℝ := x ^ 2

-- 4.a Montrer que f est croissante sur [0, +∞[.

-- CORRECTION

theorem exercice4a (x y : ℝ) :
    ((x ≥ 0) ∧ (x ≤ y)) → f x ≤ f y := by
  intro h
  unfold f
  nlinarith


def u (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => f (u a n)

-- 4.b
-- Si a = 0 ou a = 1, montrer par récurrence que la suite (u_n) est constante.

-- CORRECTION

theorem exercice4b (a : ℝ) (n : ℕ) :
    ((a = 0) ∨ (a = 1)) → (u a n = u a (n + 1)) := by
  intro h
  rcases h with h0 | h1
  -- Cas a = 0
  · induction n with
    | zero =>
      unfold u
      unfold u
      unfold f
      rw [h0]
      norm_num
    | succ n ih =>
      unfold u
      rw [ih]
  -- Cas a = 1 (c’est la même preuve)
  · induction n with
    | zero =>
      unfold u
      unfold u
      unfold f
      rw [h1]
      norm_num
    | succ n ih =>
      unfold u
      rw [ih]


-- 4.c
-- Montrer que si 0 < a < 1 alors la suite est décroissante au sens large.
-- Donner un énoncé et sa preuve par récurrence.
-- Vous pouvez utiliser la question 4.a.

-- CORRECTION

theorem exercice4c (a : ℝ) (n : ℕ) :
    ((0 < a) ∧ (a < 1)) → (u a (n + 1) ≤ u a n) := by
  intro ha
  obtain ⟨ha0, ha1⟩ := ha
  induction n with
  | zero =>
    unfold u
    unfold u
    unfold f
    nlinarith
  | succ n ih =>
    -- On écrit les termes à l’aide de la définition de u.
    unfold u
    apply exercice4a
    constructor
    · unfold u
      unfold f
      nlinarith
    · exact ih


-- Pour info : si a > 1, alors la suite (u_n) est croissante.
