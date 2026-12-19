import Mathlib

/-!
# Atelier 03 — Logique I
## Défi

Durée : 30 à 40 minutes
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


-- 1.b
-- Parmi toutes les hypothèses suivantes, une seule est inutile.
-- Laquelle ?
-- Donner ensuite la preuve.

theorem exercice1b (P Q R : Prop)
    (h1 : P)
    (h2 : R ↔ Q)
    (h3 : Q → P)
    (h4 : P → Q) :
    R := by
  sorry


-- 1.c
-- Parmi toutes les hypothèses suivantes,
-- ne garder que celles utiles.
-- Et terminer la preuve.

theorem exercice1c (P Q R : Prop)
    (h1 : Q)
    (h2 : P ∨ Q)
    (h3 : Q ∧ R)
    (h4 : R ↔ P)
    (h5 : P → Q) :
    P := by
  sorry


-- EXERCICE 2
-- Soient f : ℝ → ℝ et x réel.
-- Si f(-x) = f(x) et f(-x) = -f(x), montrer que f(x) = 0.
-- Autrement dit, si une fonction est paire et impaire alors c'est la fonction nulle.

theorem exercice2 (f : ℝ → ℝ) (x : ℝ) :
    ((f (-x) = f x) ∧ (f (-x) = -f x)) → (f x = 0) := by
  sorry


-- EXERCICE 3
-- Nous allons prouver que si la distance entre x et l est inférieure ou égale à r,
-- alors x appartient à l’intervalle [l - r, l + r].

-- Indication :
--   |x| ≤ a ↔ -a ≤ x ∧ x ≤ a : abs_le

theorem exercice3 (x l r : ℝ) :
    (|x - l| ≤ r) → ((x ≥ l - r) ∧ (x ≤ l + r)) := by
  sorry


-- EXERCICE 4

def f (x : ℝ) : ℝ := x ^ 2

-- 4.a Montrer que f est croissante sur [0, +∞[.

theorem exercice4a (x y : ℝ) :
    ((x ≥ 0) ∧ (x ≤ y)) → f x ≤ f y := by
  sorry


def u (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => f (u a n)

-- 4.b
-- Si a = 0 ou a = 1, montrer par récurrence que la suite (u_n) est constante.

theorem exercice4b (a : ℝ) (n : ℕ) :
    ((a = 0) ∨ (a = 1)) → (u a n = u a (n + 1)) := by
  sorry


-- 4.c
-- Montrer que si 0 < a < 1 alors la suite est décroissante au sens large.
-- Donner un énoncé et sa preuve par récurrence.
-- Vous pouvez utiliser la question 4.a.


-- Pour info : si a > 1, alors la suite (u_n) est croissante.
