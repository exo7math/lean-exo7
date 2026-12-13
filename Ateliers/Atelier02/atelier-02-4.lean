import Mathlib

/-!
# Atelier 02 — Récurrence et sommes finies
## Partie 4 : Suites définies par récurrence

[Vidéo du cours](https://youtu.be/9oUAyKuDMBQ)

Étudier des suites définies par récurrence.

Durée : 10 à 15 minutes
-/

-- COURS
-- On définit une suite par récurrence en donnant :
--   son premier terme u(0)
--   et une relation de récurrence qui définit u(n+1) en fonction de u(n)

def u : ℕ → ℝ
  | 0 => 1
  | n + 1 => u (n) + 2 * n + 1

-- Noter qu'une suite c'est comme une fonction de ℕ dans ℝ.
-- À 0 on associe u(0), à 1 on associe u(1), ...

-- On va ici trouver une formule directe pour calculer u (n) :
--   u(n) = n^2 + 1

-- Pour développer la définition, on écrit 'unfold u' ou 'rw [u]'.
-- En sens inverse, 'rw [← u]' peut par exemple remplacer 1 par u 0.

theorem exemple1 (n : ℕ) :
    u (n) = n ^ 2 + 1 := by
  induction n with
  | zero =>
    unfold u -- on remplace u(0) par sa définition
    norm_num
  | succ n ih =>
    unfold u  -- on remplace u(n+1) par sa définition
    rw [ih]
    push_cast
    ring


-- EXERCICE 1
-- Démontrer la formule directe de (v(n))^2 pour cette suite définie par récurrence.

def v : ℕ → ℝ
  | 0 => 1
  | n + 1 => - 2 * v n

-- Indication : vous pouvez (ou pas) utiliser 'neg_sq' :
--   (-x)^2 = x^2 : neg_sq x

theorem exercice1 (n : ℕ) :
    (v n) ^ 2 = 4 ^ n := by
  sorry


-- EXERCICE 2
-- Suite géométrique de premier terme 1 et de raison q.

def g (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => q * g q n

-- Le n-ième terme de la suite g(q,n) s'obtient par 'g q n'.

theorem exercice2 (q : ℝ) (n : ℕ) :
    g q n = q ^ n := by
  sorry


-- EXERCICE 3
-- Suite arithmétique de premier terme a0 et de raison r.
-- Compléter l'énoncé du théorème et donner la preuve.

def a (a0 r : ℝ) : ℕ → ℝ
  | 0 => a0
  | n + 1 => a a0 r n + r

-- Le n-ième terme de la suite s'obtient par 'a a0 r n'

-- theorem exercice3 (a0 r : ℝ) (n : ℕ) :
