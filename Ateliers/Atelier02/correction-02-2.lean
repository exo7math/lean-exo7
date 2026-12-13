import Mathlib

/-!
# Correction 02 — Récurrence et sommes finies
## Partie 2 : Travailler sur le but et sur les hypothèses

[Vidéo de correction](https://youtu.be/wY2UmaJ350I)

Correction de `atelier-02-2.lean`.
-/

-- EXERCICE 1
-- En vous aidant de la liste des lemmes à la fin de `atelier-02-2.lean`,
-- démontrer les théorèmes suivants
-- (sans utiliser 'ring', ...).

-- CORRECTION

theorem exercice1a (a b c : ℝ) :
    a + 1 + c * b = a + b * c + 1 := by
  -- travaillons sur le terme de gauche :
  rw [add_assoc]
  rw [add_comm 1 (c * b)]
  rw [mul_comm]
  rw [← add_assoc]


theorem exercice1b (n : ℕ) :
    2 ^ (n + 1) * 2 ^ 0 + 2 ^ n * 3 = 2 ^ n * 5 := by
  rw [pow_zero, mul_one, pow_succ]
  rw [← mul_add]


theorem exercice1c (x y : ℝ) :
    (2 * x + 3) + y * x = x * (y + 2) + 3 := by
  -- on va tout transformer en x * y + 2 * x + 3
  -- terme de droite :
  rw [mul_add x y 2]
  rw [mul_comm x 2]
  -- terme de gauche :
  rw [add_comm]
  rw [← add_assoc]
  rw [mul_comm x y]


-- EXERCICE 2
-- 2.a Utiliser 'rw' avec 'mul_add' et le joker.

-- CORRECTION

theorem exercice2a (a b c d : ℝ) :
    a * (b + c) + b * (c + d) =
    a * (b + c) + (b * c + b * d) := by
  rw [mul_add b _ _]

-- 2.b Utiliser 'nth_rw' avec 'pow_two'.

theorem exercice2b (x y : ℝ) :
    x * x + y * y = x * x + y ^ 2 := by
  nth_rw 2 [← pow_two]


-- EXERCICE 3
-- On se donne deux fonctions f et g avec :
--   f(u) = v
--   g(v) = 1
-- en posant w = g(f(u)), montrer w = 1.
-- (Il s'agit donc de montrer g(f(u)) = 1.)

-- Contrainte : vous n'avez le droit de modifier que les hypothèses, pas le but.

-- CORRECTION

theorem exercice3 (f g : ℝ → ℝ) (u v w : ℝ)
    (h1 : f u = v)
    (h2 : g v = 1)
    (h3 : w = g (f u)) :
    w = 1 := by
  rw [← h1] at h2
  rw [← h3] at h2
  exact h2


-- EXERCICE 4
-- Travailler sur les hypothèses *et* le but afin de démontrer le théorème suivant :

-- CORRECTION

theorem exercice4 (a b c d : ℝ)
    (h1 : a + b = c * d)
    (h2 : a + d * b = d)
    (h3 : d = -1) :
    b ^ 2 - a ^ 2 = -c := by
  -- On simplifie h1 et h2 en utilisant h3
  rw [h3] at h1
  rw [h3] at h2
  ring_nf at h2
  -- On reconnaît une identité remarquable
  have h4 : b ^ 2 - a ^ 2 = - (a - b) * (a + b) := by ring
  -- On change le but
  rw [h4]
  -- On reconnaît h1 et h2
  rw [h1, h2]
  ring
