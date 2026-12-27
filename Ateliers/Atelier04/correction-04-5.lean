import Mathlib

/-!
# Correction 04 — Arithmétique I
## Partie 5 : Conversions

[Vidéo du cours](https://youtu.be/VpBkC1kNKGs)

Correction de `atelier-04-5.lean`.
-/

-- EXERCICE 1

-- 1.a
-- Pour chaque expression, dire si Lean l'accepte, donner son type
-- et préciser si Lean fait une conversion automatiquement.
-- Puis calculer sa valeur pour a = 1, b = 1 / 2 et c = 'Real.exp 1'.

-- CORRECTION

section
variable (a : ℕ) (b : ℚ) (c : ℝ)

-- 'a - 5' : ℕ, sans conversion. Pour a = 1, la valeur est 0,
-- car la soustraction dans ℕ est tronquée à 0.
#check a - 5

-- 'a + b' : ℚ, avec conversion de a en rationnel. La valeur est 3 / 2.
#check a + b

-- 'a + 3 / 4' : ℕ, sans conversion. La valeur est 1,
-- car la division 3 / 4 est calculée dans ℕ et vaut 0.
#check a + 3 / 4

-- 'a + (3 / 4 : ℚ)' : ℚ, avec conversion de a en rationnel.
-- La valeur est 7 / 4.
#check a + (3 / 4 : ℚ)

-- 'b + c' : ℝ, avec conversion de b en réel. La valeur est 1 / 2 + exp(1).
#check b + c

-- 'a + Real.pi' : ℝ, avec conversion de a en réel. La valeur est 1 + π.
#check a + Real.pi

-- '(c : ℚ) + b' n'est pas acceptée : il n'y a pas de conversion
-- automatique d'un réel quelconque vers ℚ.
-- #check (c : ℚ) + b

end

#eval (1 : ℕ) - 5
#eval (1 : ℕ) + (1 / 2 : ℚ)
#eval (1 : ℕ) + 3 / 4
#eval (1 : ℕ) + (3 / 4 : ℚ)


-- 1.b
-- Dire si les égalités suivantes sont vraies, fausses ou n'ont pas de sens en Lean.

-- CORRECTION

-- Vraie : les deux membres valent 8 dans ℚ.
example : ((3 + 5 : ℕ) : ℚ) = (3 + 5 : ℚ) := by
  norm_num

-- Fausse : la soustraction vaut 0 dans ℕ, mais -2 dans ℚ.
example : ((3 - 5 : ℕ) : ℚ) ≠ (3 - 5 : ℚ) := by
  norm_num

-- Fausse : la division vaut 0 dans ℤ, mais 2 / 3 dans ℝ.
-- Lean convertit le membre de gauche de ℚ vers ℝ pour comparer.
example : ((2 / 3 : ℤ) : ℚ) ≠ (2 / 3 : ℝ) := by
  norm_num

-- Vraie : les deux membres valent 3 dans 'ZMod 5'.
example : ((3 + 5 : ℕ) : ZMod 5) = (3 + 5 : ZMod 5) := by
  decide

-- Vraie : Lean convertit le membre de gauche de ℤ vers 'ZMod 5'.
-- Les deux membres valent 1 modulo 5.
example : (3 * 7 : ℤ) = (4 * 4 : ZMod 5) := by
  decide

-- Toutes ces égalités ont un sens en Lean, même celles qui sont fausses.


-- EXERCICE 2

-- 2.a
-- Si a et b sont égaux modulo 5, alors a^3 - b^3 vaut 0 modulo 5.

-- CORRECTION

theorem exercice2a (a b : ℤ)
    (h : (a : ZMod 5) = (b : ZMod 5)) :
    ((a ^ 3 - b ^ 3 : ℤ) : ZMod 5) = 0 := by
  push_cast
  rw [h]
  rw [sub_self]


-- 2.b Retrouvez dans ℤ une égalité à partir d'informations dans ℝ.

-- CORRECTION

example (a b : ℤ)
    (h1 : (a : ℝ) ^ 2 + (b ^ 2 : ℝ) = 2)
    (h2 : (a : ℝ) * (b : ℝ) = 1) :
    (a + b) ^ 2 = 4 := by
  norm_cast at h1
  norm_cast at h2
  have h3 : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
  rw [h3]
  rw [h1, mul_assoc, h2]
  norm_num


-- 2.c Obtenez une égalité dans ℝ à partir d'une égalité dans ℤ.

-- CORRECTION

theorem exercice2c (a b c : ℤ) (x : ℝ)
    (h1 : c = a * b)
    (h2 : (b : ℝ) = x) :
    c = a * x := by
  rw [← h2]
  exact_mod_cast h1


-- EXERCICE 3

-- 3.a
-- Montrer qu'un entier est pair si et seulement si sa classe modulo 2 vaut zéro.

-- CORRECTION

theorem exercice3a (k : ℤ) :
    Even k ↔ (k : ZMod 2) = 0 := by
  rw [Even]
  simp only [← two_mul]
  rw [← dvd_def]
  symm
  exact ZMod.intCast_zmod_eq_zero_iff_dvd k 2


-- 3.b
-- Voici la version modulo 2 du résultat :
-- "le produit de deux entiers consécutifs est toujours pair".
-- Il suffit de vérifier les deux valeurs possibles de k.

-- CORRECTION

theorem exercice3b (k : ZMod 2) :
    k * (k + 1) = 0 := by
  have hk : k = 0 ∨ k = 1 := by
    revert k
    decide
  rcases hk with h0 | h1
  · -- k = 0
    rw [h0]
    decide
  · -- k = 1
    rw [h1]
    decide


-- 3.c
-- Montrer maintenant la version originale :
-- "le produit de deux entiers consécutifs est toujours pair".
-- Indications : 'push_cast', 'norm_cast', 'exact_mod_cast' et 3.a, 3.b.

-- CORRECTION

theorem exercice3c (k : ℤ) :
    Even (k * (k + 1)) := by
  have h := exercice3b (k : ZMod 2)
  norm_cast at h
  rw [← exercice3a] at h
  exact h
