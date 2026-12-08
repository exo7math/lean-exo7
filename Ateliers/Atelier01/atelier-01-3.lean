import Mathlib

/-!
# Atelier 01 — Calculs et identités
## Partie 3 : Égalités

[Vidéo du cours](https://youtu.be/Kw9Yoxb809g)

Exemples d'égalités et de substitution avec 'rfl' et 'rw'.

Durée : 10 à 15 minutes
-/

-- COURS
-- 'rfl' (pour "reflexivity") permet de justifier une égalité évidente.

theorem exemple1 (x y : ℝ) :
    x + 2 * y = x + 2 * y := by
  rfl


def f (x : ℝ) := x ^ 2

theorem exemple2 (x : ℝ) :
    f (x + 1) = (x + 1) ^ 2 := by
  rfl

-- COURS
-- Dans les calculs qui suivent, on cherchera souvent à transformer le but
-- jusqu'à ce que les deux membres de l'égalité soient identiques.

-- COURS
-- Pour une égalité, 'rfl' vérifie si les deux membres sont identiques pour Lean.
-- Mais par exemple : x + y = y + x ne peut pas être justifié par 'rfl'.
-- 'rfl' est donc différent de 'norm_num' ou 'ring'
-- qui permettent de justifier des égalités plus complexes,
-- mais seulement pour des expressions numériques ou algébriques.


-- EXERCICE 1

def f1 (x : ℝ) := x ^ 2 + 1

def f2 (x : ℝ) := 2 * x - 1

def f3 (t : ℝ) := t - 1

-- Compléter le membre de droite de chaque égalité ci-dessous
-- et justifier l'égalité par 'rfl'.

-- f1 (x + 1) = ...
-- f2 (x + 1) = ...
-- f3 (2 * t) = ... en fonction de f2


-- COURS
-- 'rw' (pour "rewrite") permet de remplacer une expression par une autre
-- qui lui est égale.
-- Exemple : si h : y = x + 1, alors la syntaxe est 'rw [h]'.
-- Cela transforme le but, en remplaçant y par x + 1 dans celui-ci.
-- 'h' est un nom classique pour 'hypothèse', un autre nom est possible.

theorem exemple3 (x y : ℝ) (h : y = x + 1) :
    y ^ 2 = x ^ 2 + 2 * x + 1 := by
  -- on remplace y par x + 1 :
  rw [h]
  -- on termine le calcul :
  ring

theorem exemple4 (x : ℝ) (h : x = 2) :
    x ^ 10 = 1024 := by
  -- on remplace x par 2 :
  rw [h]
  -- on termine le calcul :
  norm_num


-- EXERCICE 2
-- Remplacer le 'sorry' par une preuve correcte.

theorem exercice2a (x y : ℝ) (h : y = x ^ 2) :
    (y - 1) ^ 2 = x ^ 4 - 2 * x ^ 2 + 1 := by
  sorry

theorem exercice2b (x y z : ℝ) (h1 : y = x ^ 2) (h2 : z = y + 1) :
    z ^ 2 - y ^ 2 - 1 = 2 * x ^ 2 := by
  sorry

theorem exercice2c (u v : ℝ) (n : ℕ) (h1 : v = u ^ 2 + 2) (h2 : u = Real.sqrt 3) :
    v ^ n = 5 ^ n := by
  sorry


-- COURS
-- Si on a une hypothèse h du type 'a = b', alors 'rw [h]' remplace a par b dans le but.
-- Si on souhaite remplacer b par a, on peut utiliser 'rw [← h]'.
-- La flèche vers la gauche ← s'obtient avec '\l' (l pour left).

theorem exemple5 (x y : ℝ) (h : y ^ 2 = x ^ 2 + 1) :
    (x ^ 2 + 1) ^ 2 = y ^ 4 := by
  rw [← h]
  ring


-- EXERCICE 3
-- Remplacer le 'sorry' par une preuve correcte.

theorem exercice3a (x y : ℝ) (h : x + y = 3) :
    x ^ 2 + 2 * x * y + y ^ 2 = 3 ^ 2 := by
  -- Indication : remplacer le '3' dans le but.
  sorry

theorem exercice3b (x y z : ℝ)
    (h1 : y = z + 1) (h2 : y = x + 2) :
    (x + 2) ^ 2 = z ^ 2 + 2 * z + 1 := by
  sorry
