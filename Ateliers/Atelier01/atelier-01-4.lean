import Mathlib

/-!
# Atelier 01 — Calculs et identités
## Partie 4 : Égalités (suite)

[Vidéo du cours](https://youtu.be/J4vSNegtVd0)

Exemples d'égalités et de substitution avec 'rw'.
Introduction de 'calc' et 'have'.

Durée : 10 à 15 minutes
-/

-- COURS
-- Pour détailler une suite de calculs, on utilise 'calc'.
-- Chaque ligne de calcul doit être justifiée.
-- '_' (tiret bas) reprend le terme de droite de la ligne précédente.

def n : ℕ := 3

def f (x : ℝ) : ℝ := x ^ n

theorem exemple1 (x : ℝ) :
    f (x + n) - f x = 9 * x ^ 2 + 27 * x + 27 := by
  calc
    -- 1. on remplace n par 3 :
    f (x + n) - f x = f (x + 3) - f x := by rfl
    -- 2. on remplace f par sa définition :
    _ = (x + 3) ^ 3 - x ^ 3 := by rfl
    -- 3. on effectue le calcul algébrique :
    _ = 9 * x ^ 2 + 27 * x + 27 := by ring


theorem exemple2 (u v : ℤ) (k : ℕ) (h : u = 1 - k * v) :
    (u + k * v) ^ k = 1 := by
  calc
    -- On remplace u par 1 - k * v :
    (u + k * v) ^ k = (1 - k * v + k * v) ^ k := by rw [h]
    -- On simplifie l'expression :
    _ = 1 ^ k := by ring
    -- On termine le calcul :
    _ = 1 := by norm_num


-- EXERCICE 1
-- Compléter la preuve en détaillant les calculs avec 'calc'.
-- Indication : écrire d'abord la preuve sur une feuille.

def g (x : ℝ) := x ^ 2 + x + 1

theorem exercice1 (x : ℝ) (n : ℤ) :
    g (x + n) - g (x - n) = 2 * n * (2 * x + 1) := by
  sorry


-- EXERCICE 2
-- Compléter la preuve en détaillant les calculs avec 'calc'.

theorem exercice2 (x y z : ℝ) (h1 : z ^ 2 = x ^ 2 + y ^ 2) (h2 : z = 2) :
    (x + y + z) ^ 2 = 2 * (x + 2) * (y + 2) := by
  sorry


-- COURS
-- La tactique 'have' permet d'énoncer un résultat intermédiaire.
-- Ce résultat apparaît d'abord comme un sous-but à prouver.
-- Une fois démontré, il devient une hypothèse pour la suite de la preuve.
-- L'indentation délimite la preuve de chaque résultat intermédiaire.

theorem exemple3 (a b x : ℝ)
    (h1 : a = x + 1) (h2 : b = x - 1) :
    (a + b) ^ 2 + (a - b) ^ 2 = 4 * x ^ 2 + 4 := by
  -- Calcul de la somme
  have h3 : a + b = 2 * x := by
    rw [h1]
    rw [h2]
    ring
  -- Calcul de la différence
  have h4 : a - b = 2 := by
    rw [h1]
    rw [h2]
    ring
  -- Utilisation des deux résultats
  rw [h3]
  rw [h4]
  ring


-- EXERCICE 3
-- Compléter la preuve en utilisant des résultats intermédiaires avec 'have'.
-- Indication : 'unfold F' déplie la définition de F.

def F (x : ℝ) := 2 * x + 1

def G (x : ℝ) := x ^ 2

theorem exercice3 (x : ℝ) :
    F (2 * x ^ 2) - G (2 * x) = 1 := by
  -- Calcul de F (2 * x ^ 2)
  have h1 : F (2 * x ^ 2) = 4 * x ^ 2 + 1 := by
    unfold F
    sorry
  -- Calcul de G (2 * x)
  have h2 : G (2 * x) = 4 * x ^ 2 := by
    sorry
  -- Fin du calcul
  sorry


-- EXERCICE 4
-- Compléter la preuve en utilisant des résultats intermédiaires avec 'have'.

theorem exercice4 (a b : ℝ)
    (h1 : a + b = 5) (h2 : a * b = 6) :
    a ^ 3 + b ^ 3 = 35 := by
  -- Une identité qui fait apparaître a + b et a * b
  have h3 : a ^ 3 + b ^ 3 =
      (a + b) * ((a + b) ^ 2 - 3 * (a * b)) := by
    sorry
  -- Calcul du second facteur
  have h4 : (a + b) ^ 2 - 3 * (a * b) = 7 := by
    sorry
  -- Conclusion
  sorry
