import Mathlib

/-!
# Atelier 02 — Récurrence et sommes finies
## Partie 5 : Calculs de sommes

[Vidéo du cours](https://youtu.be/n5wlnKrUnJc)

Calculs de sommes.

Durée : 10 à 15 minutes
-/


-- COURS
--   ∑ k ∈ Finset.range n, f k
-- représente f 0 + f 1 + ... + f (n - 1).
-- ∑ est le symbole Sigma de sommation obtenu par '\sum' (et ∈ par '\in')
-- Finset.range n est l'ensemble des entiers {0,1,2,..., n-1}.
-- Attention, cela s'arrête à n-1 (et pas à n).
-- f k désigne la valeur f(k) d'une fonction appliquée en k.
-- Attention, ∑ commence par décrire les k, puis la formule à sommer.


-- Voici le calcul de 0^2 + 1^2 + 2^2 + 3^2.

theorem exemple1 :
    (∑ k ∈ Finset.range 4, (k ^ 2)) = 14 := by
  norm_num

-- #eval demande à Lean d'afficher la valeur (dans les messages d'InfoView).

#eval (∑ k ∈ Finset.range 4, (k ^ 2))

-- L'indice k est dans ℕ. Si on fait des calculs sur ℤ, ℚ ou ℝ, il faut le préciser.

#eval (∑ k ∈ Finset.range 4, (1 / (k + 1) : ℚ))


-- EXERCICE 1
-- 1.a Calculer 1 + 2 + 3 + ... + 10
-- 1.b Calculer 1 - 2 ^ 2 + 3 ^ 2 - 4 ^ 2 ... - 10 ^ 2


-- COURS
-- Il y a une identité évidente mais cruciale :
--   la somme des termes d'indices de 0 à n
--   égale la somme des termes d'indices de 0 à n-1 plus f(n).
-- C'est le théorème 'Finset.sum_range_succ'.

theorem exemple2 (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), f k) =
    (∑ k ∈ Finset.range n, f k) + f n := by
  rw [Finset.sum_range_succ]


-- EXEMPLE
-- Si on ajoute n fois la constante c, on obtient n * c.
-- Une somme vide (pour n=0) vaut par définition 0.

theorem exemple3 (c : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (c : ℝ)) = n * c := by
  induction n with
  | zero =>
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [ih]
    push_cast
    ring


-- EXERCICE 2
-- On souhaite montrer 1 + 2 + ... + n = n(n+1)/2.
-- Pour éviter la division, on préfère multiplier cette identité par 2.
-- Montrer par récurrence le théorème suivant :
--   2 * (0 + 1 + ... + n) = n * (n + 1)


-- EXERCICE 3
-- Énoncer et démontrer la formule correspondant à la valeur de la somme d'une suite géométrique :
--   1 + q + ... + q^n
-- Indication : énoncer et démontrer une formule sans quotient !
