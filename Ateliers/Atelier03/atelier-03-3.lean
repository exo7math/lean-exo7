import Mathlib

/-!
# Atelier 03 — Logique I
## Partie 3 : Le "et" logique

[Vidéo du cours](https://youtu.be/OnvIeNqJ11Q)

Durée : 10 à 15 minutes
-/


-- COURS
-- Si P et Q sont des assertions, alors la nouvelle assertion
--   "P et Q"
-- est vraie exactement lorsque P est vrai et Q est vrai.

-- En logique et en Lean le "et" s'écrit "∧" (\and).

-- Utiliser un "et" est facile.
-- Si on a "h : P ∧ Q" alors on a P et on a Q à disposition,
-- dans h.1 et h.2 respectivement
-- ou à l'aide de 'obtain ⟨hP, hQ⟩ := h'
-- Attention, ce sont des chevrons (et pas des parenthèses)
-- on les obtient avec '\<' et '\>'


theorem exemple1 (x y : ℝ) (h : (x = 2) ∧ (3 * x + 2 * y = 1)) :
    y = -5 / 2 := by
  -- on récupère les deux côtés du "et"
  obtain ⟨hP, hQ⟩ := h
  -- on utilise ces nouvelles hypothèses
  rw [hP] at hQ
  linarith [hQ]


-- On retrouve bien sûr le modus ponens
theorem exemple2 (P Q : Prop) (h : P ∧ (P → Q)) :
    Q := by
  obtain ⟨hP, himp⟩ := h
  apply himp
  exact hP


-- COURS
-- On peut aussi obtenir un "et" par un théorème, par exemple
-- l'antisymétrie d'une relation d'ordre
--	x = y ↔ ((x ≤ y) ∧ (y ≤ x)) : le_antisymm_iff


-- EXERCICE 1
-- 1.a Récupérer les deux côtés du "et" et terminer la preuve.

theorem exercice1a (x y : ℝ) (h : (x ^ 2 + y ^ 2 = 25) ∧ (x ^ 2 = 16)) :
    y ^ 2 = 9 := by
  sorry

-- 1.b
-- Utiliser cette équivalence concernant la valeur absolue,
--  |x| ≤ a ↔ -a ≤ x ∧ x ≤ a : abs_le
-- afin de prouver le théorème :

theorem exercice1b (x : ℝ) (h : |x - 2| ≤ 1) :
    x ≥ 0 := by
  sorry

-- 1.c
-- Saurez-vous donner la preuve pour cette question plus théorique ?
-- Indication : 'obtain' permet de récupérer toutes les hypothèses
-- même quand il y a plusieurs "et"

theorem exercice1c (P Q R S : Prop) (h : P ∧ (P → (Q ∧ R)) ∧ (R ↔ S)) :
    S := by
  sorry


-- COURS
-- Comment obtenir une assertion avec un "et" ?
-- Il faut fournir *deux* preuves,
-- une pour le terme de gauche et une pour le terme de droite
-- Le mot-clé est 'constructor'
-- suivi des deux preuves
-- Ces deux blocs de preuves commencent par '·' (un point central)
-- obtenu par '\.' ou '\dot'


theorem exemple3 (x y : ℝ) (h : x + y = 2) :
    ((x + y) ^ 2 = 4) ∧ (x * y ≤ 1) := by
  constructor
  -- On prouve d'abord le terme de gauche du "et" :
  · rw [h]
    norm_num
  -- Puis le terme de droite :
  · have hxy : 4 * x * y = (x + y) ^ 2 - (x - y) ^ 2 := by ring
    rw [h] at hxy
    have hcarre : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
    linarith

-- COURS
-- Tout le travail fait dans un bloc est "local",
-- le but du bloc, les hypothèses qu'on y ajoute
-- sont oubliés pour le bloc suivant.
-- Par contre dans tous les blocs on dispose des hypothèses globales.


-- EXERCICE 2
-- 2.a Prouver le théorème suivant.
-- Commencer par séparer la preuve en deux avec 'constructor'

theorem exercice2a (x y : ℝ) (h : y = (x - 1) ^ 2 + 2) :
    (y = x ^ 2 - 2 * x + 3) ∧ (y ≥ 2) := by
  sorry

-- 2.b Voici un "et" à prouver.
-- Pour un côté c'est une simple substitution,
-- pour l'autre utiliser une implication

theorem exercice2b (x : ℝ) (f g : ℝ → ℝ)
    (hx : x = 2)
    (h1 : x ≥ 1 → f x = 0)
    (h2 : g x = x ^ 2 - 4) :
    (f x = 0) ∧ (g x = 0) := by
  sorry

-- 2.c Soit x réel tel que -3 ≤ x ≤ 2.
-- Énoncer et démontrer un encadrement pour |x-1|
-- à partir de ces hypothèses.

-- Indications : utiliser ce théorème
--  |x| ≤ a ↔ -a ≤ x ∧ x ≤ a : abs_le
-- et 'linarith' permet de conclure très vite.


-- COURS
-- Astuce. Si vous souhaitez changer l'ordre dans lequel vous donnez
-- la preuve de 'P ∧ Q',
-- vous pouvez ajouter le mot-clé 'swap' après 'constructor'
/-
  constructor
  swap
  · sorry -- preuve de Q
  · sorry -- preuve de P
-/


-- EXERCICE 3
-- J’avais écrit la preuve que :
-- si x^2 + y^2 = 0 alors x = 0  et y = 0
-- mais les lignes ont été mélangées et l'indentation a disparu.
-- Reconstituez ce théorème !

/-
constructor
exact sq_eq_zero_iff.mp hx
exact sq_eq_zero_iff.mp hy
· have hx : x ^ 2 = 0 := by
· have hy : y ^ 2 = 0 := by
linarith [sq_nonneg x, sq_nonneg y]
linarith [sq_nonneg x, sq_nonneg y]
theorem exercice3 (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) :
(x = 0) ∧ (y = 0) := by
-/
