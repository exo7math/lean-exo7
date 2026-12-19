import Mathlib

/-!
# Atelier 03 — Logique I
## Partie 2 : Inégalités

[Vidéo du cours](https://youtu.be/5xPTR3Nn77c)

Un interlude sur les inégalités

Durée : 15 à 20 minutes
-/


-- COURS
-- Comment Lean traite-t-il les inégalités ?
-- Voici comment écrire les inégalités larges ou strictes
-- x ≤ y (≤ s'obtient avec \le pour 'less than or equal')
-- x < y
-- x ≥ y ('\ge') (c'est équivalent à y ≤ x)
-- x > y (c'est équivalent à y < x)

-- Comme les égalités, les inégalités doivent être justifiées par une preuve :
-- les inégalités numériques (ex. '2 + 1 / 3 ≥ 3 / 2') par 'norm_num'
-- les propriétés classiques sur les égalités et les inégalités, par :
--    'linarith'
-- (pour les opérations 'linéaires')
-- Lean cherche à utiliser les hypothèses en cours.
-- Il faut parfois l'aider en construisant des égalités ou inégalités intermédiaires.

-- Variantes
--   'nlinarith' (pour non-linéaire, ex. carré, produits simples)
--   'positivity' (pour vérifier qu'un objet est positif ou strictement positif)


theorem exemple1a :
    2 + (1 : ℚ) / 3 ≥ 3 / 2 := by
  norm_num

theorem exemple1b (x y : ℝ) (h : 2 * x < y) :
    4 * x + 1 < 2 * y + 1 := by
  linarith

theorem exemple1c (u : ℝ) (h : u ≥ 2) :
    u ^ 2 ≥ 4 := by
  nlinarith

theorem exemple1d (x y : ℝ) :
    x ^ 2 + y ^ 2 ≥ 0 := by
  positivity


-- COURS
-- Il faut parfois le guider en lui indiquant
-- quelles hypothèses ou quels théorèmes utiliser

-- Des théorèmes spécifiques fournissent aussi des inégalités.
-- Exemples :
--   x^2 ≥ 0 : sq_nonneg
--   exp(x) > 0 : Real.exp_pos

-- Enfin, sachez que linarith et nlinarith traitent aussi les égalités

theorem exemple2a (x : ℝ) :
    2 * (Real.cos x) ^ 2 - 1 =
      1 - 2 * (Real.sin x) ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq x]

-- On lui a indiqué d'utiliser
-- sin(x)^2 + cos(x)^2 = 1 : Real.sin_sq_add_cos_sq x


-- On veut montrer, pour tout x réel :
-- (1-x^2)/(1+exp(x)) ≤ 1
-- Le dénominateur 1 + exp(x) est strictement positif.
-- Pour éviter la fraction, il suffit donc de montrer :
-- 1-x^2 ≤ 1 + exp(x)

theorem exemple2b (x : ℝ) :
    1 - x ^ 2 ≤ 1 + Real.exp x := by
  -- Majoration du numérateur
  have h1 : 0 ≤ x ^ 2 := by
    exact sq_nonneg x
  have h2 : 1 - x ^ 2 ≤ 1 := by
    linarith
  -- Minoration du dénominateur
  have h3 : 0 < Real.exp x := by
    exact Real.exp_pos x
  have h4 : 1 ≤ 1 + Real.exp x := by
    linarith
  -- on a maintenant suffisamment d'inégalités pour
  -- qu'il puisse conclure tout seul :
  linarith


-- EXERCICE 1
-- 1.a Pour x = 22/7, décider si 113*x est plus grand ou plus petit que 355.
-- Culture générale :  22/7 et 355/113 sont de bonnes approximations de π


theorem exercice1a (x : ℚ) (h : x = 22 / 7) :
    113 * x - 355 > 0 := by
  sorry

-- 1.b On suppose x > 4 et 1 < y < 2
-- Par quoi peut-on minorer x^2 - y^2 ?
-- Indications :
--  1 < y < 2 doit être séparé en deux inégalités.
-- utiliser 'have' pour obtenir des inégalités intermédiaires

theorem exercice1b (x y : ℝ) (hx : x > 4) (hy1 : 1 < y) (hy2 : y < 2) :
    x ^ 2 - y ^ 2 > 12 := by
  sorry

-- 1.c Aidez Lean en construisant des inégalités intermédiaires avec 'have'.
theorem exercice1c (x y z : ℝ) (h1 : x < y) (h2 : x ≥ 1) :
    x ^ 2 + y ^ 2 * (1 + Real.exp z) > 2 := by
  sorry


-- COURS
-- linarith, nlinarith, positivity sont des tactiques avancées
-- de Mathlib qui cherchent à terminer seules une preuve d’égalité ou d’inégalité.
-- Comme le faisaient ring, norm_num, etc. pour les identités.

-- Il existe bien sûr des énoncés beaucoup plus basiques
-- afin de faire des manipulations élémentaires.

-- Voici comment obtenir certaines inégalités par des théorèmes élémentaires.
-- Pour a b c d : ℝ

-- Réflexivité
-- le_refl a
-- a ≤ a

-- Transitivité
-- le_trans (h1 : a ≤ b) (h2 : b ≤ c) :
--   a ≤ c

-- Antisymétrie : deux inégalités opposées donnent une égalité
-- le_antisymm (h1 : a ≤ b) (h2 : b ≤ a) :
--   a = b

-- Addition de deux inégalités
-- add_le_add (h1 : a ≤ b) (h2 : c ≤ d) :
--   a + c ≤ b + d

-- Multiplication par un nombre positif ou nul
-- mul_le_mul_of_nonneg_left (h : a ≤ b) (hc : 0 ≤ c) :
--   c * a ≤ c * b

-- Un carré est positif ou nul
-- sq_nonneg (a : ℝ) :
--   0 ≤ a ^ 2

-- Signe d’une différence
-- sub_nonneg :
--   0 ≤ a - b ↔ b ≤ a


theorem exemple3 (a b : ℝ) (ha : a ≥ 0) (hab : a ≤ b) :
    b ^ 2 - a * b ≥ 0 := by
  -- Commençons par transformer le but en b * b ≥ b * a
  rw [mul_comm, pow_two]
  apply sub_nonneg.mpr
  -- On sait facilement que b est positif ou nul
  have hb : b ≥ 0 := by
    exact le_trans ha hab
  -- On multiplie l’inégalité a ≤ b par b.
  exact mul_le_mul_of_nonneg_left hab hb


-- EXERCICE 2
-- Prouver l'inégalité du théorème suivant
-- sans utiliser linarith, nlinarith, ni positivity.

theorem exercice2 (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) :
    2 * a + 1 ≤ 2 * c + 1 := by
  sorry

-- Dans toute la suite du cours, on s'autorisera à utiliser
-- les techniques avancées de linarith, nlinarith, positivity
-- qui automatisent de nombreuses manipulations élémentaires
-- afin d'obtenir des égalités et des inégalités plus rapidement.


-- Astuces :
-- Vous aurez parfois besoin de justifier qu’un nombre est positif ou nul :
-- have h1 : 0 ≤ 2 := by norm_num
-- Mais si vous faites des calculs sur les réels, n'oubliez pas de le préciser
-- have h1 : (0 : ℝ) ≤ 2 := by norm_num

-- EXERCICE 3
-- Énoncer et montrer que la suite suivante est croissante
-- Faire une démonstration par récurrence


noncomputable def u : ℕ → ℝ
  | 0 => 0
  | n + 1 => 3 * Real.exp (u n) - 2

-- Croissance de l’exponentielle
-- Real.exp_le_exp :
--   Real.exp x ≤ Real.exp y ↔ x ≤ y
