import Mathlib

/-!
# Atelier 02 — Récurrence et sommes finies
## Partie 3 : Appliquer des fonctions

[Vidéo du cours](https://youtu.be/qQVGpTBuNbI)

Appliquer des fonctions à une égalité.

Durée : 10 à 15 minutes
-/

-- COURS
-- def f (x : ℝ) : ℝ := x ^ 2 + 1 : définition globale d'une fonction
-- (mais vous ne pouvez plus définir une autre fonction avec ce nom 'f').

-- let f (x : ℝ) : ℝ := x ^ 2 + 1 : définition locale d'une fonction
-- à l'intérieur d'une preuve.

-- Pour f une fonction, on a toujours :
--   si a = b alors f(a) = f(b).

-- Avec Lean : 'congrArg'

def f (x : ℝ) : ℝ := x ^ 2 + 1

theorem exemple1 (a b : ℝ) (h : a = b) :
    a ^ 2 + 1 = b ^ 2 + 1 := by
  have h1 : f a = f b := congrArg f h
  -- ou plus simple have h1 := congrArg f h
  unfold f at h1
  exact h1


-- L'écriture :
--   have h1 := congrArg f h
-- est en fait beaucoup plus pratique.
-- Lean détermine lui-même l'énoncé de h1.


-- EXERCICE 1
-- Rédiger la preuve en utilisant la fonction F.

theorem exercice1 (a b : ℝ) (h : a ^ 2 = 2 * b) :
    a ^ 4 = 4 * b ^ 2 := by
  let F (x : ℝ) : ℝ := x ^ 2
  sorry


-- EXERCICE 2
-- Énoncer et démontrer le théorème :
--   si exp(x) = exp(y) alors x = y.
-- On rappelle ln(exp(x)) = x : Real.log_exp x


-- COURS
-- Remarque : autre méthode pour appliquer une fonction
-- 'apply_fun f at h' qui remplace l'hypothèse h.

theorem exemple2 (a b : ℝ) (h : a = b) :
    a ^ 2 + 1 = b ^ 2 + 1 := by
  apply_fun f at h
  exact h


-- COURS
-- Pour l'étape de l'hérédité dans une preuve par récurrence, il y a deux approches.
-- On part de ce qu'on veut montrer au rang n+1
-- et on essaie ensuite de faire apparaître l'hypothèse de récurrence au rang n.
-- C'est souvent la meilleure technique.
-- On part de l'hypothèse de récurrence au rang n et on essaie de la transformer
-- petit à petit pour obtenir la bonne formule au rang n+1.
-- L'expérience permet de savoir quelle est la meilleure méthode selon la situation.


-- EXERCICE 3
-- Démontrer par récurrence sur n le théorème suivant.
-- Dans l'hérédité, appliquer la fonction f(t) = 2t^2-1 à ih
-- inspirée du lemme :
--   cos(2*t) = 2*cos(t)^2 - 1 : Real.cos_two_mul

theorem exercice3 (x : ℝ) (h : Real.cos x = 1) (n : ℕ) :
    Real.cos ((2 : ℝ) ^ n * x) = 1 := by
  sorry
