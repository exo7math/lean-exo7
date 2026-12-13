import Mathlib

/-!
# Atelier 02 — Récurrence et sommes finies
## Partie 1 : Récurrence

[Vidéo du cours](https://youtu.be/0GamATMJCPQ)

Comment écrire une récurrence avec 'induction'.

Durée : 5 à 10 minutes
-/

-- COURS
-- 'induction' permet d'écrire une preuve par récurrence.
--   'induction n with' : on annonce une récurrence sur n, puis :
--   | zero => : on donne une preuve pour l'initialisation
--   | succ n ih => : étape d'hérédité :
-- on suppose que la formule est vraie au rang n,
-- cette formule est stockée dans l'hypothèse de récurrence 'ih'
-- on doit la prouver au rang n+1 ('succ n')

-- Pour l'exemple, on aura besoin du théorème :
--   a^(n+1) = a^n * a : pow_succ a

theorem exemple1 (x : ℝ) (n : ℕ) :
    2 ^ n * x ^ n = (2 * x) ^ n := by
  -- preuve par récurrence sur n
  induction n with
  -- Cas n = 0
  | zero =>
    -- Il faut prouver la formule au rang n = 0
    rw  [pow_zero, pow_zero, pow_zero, mul_one] -- oubliez ça pour l'instant
  -- Cas n + 1, en supposant ih : vrai au rang n
  | succ n ih =>
    -- il faut prouver la formule au rang n + 1
    -- ih est l'hypothèse de récurrence (la formule au rang n)
    rw [pow_succ, pow_succ, pow_succ]
    rw [← ih]
    -- Réorganiser les produits
    -- Oubliez ça pour l'instant
    rw [mul_assoc (2 ^n), mul_assoc (2 ^n)]
    rw [mul_comm 2, mul_comm 2 x , ← mul_assoc (x ^n)]


-- Pour une preuve par récurrence il y a donc deux sous-buts à prouver.
--   Le sous-but d'initialisation (formule au rang n = 0), c'est souvent très facile.
--   Le sous-but d'hérédité.
-- Pour ce second cas, regardez bien InfoView
-- en déplaçant votre curseur juste après '| succ n ih =>'
-- Une nouvelle hypothèse 'ih' apparaît
-- c'est votre hypothèse de récurrence (induction hypothesis)
--   ih : 2 ^ n * x ^ n = (2 * x) ^ n
-- et le nouveau sous-but est de démontrer la formule au rang n+1,
-- ici :
--    ⊢ 2 ^ (n + 1) * x ^ (n + 1) = (2 * x) ^ (n + 1)
-- la preuve consiste alors essentiellement à transformer (2 * x)^(n+1)
-- en (2 * x) ^ n * (2 * x) afin d'appliquer l'hypothèse de récurrence

-- Résumé pour une preuve par récurrence :
-- vous devez prouver deux sous-buts :
--   l'initialisation (le cas n=0),
--   et l'hérédité (le passage de n à n+1).


-- EXERCICE 1
-- Compléter la preuve du résultat par récurrence.

theorem exercice1 (n : ℕ) :
    30 ^ n = 2 ^ n * 3 ^ n * 5 ^ n := by
  sorry


-- COURS
-- Passer de ℕ à ℝ.
-- Pour n : ℕ et x : ℝ on veut calculer 'n * x'.
-- Lean doit considérer n comme un réel et
-- ici il insère automatiquement une conversion.
-- On peut rendre cette conversion explicite en écrivant '(n : ℝ) * x'.
-- Attention : n reste un naturel, seule sa valeur dans ce calcul
-- est convertie en réel. Dans '(Real.exp x) ^ n', l'exposant reste dans ℕ.
--
-- Au cours d'une récurrence, il faudra convertir le successeur de n.
-- La tactique 'push_cast' permet de passer de la conversion de n + 1
-- à la somme (n : ℝ) + 1, pour poursuivre les calculs dans ℝ.


-- EXERCICE 2
-- Montrer par récurrence exp(n x) = (exp x)^n
-- Indications :
--   exp(x) se note Real.exp x,
--   exp(a+b) = exp(a)*exp(b) est le théorème Real.exp_add
--   Vous pouvez utiliser exp(0) = 1 : Real.exp_zero
--   À la ligne après '| succ n ih =>', écrire 'push_cast'
