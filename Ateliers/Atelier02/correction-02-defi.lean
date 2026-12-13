import Mathlib

/-!
# Correction 02 — Récurrence et sommes finies
## Défi : Récurrence et sommes finies

Correction de `atelier-02-defi.lean`.
-/


-- EXERCICE 1
-- On considère la suite définie par récurrence
--   u(0) = 0
--   u(n+1) = 3 u(n) + 2

-- 1.a Définir la suite u(n) en Lean.
-- 1.b Calculer u(1), u(2), u(3), u(4) avec Lean.
-- 1.c Conjecturer une formule directe pour u(n) + 1.
-- 1.d Énoncer et démontrer le théorème correspondant avec Lean.

-- CORRECTION

-- 1.a

def u : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * u n + 2

-- 1.b

#eval u 1
#eval u 2
#eval u 3
#eval u 4

-- 1.c
-- En ajoutant 1, on obtient 3, 9, 27 et 81.
-- On conjecture que u(n) + 1 = 3 ^ n.

-- 1.d

theorem exercice1 (n : ℕ) :
    u n + 1 = 3 ^ n := by
  induction n with
  | zero =>
    unfold u
    norm_num
  | succ n ih =>
    unfold u
    have hu : 3 * u n + 2 + 1 = 3 * (u n + 1) := by ring
    rw [hu]
    rw [ih]
    rw [mul_comm, pow_succ]


-- EXERCICE 2
-- Prouver les identités suivantes :
-- 2.a a + 2 * a * b = a * (2 * b + 1)
-- 2.b x * y * x = y * x ^ 2
-- 2.c x ^ (n + 1) + x ^ n = (1 + x) * x ^ n

-- Utiliser uniquement les lemmes suivants :
--   add_xxx, mul_xxx, pow_xxx ...
-- Ne pas utiliser les tactiques de calcul automatique :
--   norm_num, ring, simp, ...

-- CORRECTION

theorem exercice2a (a b : ℝ) :
    a + 2 * a * b = a * (2 * b + 1) := by
  -- sur le terme de droite
  rw [mul_add, mul_one]
  rw [add_comm _ a, ← mul_assoc a]
  rw [mul_comm a 2]

theorem exercice2b (x y : ℝ) :
    x * y * x = y * x ^ 2 := by
  rw [mul_comm, ← mul_assoc, pow_two, mul_comm]

theorem exercice2c (x : ℝ) (n : ℕ) :
    x ^ (n + 1) + x ^ n = (1 + x) * x ^ n := by
  -- sur le terme de gauche
  rw [pow_succ, add_comm, mul_comm]
  -- sur le terme de droite
  rw [add_mul, one_mul]


-- EXERCICE 3
-- Démontrer les théorèmes suivants,
-- sans jamais changer le but final.
-- Vous avez juste le droit de modifier les hypothèses ou d'en ajouter.
-- Utiliser 'have', 'congrArg', 'rw [...] at h' et 'exact'.
-- Vous pouvez utiliser 'norm_num' et 'ring',...

-- CORRECTION

theorem exercice3a (x y : ℝ)
    (h1 : x + y = 3)
    (h2 : x * y = 2) :
    x ^ 2 + y ^ 2 = 5 := by
  -- on travaille sur h1
  have h3 : (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
  rw [h1] at h3
  rw [h2] at h3
  let f (x : ℝ) : ℝ := x - 4
  have h4 := congrArg f h3
  unfold f at h4
  ring_nf at h4
  exact h4.symm


theorem exercice3b (x y : ℝ)
    (h1 : x ^ 2 = y ^ 2)
    (h2 : x + y = 4) :
    x = y := by
  have h3 : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
  rw [h2] at h3
  rw [h1] at h3
  let f (x : ℝ) : ℝ := x / 4
  have h4 := congrArg f h3
  unfold f at h4
  norm_num at h4
  let g (x : ℝ) : ℝ := x + y
  have h5 := congrArg g h4
  unfold g at h5
  ring_nf at h5
  exact h5.symm


-- EXERCICE 4
-- Pour n entier naturel donné, on considère la somme
--   S(x,n) = 1 + 2*x + 3*x^2 + ... + (n+1)*x^n
-- Le but est de donner une formule simple de S(x,n).
-- Pour éviter les soucis, on peut supposer x ∈ ℕ.

-- 4.a Définir une fonction S1 qui calcule S(x,n) par une formule de récurrence.
-- 4.b Définir une fonction S2 qui calcule S(x,n) à l'aide d'une somme.
-- Vérifier que vos deux formules coïncident pour quelques valeurs.
-- On fixe maintenant x = 2.
-- 4.c Par la fonction S1 ou S2 de votre choix, montrer par récurrence la formule :
--   S(2,n) = n*2^(n+1) + 1

-- CORRECTION

-- 4.a

def S1 (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => S1 x n + (n + 2) * x ^ (n + 1)

-- 4.b

def f (x : ℕ) (k : ℕ) := (k + 1) * x ^ k
def S2 (x : ℕ) (n : ℕ) :=
  (∑ k ∈ Finset.range (n + 1), (f x k))

-- Comparons nos formules en x = 2 par exemple

#eval (S1 2 0 = S2 2 0)
#eval (S1 2 1 = S2 2 1)
#eval (S1 2 2 = S2 2 2)
#eval (S1 2 3 = S2 2 3)


-- 4.c
-- Avec S1

theorem exercice4cS1 (n : ℕ) :
    S1 2 n = n * 2 ^ (n + 1) + 1 := by
  induction n with
  | zero =>
    unfold S1
    norm_num
  | succ n ih =>
    unfold S1
    rw [ih]
    ring

-- Avec S2

theorem exercice4cS2 (n : ℕ) :
    S2 2 n = n * 2 ^ (n + 1) + 1 := by
  induction n with
  | zero =>
    unfold S2
    unfold f
    norm_num
  | succ n ih =>
    unfold S2
    rw [Finset.sum_range_succ]
    rw [← S2]
    rw [ih]
    unfold f
    ring
