import Mathlib

/-!
# Atelier 04 — Arithmétique I
## Partie 5 : Conversions

[Vidéo du cours](https://youtu.be/VpBkC1kNKGs)

Durée : 20 à 30 minutes
-/

-- On passe à la partie technique et parfois pénible de Lean :
-- la conversion entre différents types.


-- COURS
-- Types et conversions

-- En Lean, chaque terme a un type.
-- Par exemple, 'a : ℕ' se lit "a est de type ℕ",
-- autrement dit "a est un entier naturel".

-- En mathématiques, on écrit le même symbole 2 dans ℕ, ℤ, ℚ, ℝ
-- et même dans ℤ/5ℤ. Lean utilise le contexte pour donner un type à 2.

-- Cette notion de type est très importante en informatique.
-- En Python, on ne précise souvent pas le type dans le programme.
-- En C, en Rust et en Lean, les types sont vérifiés avant l'exécution,
-- avec des règles particulièrement strictes en Lean.


-- On peut préciser ce type entre parenthèses.

#check (2 : ℕ)
#check (2 : ℤ)
#check (2 : ℚ)
#check (2 : ℝ)
#check (2 : ZMod 5)

section

variable (a b : ℕ)

-- La variable a possède déjà un type : ℕ.
-- On peut utiliser a comme entier relatif en écrivant '(a : ℤ)',
-- ou comme réel en écrivant '(a : ℝ)'.
-- Dans l'InfoView, Lean affiche la conversion avec une flèche : '↑a'.

#check a        -- Un entier naturel.
#check (a : ℤ)  -- L'entier relatif correspondant.
#check (a : ℝ)  -- Le réel correspondant.
#check a        -- La variable a est toujours de type ℕ.

-- Ces trois termes représentent le même nombre dans trois types différents.
-- La conversion s'applique seulement là où on utilise le terme converti.

-- Pour 'a : ℕ', l'écriture '(a : ℤ)' désigne l'entier relatif correspondant à a.
-- Lean appelle ce passage une "coercition" ("coercion" en anglais)
-- et l'affiche sous la forme '↑a'.
-- Le mot "conversion" peut prêter à confusion, car a garde son type ℕ
-- et l'expression '(a : ℤ)' désigne l'entier relatif correspondant.


-- Heureusement, Lean comprend souvent, selon le contexte,
-- quel type donner à un nombre ou quelle conversion faire.

-- Ci-dessous, la fonction attend un réel. Lean convertit automatiquement
-- l'entier naturel a en réel avant d'appliquer la fonction.
-- Dans la définition, 2 est déjà un réel, d'après le contexte.

def double_reel (x : ℝ) : ℝ := 2 * x

#check double_reel a

-- On peut aussi convertir le résultat d'un calcul.
-- Dans les deux lignes suivantes, le résultat final est de type ℝ.
-- Dans quel type l'addition est-elle effectuée ?

#check ((a + b : ℕ) : ℝ)    -- On additionne dans ℕ, puis on convertit.
#check ((a : ℝ) + (b : ℝ))  -- On convertit, puis on additionne dans ℝ.


-- Et dans l'autre sens ?
-- Si on définit c comme un réel égal à 2, alors c est de type ℝ.
-- Écrire '(c : ℤ)' provoque une erreur de type, même si c vaut 2.

def c := (2 : ℝ)
#check c
-- #check (c : ℤ)  -- erreur
#check (Int.floor c)

-- Pour passer d'un réel à un entier, on peut par exemple
-- prendre sa partie entière avec 'Int.floor'.

end


-- EXERCICE 1

-- 1.a
-- Voici trois variables.

section
variable (a : ℕ) (b : ℚ) (c : ℝ)

-- Pour chaque expression ci-dessous, dites si Lean l'accepte telle quelle.
-- Si oui, donnez le type du résultat et dites si Lean fait
-- une conversion automatiquement.
-- Vérifiez ensuite vos réponses avec '#check'.

--   a - 5
--   a + b
--   a + 3 / 4
--   a + (3 / 4 : ℚ)
--   b + c
--   a + Real.pi
--   (c : ℚ) + b

-- On prend maintenant a = 1, b = 1 / 2 et c = 'Real.exp 1'.
-- Donnez la valeur exacte de chaque expression valide
-- (calculez de tête ou avec '#eval').

end


-- 1.b
-- Dire si les égalités suivantes sont vraies, fausses ou n'ont pas de sens en Lean :
-- ((3 + 5 : ℕ) : ℚ) = (3 + 5 : ℚ)
-- ((3 - 5 : ℕ) : ℚ) = (3 - 5 : ℚ)
-- ((2 / 3 : ℤ) : ℚ) = (2 / 3 : ℝ)
-- ((3 + 5 : ℕ) : ZMod 5) = (3 + 5 : ZMod 5)
-- (3 * 7 : ℤ) = (4 * 4 : ZMod 5)


-- COURS
-- Réécrire les conversions

-- 'push_cast' fait entrer la conversion : '↑(a + b)' devient '↑a + ↑b'.
theorem exemple2a (a b : ℤ) :
    ((a + b : ℤ) : ℝ) = (a : ℝ) + (b : ℝ) := by
  push_cast
  rfl

-- 'norm_cast' regroupe les conversions et les élimine quand c'est possible.
-- Regardez h dans l'InfoView : l'inégalité passe de ℝ à ℤ.
theorem exemple2b (a b : ℤ) (h : (a : ℝ) * (b : ℝ) < 100) :
    b * a < 100 := by
  -- Regardez l'InfoView ici : 'h : ↑a * ↑b < 100' dans ℝ.
  norm_cast at h
  -- Regardez l'InfoView ici : 'h : a * b < 100' dans ℤ.
  rw [mul_comm b a]
  exact h


-- 'exact_mod_cast h' simplifie les conversions dans le but et dans
-- le type de h, puis conclut comme 'exact'.

-- Usage très fréquent : un entier non nul reste non nul dans ℝ.
theorem exemple2c (q : ℕ) (hq : q ≠ 0) :
    (q : ℝ) ≠ 0 := by
  exact_mod_cast hq

-- Autre exemple :
theorem exemple2d (a b : ℤ) (h : a < b) :
    (a : ℝ) < (b : ℝ) := by
  exact_mod_cast h


-- EXERCICE 2

-- 2.a
-- Si a et b sont égaux modulo 5, alors a^3 - b^3 vaut 0 modulo 5.

theorem exercice2a (a b : ℤ)
    (h : (a : ZMod 5) = (b : ZMod 5)) :
    ((a ^ 3 - b ^ 3 : ℤ) : ZMod 5) = 0 := by
  sorry


-- 2.b Retrouvez dans ℤ une égalité à partir d'informations dans ℝ.
example (a b : ℤ)
    (h1 : (a : ℝ) ^ 2 + (b ^ 2 : ℝ) = 2)
    (h2 : (a : ℝ) * (b : ℝ) = 1) :
    (a + b) ^ 2 = 4 := by
  sorry


-- 2.c Obtenez une égalité dans ℝ à partir d'une égalité dans ℤ.
theorem exercice2c (a b c : ℤ) (x : ℝ)
    (h1 : c = a * b)
    (h2 : (b : ℝ) = x) :
    c = a * x := by
  sorry


-- COURS
-- Nous appliquons la conversion à l'arithmétique
-- afin de calculer modulo n, puis de conclure dans ℤ.

-- Théorème de base : a modulo n vaut zéro si et seulement si n divise a.

-- Cette équivalence permet de traduire un calcul dans 'ZMod n'
-- en un énoncé de divisibilité dans ℤ.
-- C'est le théorème au nom barbare :
--   'ZMod.intCast_zmod_eq_zero_iff_dvd a n'

theorem exemple3 (a : ℤ) (n : ℕ) :
    (a : ZMod n) = 0 ↔ (n : ℤ) ∣ a := by
  exact ZMod.intCast_zmod_eq_zero_iff_dvd a n


-- EXERCICE 3

-- 3.a
-- Montrer qu'un entier est pair si et seulement si sa classe modulo 2 vaut zéro.

theorem exercice3a (k : ℤ) :
    Even k ↔ (k : ZMod 2) = 0 := by
  sorry


-- 3.b
-- Voici la version modulo 2 du résultat :
-- "le produit de deux entiers consécutifs est toujours pair".
-- Il suffit de vérifier les deux valeurs possibles de k.

theorem exercice3b (k : ZMod 2) :
    k * (k + 1) = 0 := by
  sorry


-- 3.c
-- Montrer maintenant la version originale :
-- "le produit de deux entiers consécutifs est toujours pair".
-- Indications : 'push_cast', 'norm_cast', 'exact_mod_cast' et 3.a, 3.b.

theorem exercice3c (k : ℤ) :
    Even (k * (k + 1)) := by
  sorry


-- COURS

-- Remarques finales en vrac.

-- A.
-- Notez que le même symbole '+' représente
-- des fonctions différentes selon le contexte :
#check fun (a b : ℕ) => a + b  -- ℕ → ℕ → ℕ
#check fun (a b : ℝ) => a + b  -- ℝ → ℝ → ℝ


-- B.
-- Le début du nom d'un théorème indique souvent le type concerné,
-- comme dans 'Nat.succ_ne_zero' pour ℕ, 'Int.mul_comm' pour ℤ
-- ou 'Real.exp_add' pour ℝ.


-- C.
-- 'simp' peut remplacer 'push_cast' ou 'exact_mod_cast'.
-- Exemple ci-dessous : 'simp [h]' remplace a par b + 1 sous la conversion,
-- puis réécrit la somme dans ℝ.

theorem exemple6c (a b : ℤ) (h : a = b + 1) :
    (a : ℝ) = (b : ℝ) + 1 := by
  simp [h]


-- D.
-- 'congrArg' permet aussi de transformer des égalités.
-- Ici y = x+1 (sur ℤ) en exp(y) = exp(x+1) (dans ℝ).

theorem exemple6d (x y : ℤ) (h : y = x + 1) :
    Real.exp (y : ℝ) = Real.exp (x + 1 : ℝ) := by
  have h' : (y : ℝ) = (x + 1 : ℝ) := by exact_mod_cast h
  let f (t : ℝ) : ℝ := Real.exp t
  have hf : f y = f (x + 1) := congrArg f h'
  unfold f at hf
  exact hf


-- E.
-- Évidemment, on ne peut transporter une affirmation que si elle
-- reste vraie après conversion.
-- Par exemple, 3 * 4 ≠ 0 dans ℤ. Vous ne pouvez pas transporter
-- cette inégalité dans 'ZMod 6' (car '(3 * 4 : ZMod 6) = 0').
