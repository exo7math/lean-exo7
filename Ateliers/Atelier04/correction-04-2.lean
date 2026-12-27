import Mathlib

/-!
# Correction 04 — Arithmétique I
## Partie 2 : Pour tout

[Vidéo du cours](https://youtu.be/KqmeagFT2Lk)

Correction de `atelier-04-2.lean`.
-/

-- EXERCICE 1

-- 1.a Montrer que pour tout réel x, exp(2 * x) = exp(x)^2.
-- Indication : utiliser 'Real.exp_add'.

-- CORRECTION
theorem exercice1a :
    ∀ x : ℝ, Real.exp (2 * x) = (Real.exp x) ^ 2 := by
  intro x
  rw [two_mul]  -- 2 * x = x + x
  rw [Real.exp_add]  -- exp(x + x) = exp(x) * exp(x)
  rw [pow_two]  -- u * u = u ^ 2

-- 1.b Montrer que, quels que soient les réels a et b,
-- on a a ^ 2 + 2 * b ^ 2 + 2 * a * b ≥ 0.
-- Astuce : reconnaître (a + b)^2 dans le terme de gauche.

-- Remarque : utilisez la forme de votre choix :
-- '∀ a : ℝ, ∀ b : ℝ' c'est comme '∀ a b : ℝ'.

-- CORRECTION
theorem exercice1b :
    ∀ a : ℝ, ∀ b : ℝ, a ^ 2 + 2 * b ^ 2 + 2 * a * b ≥ 0 := by
  intro a
  intro b
  have h1 : a ^ 2 + 2 * b ^ 2 + 2 * a * b = (a + b) ^ 2 + b ^ 2 := by ring
  nlinarith

-- 1.c Montrer que pour tout entier n, si n est impair, alors n^2 est impair.

-- CORRECTION
theorem exercice1c :
    ∀ n : ℤ, Odd n → Odd (n ^ 2) := by
  -- On introduit la variable n :
  intro n
  -- On introduit maintenant l'hypothèse "n impair" :
  intro hn
  -- On rend cette hypothèse explicite : n = 2 * k + 1.
  rw [Odd] at hn
  obtain ⟨k, hk⟩ := hn
  -- Il faut montrer "n^2 impair".
  have h1 : n ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by
    rw [hk]
    ring
  rw [Odd]
  use 2 * k ^ 2 + 2 * k


-- EXERCICE 2

-- 2.a
-- CORRECTION
theorem exercice2a (f g : ℤ → ℤ)
    (h : ∀ x : ℤ, f (x ^ 3) ≥ (g (x)) ^ 2) :
    f (8) ≥ 0 := by
  have hh := h 2
  norm_num at hh
  -- 'nlinarith' permettrait aussi de conclure.
  have hhh : (g (2)) ^ 2 ≥ 0 := by exact sq_nonneg (g (2))
  linarith

-- 2.b
-- CORRECTION
theorem execice2b (f : ℤ → ℤ)
    (h : ∀ x y : ℤ, f (x + y) = f (x) + f (y)) :
    f (0) = 0 := by
  have hh := h 0 0
  norm_num at hh
  exact hh


-- EXERCICE 3
-- Si a divise tous les produits de deux entiers consécutifs,
-- alors a divise tous les entiers de la forme 2 * m.

-- Ici, réfléchissez sur une feuille à ce que peut valoir a,
-- en prenant des n très simples...

-- CORRECTION
theorem exercice3 (a : ℤ)
    (h : ∀ n : ℤ, a ∣ n * (n + 1)) :
    ∀ m : ℤ, a ∣ 2 * m := by
  intro m
  have hh := h 1
  norm_num at hh
  obtain ⟨k, hk⟩ := hh
  -- hk : 2 = a * k
  rw [dvd_def]
  use k * m
  rw [hk]
  ring

-- Option : sous la même hypothèse, donner un énoncé mathématique
-- beaucoup plus convaincant.

-- CORRECTION
-- Si pour tout entier n, a divise n * (n + 1),
-- alors a est nécessairement parmi -2, -1, 0, 1, 2.
-- En effet, pour n = 1, a divise 1 * (1 + 1) = 2.
-- En fait, 0 ne convient pas, car 0 ne divise pas 2.

theorem exercice3option (a : ℤ)
    (h : ∀ n : ℤ, a ∣ n * (n + 1)) :
    a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by
  have ha : a ∣ (2 : ℤ) := by
    have hh := h 1
    norm_num at hh
    exact hh
  -- Tout diviseur de 2 est compris entre -2 et 2.
  have hneg : -a ∣ (2 : ℤ) := (Int.neg_dvd).2 ha
  have h1 : a ≤ 2 := Int.le_of_dvd (by norm_num) ha
  have h2 : -a ≤ 2 := Int.le_of_dvd (by norm_num) hneg
  omega


-- EXERCICE 4
-- Quand on a deux quantificateurs, il faut bien faire attention à leur ordre.
-- On peut changer l'ordre de deux quantificateurs, sauf dans un cas précis.

-- 4.a Trouvez ce cas !
-- 4.b (Optionnel.) Pour les autres cas, démontrez que l'interversion est valide
-- (plus difficile).

-- CORRECTION
-- Le cas qui ne marche pas est "pour tout/il existe" : exercice 4.c.

-- Intervertir deux "pour tout"
theorem exercice4a (P : ℝ → ℝ → Prop)
    (h : ∀ x : ℝ, ∀ y : ℝ, P x y) :
    ∀ y : ℝ, ∀ x : ℝ, P x y := by
  intro y x
  exact h x y

-- Intervertir deux "il existe"
theorem exercice4b (P : ℝ → ℝ → Prop)
    (h : ∃ x : ℝ, ∃ y : ℝ, P x y) :
    ∃ y : ℝ, ∃ x : ℝ, P x y := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hxy⟩ := hx
  -- obtain ⟨x, y, hxy⟩ := h  -- en une ligne
  use y
  use x

-- Intervertir "pour tout/il existe"
-- L'énoncé de l'exercice 4.c est faux.
-- Contre-exemple P(x, y) : "y > x + 1"
-- Pour tout x réel, il existe y > x + 1 : il suffit de prendre y = x + 2.
-- Mais il n'existe pas un y qui marche pour tous les x.
-- Pour le voir, il suffit de prendre x = y.

theorem contre_exemple4c :
    (∀ x : ℝ, ∃ y : ℝ, y > x + 1) ∧
      ¬ (∃ y : ℝ, ∀ x : ℝ, y > x + 1) := by
  constructor
  · intro x
    use x + 2
    linarith
  · intro h
    obtain ⟨y, hy⟩ := h
    have hh := hy y
    linarith

-- Intervertir "il existe/pour tout"
theorem exercice4d (P : ℝ → ℝ → Prop)
    (h : ∃ x : ℝ, ∀ y : ℝ, P x y) :
    ∀ y : ℝ, ∃ x : ℝ, P x y := by
  obtain ⟨x, hx⟩ := h
  intro y
  use x
  exact hx y
