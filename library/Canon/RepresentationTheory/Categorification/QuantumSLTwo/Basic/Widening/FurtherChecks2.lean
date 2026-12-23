import Canon.RepresentationTheory.Categorification.QuantumSLTwo.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

universe w v u

open CategoryTheory Bicategory

namespace KhovanovLauda.WordLetters

/-- The two letters of Lauda's words, `E` and `F`, without their weights.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
inductive Letter
  | E
  | F
  deriving DecidableEq

/-- The letter of a generating 1-morphism: `E` for `E n`, `F` for `F n`.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
def letter : {a b : Weight} → Gen a b → Letter
  | _, _, .E _ => .E
  | _, _, .F _ => .F

/-- The letters of a word in Lauda's print order, left to right: the path's last arrow is the
leftmost letter, and its first arrow, the one that leaves the source, is the rightmost letter.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
def pathLetters {a : Weight} : {b : Weight} → Quiver.Path a b → List Letter
  | _, .nil => []
  | _, .cons p g => letter g :: pathLetters p

/-- Reading from the right: the letters of `p` followed by `q` are those of `q`, then those of
`p`; the later part of a path stands to the left in print.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem pathLetters_comp {a b : Weight} (p : Quiver.Path a b) :
    ∀ {c : Weight} (q : Quiver.Path b c), pathLetters (p.comp q) = pathLetters q ++ pathLetters p
  | _, .nil => rfl
  | _, .cons q g => by
    simp only [Quiver.Path.comp_cons, pathLetters, pathLetters_comp p q, List.cons_append]

/-- The first arrow of a path, the one that leaves its source, is the rightmost printed letter.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem pathLetters_getLast_first {a b c : Weight} (g : Gen a b) (q : Quiver.Path b c) :
    (pathLetters ((Quiver.Path.nil.cons g : Quiver.Path a b).comp q)).getLast? =
      some (letter g) := by
  rw [pathLetters_comp]
  simp [pathLetters]

/-- A weight read as an integer.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
abbrev intOf (a : Weight) : ℤ := a

/-- Two generating 1-morphisms with the same source and the same letter are the same one, with
the same target.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem gen_eq_of_letter_eq :
    ∀ {c₁ c₂ d₁ d₂ : Weight} (g₁ : Gen c₁ d₁) (g₂ : Gen c₂ d₂),
      c₁ = c₂ → letter g₁ = letter g₂ → d₁ = d₂ ∧ HEq g₁ g₂
  | _, _, _, _, .E n, .E k, hc, _ => by
    obtain rfl : n = k := hc
    exact ⟨rfl, HEq.rfl⟩
  | _, _, _, _, .F n, .F k, hc, _ => by
    have hc' : (n : ℤ) + 2 = k + 2 := hc
    obtain rfl : n = k := by omega
    exact ⟨rfl, HEq.rfl⟩
  | _, _, _, _, .E _, .F _, _, h => by simp [letter] at h
  | _, _, _, _, .F _, .E _, _, h => by simp [letter] at h

/-- Two words from one source with the same letters are the same word, with the same target.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem eq_of_pathLetters_eq {a : Weight} :
    ∀ {b₁ b₂ : Weight} (p₁ : Quiver.Path a b₁) (p₂ : Quiver.Path a b₂),
      pathLetters p₁ = pathLetters p₂ →
        (⟨b₁, p₁⟩ : Σ b : Weight, Quiver.Path a b) = ⟨b₂, p₂⟩
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ _, h => by simp [pathLetters] at h
  | _, _, .cons _ _, .nil, h => by simp [pathLetters] at h
  | _, _, .cons p₁ g₁, .cons p₂ g₂, h => by
    simp only [pathLetters, List.cons.injEq] at h
    obtain ⟨hg, hp⟩ := h
    have hs := eq_of_pathLetters_eq p₁ p₂ hp
    cases hs
    obtain ⟨rfl, hg'⟩ := gen_eq_of_letter_eq g₁ g₂ rfl hg
    obtain rfl := eq_of_heq hg'
    rfl

/-- Every string of letters is the print of a word from any given source.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem exists_pathLetters_eq (a : Weight) :
    ∀ l : List Letter, ∃ x : Σ b : Weight, Quiver.Path a b, pathLetters x.2 = l
  | [] => ⟨⟨a, .nil⟩, rfl⟩
  | .E :: l => by
    obtain ⟨⟨b, p⟩, hp⟩ := exists_pathLetters_eq a l
    exact ⟨⟨_, p.cons (Gen.E b)⟩, by simp [pathLetters, letter, hp]⟩
  | .F :: l => by
    obtain ⟨⟨b, p⟩, hp⟩ := exists_pathLetters_eq a l
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, intOf b = k + 2 :=
      ⟨intOf b - 2, (Int.sub_add_cancel _ _).symm⟩
    exact ⟨⟨_, p.cons (Gen.F k)⟩, by simp [pathLetters, letter, hp]⟩

/-- The target of a word is its source plus twice the number of `E`s less the number of `F`s.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem target_eq_count {a : Weight} :
    ∀ {b : Weight} (p : Quiver.Path a b), intOf b =
      intOf a + 2 * (((pathLetters p).count .E : ℤ) - ((pathLetters p).count .F : ℤ))
  | _, .nil => by simp [pathLetters]
  | _, .cons p g => by
    have ih := target_eq_count p
    cases g <;> simp [intOf, pathLetters, letter] at ih ⊢ <;> omega

/-- Words from a source `n` correspond bijectively to strings of the letters `E`, `F`, read from
Lauda's right (the path's first arrow is the rightmost letter), and a word `n → m` has
`m = n + 2(#E - #F)`.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem pathLetters_bijective (a : Weight) :
    Function.Bijective (fun x : Σ b : Weight, Quiver.Path a b => pathLetters x.2) ∧
      ∀ {b : Weight} (p : Quiver.Path a b), intOf b =
        intOf a + 2 * (((pathLetters p).count .E : ℤ) - ((pathLetters p).count .F : ℤ)) :=
  ⟨⟨fun ⟨_, p₁⟩ ⟨_, p₂⟩ h => eq_of_pathLetters_eq p₁ p₂ h,
      exists_pathLetters_eq a⟩,
    target_eq_count⟩

/-- For fixed weights `n`, `m`, the words `n → m` correspond bijectively to the strings of the
letters `E`, `F`, read from Lauda's right, with `m = n + 2(#E - #F)`.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem pathLetters_target_bijective (a b : Weight) :
    Function.Bijective (fun p : Quiver.Path a b => (⟨pathLetters p, target_eq_count p⟩ :
      {l : List Letter // intOf b = intOf a + 2 * ((l.count .E : ℤ) - (l.count .F : ℤ))})) := by
  refine ⟨fun p₁ p₂ h => ?_, fun ⟨l, hl⟩ => ?_⟩
  · have hs := eq_of_pathLetters_eq p₁ p₂ (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj hs).2
  · obtain ⟨⟨b', p⟩, hp⟩ := exists_pathLetters_eq a l
    have ht := target_eq_count p
    rw [hp] at ht
    obtain rfl : b' = b := ht.trans hl.symm
    exact ⟨p, Subtype.ext hp⟩

variable {B : Type u} [Bicategory.{w, v} B] (G : Generators B)

/-- The realisation of a composite word is the composite of the realisations, up to the
associators and unitors of `B`: the path's earlier part is the earlier factor of `≫`.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
def wordCompIso {a b : Weight} (p : Quiver.Path a b) :
    ∀ {c : Weight} (q : Quiver.Path b c), G.word (p.comp q) ≅ G.word p ≫ G.word q
  | _, .nil => (ρ_ (G.word p)).symm
  | _, .cons q g => whiskerRightIso (wordCompIso p q) (G.gen g) ≪≫ α_ _ _ _

/-- In a strict 2-category the realisation of a composite word is the composite of the
realisations, in diagrammatic order.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem word_comp [Bicategory.Strict B] {a b : Weight} (p : Quiver.Path a b) :
    ∀ {c : Weight} (q : Quiver.Path b c), G.word (p.comp q) = G.word p ≫ G.word q
  | _, .nil => (Bicategory.Strict.comp_id _).symm
  | _, .cons q g => by
    change G.word (p.comp q) ≫ G.gen g = G.word p ≫ (G.word q ≫ G.gen g)
    rw [word_comp p q, Bicategory.Strict.assoc]

/-- In a strict 2-category a word whose first arrow is `g` realises to `gen g` followed by the
rest: the rightmost printed letter is the first factor of `≫`.
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem word_first_comp [Bicategory.Strict B] {a b c : Weight} (g : Gen a b)
    (q : Quiver.Path b c) :
    G.word ((Quiver.Path.nil.cons g : Quiver.Path a b).comp q) = G.gen g ≫ G.word q := by
  rw [word_comp]
  change (𝟙 _ ≫ G.gen g) ≫ G.word q = _
  rw [Bicategory.Strict.id_comp]

end KhovanovLauda.WordLetters
