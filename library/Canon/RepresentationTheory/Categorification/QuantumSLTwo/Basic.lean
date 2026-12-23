import Canon.CategoryTheory.Bicategory.Linear.Graded
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Combinatorics.Quiver.Path

universe w v u

open CategoryTheory Bicategory GradedPreadditive

namespace KhovanovLauda

/-- The objects of `U*`: one weight `n` for each `n ∈ ℤ`. `Weight` is only the object set of
`U*`; the rest of the generators of `U*` is carried by `Gen`, `OneMorphism` and `Generators`,
not by `Weight`. The relations are stated only as predicates on `Generators`, and the degrees
only by `Generators.HasDegrees`. Missing from the module are the `ℤ`-linear quotient of 2-cells
on the generating 2-morphisms by those relations, and the envelope of shifted formal direct sums
with composition by concatenation and added shifts, and with translation.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The generators of U*').
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
def Weight : Type := ℤ

/-- The generating 1-morphisms of `U*`: `E n = 1_{n+2}E1_n : n → n+2` and
`F n = 1_nF1_{n+2} : n+2 → n`. These are the generating 1-morphisms `E1_n` and `F1_{n+2}` of
display (5.5); `E n` is indexed by its source `n`, and `F n` by its target `n`. The first entry
`1_n` of (5.5), the identity 1-morphism, is not an arrow here: it is rendered by
`Quiver.Path.nil`, the empty path. Shifts `{s}` and formal direct sums live in `OneMorphism`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The generators of U*').
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
inductive Gen : Weight → Weight → Type
  | E (n : ℤ) : Gen n (n + 2 : ℤ)
  | F (n : ℤ) : Gen (n + 2 : ℤ) n

/-- The quiver of weights and generating 1-morphisms; its paths are the words in `E`, `F`.
The identity `1_n` is `Quiver.Path.nil`, the empty path, and is not an arrow; shifts `{s}` and
formal direct sums live in `OneMorphism`. This quiver is only the 1-dimensional generating data,
not the 2-category `U*`. `Gen.F n` is indexed by its target `n`: it is the `F1_{n+2}` of (5.5).
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The generators of U*').
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
instance : Quiver Weight := ⟨Gen⟩

/-- A 1-morphism `n → m` of `U*`: a finite formal direct sum `⊕ᵢ wᵢ{sᵢ}` of translates of
words, given as the list of its summands, each a pair (word, shift); the empty list is the zero
1-morphism. A word is a path of the quiver of generating 1-morphisms, listed first arrow first:
its first arrow leaves `n` and is the rightmost letter of the printed word, and the empty path is
the identity `1_n`. The direct sum of two such sums is the concatenation of their lists; the
summands are kept in their listed order, so two sums that differ only by a permutation of their
summands are not identified. These lists stand for the objects of the hom-category `U*(n,m)`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The generators of U*').
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
def OneMorphism (n m : Weight) : Type := List (Quiver.Path n m × ℤ)

/-- The arrow convention: an `E`-strand points upward (`+1`), an `F`-strand downward (`-1`).
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered (p. 27).
Catalogue: qt-not-arrow-convention-for-e-and-f-in-string-diagrams. -/
def Gen.sign : {a b : Weight} → Gen a b → ℤ
  | _, _, .E _ => 1
  | _, _, .F _ => -1

/-- The region-labelling rule: the label left of a word's diagram, from the label `a` of the
rightmost region, crossing each strand right to left changes the label by `2 · sign`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The relations on U*', p. 29).
Catalogue: qt-not-dot-count-and-region-labelling-conventions-in-u-diagrams. -/
def regionLabel {a : Weight} : {b : Weight} → Quiver.Path a b → ℤ
  | _, .nil => (a : ℤ)
  | _, .cons p g => regionLabel p + 2 * g.sign

variable (B : Type u) [Bicategory.{w, v} B]

/-- The generators of `U*` realised in a 2-category `B`: weights `obj n`, 1-morphisms `E n`,
`F n`, dots `z_n`, `ẑ_n`, crossings `U_n`, `Û_n`, and the cups and caps `1_n ⇒ FE1_n`,
`EF1_{n+2} ⇒ 1_{n+2}`, `1_{n+2} ⇒ EF1_{n+2}`, `FE1_n ⇒ 1_n`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered (pp. 27-29).
Catalogue: qt-con-the-hom-categories-u-n-m-objects-and-generating-2-morphisms. -/
structure Generators where
  obj : ℤ → B
  E (n : ℤ) : obj n ⟶ obj (n + 2)
  F (n : ℤ) : obj (n + 2) ⟶ obj n
  dot (n : ℤ) : E n ⟶ E n
  dotF (n : ℤ) : F n ⟶ F n
  cross (n : ℤ) : E n ≫ E (n + 2) ⟶ E n ≫ E (n + 2)
  crossF (n : ℤ) : F (n + 2) ≫ F n ⟶ F (n + 2) ≫ F n
  cupEF (n : ℤ) : 𝟙 (obj n) ⟶ E n ≫ F n
  capFE (n : ℤ) : F n ≫ E n ⟶ 𝟙 (obj (n + 2))
  cupFE (n : ℤ) : 𝟙 (obj (n + 2)) ⟶ F n ≫ E n
  capEF (n : ℤ) : E n ≫ F n ⟶ 𝟙 (obj n)

namespace Generators

variable {B} (G : Generators B)

/-- A generating 1-morphism realised in `B`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered (pp. 27-29).
Catalogue: qt-con-the-hom-categories-u-n-m-objects-and-generating-2-morphisms. -/
def gen : {a b : Weight} → Gen a b → (G.obj a ⟶ G.obj b)
  | _, _, .E n => G.E n
  | _, _, .F n => G.F n

/-- The composite in `B` of the letters of a word (`𝟙` for the empty word);
used by `Canon.RepresentationTheory.Categorification.QuantumSLTwo.Symmetry`. -/
def word {a : Weight} : {b : Weight} → Quiver.Path a b → (G.obj a ⟶ G.obj b)
  | _, .nil => 𝟙 _
  | _, .cons p g => word p ≫ G.gen g

/-- The generators have Lauda's degrees: dots `2`, crossings `-2`, `1_n ⇒ FE1_n` and
`FE1_n ⇒ 1_n` degree `n + 1`, `1_m ⇒ EF1_m` and `EF1_m ⇒ 1_m` degree `1 - m`, in a graded
additive 2-category `B` (whiskering preserves degree, structure 2-cells have degree `0`).
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered (pp. 27-29).
Catalogue: qt-con-the-hom-categories-u-n-m-objects-and-generating-2-morphisms. -/
structure HasDegrees [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, GradedAdditive (a ⟶ b)]
    [IsGradedAdditive B] : Prop where
  dot_mem (n : ℤ) : G.dot n ∈ homDeg _ _ 2
  dotF_mem (n : ℤ) : G.dotF n ∈ homDeg _ _ 2
  cross_mem (n : ℤ) : G.cross n ∈ homDeg _ _ (-2)
  crossF_mem (n : ℤ) : G.crossF n ∈ homDeg _ _ (-2)
  cupEF_mem (n : ℤ) : G.cupEF n ∈ homDeg _ _ (n + 1)
  capEF_mem (n : ℤ) : G.capEF n ∈ homDeg _ _ (n + 1)
  cupFE_mem (n : ℤ) : G.cupFE n ∈ homDeg _ _ (1 - (n + 2))
  capFE_mem (n : ℤ) : G.capFE n ∈ homDeg _ _ (1 - (n + 2))

/-- The dot count convention: a dot labelled `m` is the `m`-fold vertical composite of `z_n`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The relations on U*', p. 29).
Catalogue: qt-not-dot-count-and-region-labelling-conventions-in-u-diagrams. -/
def dots (n : ℤ) : ℕ → (G.E n ⟶ G.E n)
  | 0 => 𝟙 _
  | m + 1 => dots n m ≫ G.dot n

/-- Biadjointness (5.6)-(5.7): `E n ⊣ F n` with unit `1_n ⇒ FE1_n` and counit
`EF1_{n+2} ⇒ 1_{n+2}`, and `F n ⊣ E n` with unit `1_{n+2} ⇒ EF1_{n+2}` and counit `FE1_n ⇒ 1_n`.
This is a predicate on a realisation in `B`, not a relation in a constructed `U*`.
Here `B` is any bicategory `[Bicategory.{w, v} B]`, possibly weak (not required strict);
no additive or graded structure on `B` is assumed.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered
  ('Biadjointness', equations 5.6-5.7).
Catalogue: qt-def-biadjointness-relations-for-e-and-f-in-u. -/
def Biadjoint : Prop :=
  ∀ n : ℤ, (∃ adj : G.E n ⊣ G.F n, adj.unit = G.cupEF n ∧ adj.counit = G.capFE n) ∧
    ∃ adj : G.F n ⊣ G.E n, adj.unit = G.cupFE n ∧ adj.counit = G.capEF n

/-- The adjunction `E n ⊣ F n` of a biadjoint family of generators.
Its unit is `G.cupEF n` and its counit is `G.capFE n`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered
  ('Biadjointness', equations 5.6-5.7).
Catalogue: qt-def-biadjointness-relations-for-e-and-f-in-u. -/
noncomputable def adjEF {G : Generators B} (h : G.Biadjoint) (n : ℤ) : G.E n ⊣ G.F n :=
  (h n).1.choose

/-- The adjunction `F n ⊣ E n` of a biadjoint family of generators.
Its unit is `G.cupFE n : 1_{n+2} ⇒ EF1_{n+2}` and its counit is
`G.capEF n : FE1_n ⇒ 1_n`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered
  ('Biadjointness', equations 5.6-5.7).
Catalogue: qt-def-biadjointness-relations-for-e-and-f-in-u. -/
noncomputable def adjFE {G : Generators B} (h : G.Biadjoint) (n : ℤ) : G.F n ⊣ G.E n :=
  (h n).2.choose

/-- Cyclicity of the dot (5.8): `E`, `F` are biadjoint and both duals of `z_n` (the mates under
`E ⊣ F` and under `F ⊣ E`) equal `ẑ_n`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered
  ('Duality for z_n and ẑ_n', equation 5.8).
Catalogue: qt-def-cyclicity-axiom-for-the-dot-generators-z-n-n. -/
def IsDotCyclic : Prop :=
  ∃ h : G.Biadjoint, ∀ n : ℤ, conjugateEquiv (adjEF h n) (adjEF h n) (G.dot n) = G.dotF n ∧
    (conjugateEquiv (adjFE h n) (adjFE h n)).symm (G.dot n) = G.dotF n

/-- Cyclicity of the crossing (5.9): `E`, `F` are biadjoint and both duals of `U_n` (mates under
the composite adjunctions `EE ⊣ FF` and `FF ⊣ EE`) equal `Û_n`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered
  ('Duality for U_n and Û_n', equation 5.9).
Catalogue: qt-def-cyclicity-axiom-for-the-generators-u-n-n. -/
def IsCrossCyclic : Prop :=
  ∃ h : G.Biadjoint, ∀ n : ℤ,
    conjugateEquiv ((adjEF h n).comp (adjEF h (n + 2))) ((adjEF h n).comp (adjEF h (n + 2)))
        (G.cross n) = G.crossF n ∧
      (conjugateEquiv ((adjFE h (n + 2)).comp (adjFE h n))
        ((adjFE h (n + 2)).comp (adjFE h n))).symm (G.cross n) = G.crossF n

variable [∀ a b : B, Preadditive (a ⟶ b)]

/-- The nilHecke axiom: on `EE1_n` with `χ₁` the left dot, `χ₂` the right dot and `u` the
crossing, `u² = 0`, `u χ₁ = 1 + χ₂ u`, `χ₁ u = 1 + u χ₂`, and on `EEE1_n` the braid relation,
in a locally additive 2-category `B` (whiskering is bilinear), as the action of `NH_a` on
`E^a 1_n` for every `a` requires.
See more: Lauda, A categorification of quantum sl(2), §5.2, eq. (5.11)-(5.13).
Catalogue: qt-def-nilhecke-action-axiom-in-u. -/
def NilHecke [IsLocallyAdditive B] : Prop :=
  ∀ n : ℤ, G.cross n ≫ G.cross n = 0 ∧
    G.E n ◁ G.dot (n + 2) ≫ G.cross n - G.cross n ≫ G.dot n ▷ G.E (n + 2) = 𝟙 _ ∧
    G.cross n ≫ G.E n ◁ G.dot (n + 2) - G.dot n ▷ G.E (n + 2) ≫ G.cross n = 𝟙 _ ∧
    (α_ _ _ _).hom ≫ G.E n ◁ G.cross (n + 2) ≫ (α_ _ _ _).inv ≫ G.cross n ▷ G.E (n + 2 + 2) ≫
        (α_ _ _ _).hom ≫ G.E n ◁ G.cross (n + 2) ≫ (α_ _ _ _).inv =
      G.cross n ▷ G.E (n + 2 + 2) ≫ (α_ _ _ _).hom ≫ G.E n ◁ G.cross (n + 2) ≫
        (α_ _ _ _).inv ≫ G.cross n ▷ G.E (n + 2 + 2)

/-- The counterclockwise bubble in region `n` with `m` dots: `1_n ⇒ FE1_n ⇒ FE1_n ⇒ 1_n`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered (p. 30, after equation 5.10).
Catalogue: qt-def-bubble-closed-dotted-circle. -/
def ccwBubble (n : ℤ) (m : ℕ) : 𝟙 (G.obj n) ⟶ 𝟙 (G.obj n) :=
  G.cupEF n ≫ G.dots n m ▷ G.F n ≫ G.capEF n

/-- The clockwise bubble in region `n + 2` with `m` dots: `1 ⇒ EF1_{n+2} ⇒ EF1_{n+2} ⇒ 1`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered (p. 30, after equation 5.10).
Catalogue: qt-def-bubble-closed-dotted-circle. -/
def cwBubble (n : ℤ) (m : ℕ) : 𝟙 (G.obj (n + 2)) ⟶ 𝟙 (G.obj (n + 2)) :=
  G.cupFE n ≫ G.F n ◁ G.dots n m ≫ G.capFE n

/-- Positivity of bubbles: a clockwise bubble in region `n` with `m < n - 1` dots and a
counterclockwise bubble in region `n` with `m < -n - 1` dots vanish.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered (just before eq. 5.11).
Catalogue: qt-def-positivity-of-bubbles-axiom. -/
def Positivity : Prop :=
  (∀ (n : ℤ) (m : ℕ), (m : ℤ) < n + 2 - 1 → G.cwBubble n m = 0) ∧
    ∀ (n : ℤ) (m : ℕ), (m : ℤ) < -n - 1 → G.ccwBubble n m = 0

end Generators

end KhovanovLauda
