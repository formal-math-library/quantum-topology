import Canon.RepresentationTheory.Soergel.Diagrammatic.Basic
import Canon.RepresentationTheory.Soergel.Diagrammatic.Standard
import Mathlib.Combinatorics.Quiver.Path.Vertices

open CategoryTheory MonoidalCategory
open CoxeterSystem (braidWord)

namespace CoxeterSystem

variable {B : Type*}

/-- The colouring of `S = {s_i}_{i ∈ B}` by an injective assignment of colours `c : B ↪ Col`
encodes the Bott–Samelson bimodule `BS(x)` of `x = s_{i₁} ⋯ s_{iₘ}` as the sequence of
coloured dots `c(i₁), …, c(iₘ)` ordered on a line.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
Catalogue: rt-not-coloring-simple-reflections. -/
def coloredDots {Col : Type*} (c : B ↪ Col) (x : List B) : List Col := x.map c

end CoxeterSystem

namespace CoxeterMatrix

/-- Colour `j` is far apart from the colours `I` of a picture (type `A`, colours `Fin n`):
`|i - j| > 1` for every `i ∈ I`; for `I = {i}` this is `|i - j| > 1`, for `I = {i, i + 1}` it is
`j < i - 1` or `j > i + 2`; every colour is far apart from the empty picture.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.4, prose.
Catalogue: rt-not-color-convention-strand-labels-far-apart-indices. -/
def IsFarApart {n : ℕ} (I : Set (Fin n)) (j : Fin n) : Prop := ∀ i ∈ I, 1 < |(j : ℤ) - i|

end CoxeterMatrix

namespace Quiver.Path

/-- A complete path: a path that passes through every vertex of the quiver.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Definition 5.
Catalogue: rt-def-complete-path-graph. -/
def IsComplete {V : Type*} [Quiver V] {a b : V} (p : Path a b) : Prop := ∀ v, v ∈ p.vertices

end Quiver.Path

namespace CoxeterMatrix.Realization.SoergelGenerators

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {C : Type*}
  [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C] (G : P.SoergelGenerators C)

/-- `B_{a m b} ≅ (B_a ⊗ B_m) ⊗ B_b`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §6.3, unnumbered (p. 41, prose).
Catalogue: rt-def-path-morphism-reduced-expression-taking-simple-reflection-ri. -/
def wordAppendIso₃ (a m b : List B) :
    G.wordObj (a ++ m ++ b) ≅ (G.wordObj a ⊗ G.wordObj m) ⊗ G.wordObj b :=
  G.wordAppendIso (a ++ m) b ≪≫ whiskerRightIso (G.wordAppendIso a m) _

variable {W : Type*} [Group W] {cs : CoxeterSystem M W} {w : W}

/-- The morphism of an arrow `x → y` of `Rex(w)`, a braid move `a (s t ⋯) b ↦ a (t s ⋯) b`:
`id_{B_a} ⊗ f_st ⊗ id_{B_b} : B_a B_{st⋯} B_b → B_a B_{ts⋯} B_b`, `f_st` the
`2m_st`-valent vertex.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §6.3, unnumbered (p. 41, prose).
Catalogue: rt-def-path-morphism-reduced-expression-taking-simple-reflection-ri. -/
def braidMoveHom {x y : cs.RexGraph w} (e : x ⟶ y) :
    G.wordObj x.word ⟶ G.wordObj y.word :=
  eqToHom (by exact congrArg G.wordObj (Subtype.property e).1.symm) ≫
    (G.wordAppendIso₃ (Subtype.val e).pre (braidWord M (Subtype.val e).s (Subtype.val e).t)
      (Subtype.val e).post).hom ≫
    (G.wordObj (Subtype.val e).pre ◁ G.vertex (Subtype.val e).s (Subtype.val e).t
      (Subtype.val e).ne (Subtype.val e).finite) ▷ G.wordObj (Subtype.val e).post ≫
    (G.wordAppendIso₃ (Subtype.val e).pre (braidWord M (Subtype.val e).t (Subtype.val e).s)
      (Subtype.val e).post).inv ≫
    eqToHom (by exact congrArg G.wordObj (Subtype.property e).2)

/-- The path morphism `f(p) : B_x → B_y` of a path `p` from `x` to `y` in `Rex(w)`: the
composite, in order, of the morphisms of its braid moves (the identity for the empty path).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §6.3, unnumbered (p. 41, prose).
Catalogue: rt-def-path-morphism-reduced-expression-taking-simple-reflection-ri. -/
def pathMorphism {x : cs.RexGraph w} : ∀ {y : cs.RexGraph w}, Quiver.Path x y →
    (G.wordObj x.word ⟶ G.wordObj y.word)
  | _, .nil => 𝟙 _
  | _, .cons p e => pathMorphism p ≫ G.braidMoveHom e

/-- `f : B_x → B_y` is a path morphism from `x` taking `s` to the right: `y` ends in `s` and
`f = f(p)` for a path `p` from `x` to `y` in `Rex(w)` (such paths exist exactly when `ws < w`).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §6.3, unnumbered (p. 41, prose).
Catalogue: rt-def-path-morphism-reduced-expression-taking-simple-reflection-ri. -/
def IsPathMorphismTakingRight (x : cs.RexGraph w) (s : B) {y : cs.RexGraph w}
    (f : G.wordObj x.word ⟶ G.wordObj y.word) : Prop :=
  y.word.getLast? = some s ∧ ∃ p : Quiver.Path x y, G.pathMorphism p = f

end CoxeterMatrix.Realization.SoergelGenerators
