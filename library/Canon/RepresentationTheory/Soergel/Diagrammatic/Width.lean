import Canon.RepresentationTheory.Soergel.Diagrammatic.Graph
import Canon.RepresentationTheory.Soergel.Diagrammatic.JonesWenzl
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

universe u v

open CategoryTheory

namespace TemperleyLieb

variable (R : Type*) [CommRing R] (x y : R) (n : ℕ)

/-- The relations of the two-colored Temperley–Lieb algebra on `n` strands on the free algebra
on `gen i = e_{i+1}` (`i < n − 1`): the circle closed by `e_{i+1}` is `−x` for even `i` and `−y`
for odd `i`; `e_i e_j e_i = e_i` for `|i − j| = 1`; `e_i e_j = e_j e_i` for `|i − j| ≥ 2`.
See more: Elias–Williamson, Soergel calculus, §5.2, prose.
Catalogue: rt-def-two-colored-temperley-lieb-algebra. -/
inductive TwoColoredRel : FreeAlgebra R (Fin (n - 1)) → FreeAlgebra R (Fin (n - 1)) → Prop
  | sq (i : Fin (n - 1)) : TwoColoredRel (FreeAlgebra.ι R i * FreeAlgebra.ι R i)
      (-(if i.val % 2 = 0 then x else y) • FreeAlgebra.ι R i)
  | adj (i j : Fin (n - 1)) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
      TwoColoredRel (FreeAlgebra.ι R i * FreeAlgebra.ι R j * FreeAlgebra.ι R i) (FreeAlgebra.ι R i)
  | comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
      TwoColoredRel (FreeAlgebra.ι R i * FreeAlgebra.ι R j) (FreeAlgebra.ι R j * FreeAlgebra.ι R i)

/-- The two-colored Temperley–Lieb algebra `2TL_n` over `R` (`x`-flavor): the `R`-algebra
presented by the cap–cup generators and `TwoColoredRel`. Its regions are 2-colored, the leftmost
region having the colour whose circle is `−y`; the other flavor is `TwoColored R y x n`.
See more: Elias–Williamson, Soergel calculus, §5.2, prose.
Catalogue: rt-def-two-colored-temperley-lieb-algebra. -/
abbrev TwoColored : Type _ := RingQuot (TwoColoredRel R x y n)

variable {R x y n}

/-- The generator `e_{i+1}` of `2TL_n`, the cap–cup diagram on strands `i + 1` and `i + 2`.
See more: Elias–Williamson, Soergel calculus, §5.2, prose.
Catalogue: rt-def-two-colored-temperley-lieb-algebra. -/
def TwoColored.gen (i : Fin (n - 1)) : TwoColored R x y n :=
  RingQuot.mkAlgHom R _ (FreeAlgebra.ι R i)

end TemperleyLieb

namespace CategoryTheory.StringDiagram

variable {ι : Type u} {Box : List ι → List ι → Type v} {a b : List ι}

/-- The widths of a diagram: the number of strands at each level, bottom to top.
See more: Elias–Williamson, Soergel calculus, §7.1, unnumbered.
Catalogue: rt-def-width-maxwidth-soergel-graph. -/
def widths (d : StringDiagram Box a b) : List ℕ := d.levels.map List.length

/-- The maxwidth: the maximal width attained.
See more: Elias–Williamson, Soergel calculus, §7.1, unnumbered.
Catalogue: rt-def-width-maxwidth-soergel-graph. -/
def maxWidth (d : StringDiagram Box a b) : ℕ := d.widths.foldr max 0

/-- The initial width: the number of strands on the bottom boundary.
See more: Elias–Williamson, Soergel calculus, p. 44-45, prose.
Catalogue: rt-con-negative-positive-decomposition-initial-width-crossingless-m. -/
def initialWidth (_d : StringDiagram Box a b) : ℕ := a.length

/-- The minimal width reached, the length of the narrowest object the diagram factors through.
See more: Elias–Williamson, Soergel calculus, p. 44-45, prose.
Catalogue: rt-con-negative-positive-decomposition-initial-width-crossingless-m. -/
def minWidth (d : StringDiagram Box a b) : ℕ := d.widths.foldr min a.length

end CategoryTheory.StringDiagram

namespace CoxeterMatrix

variable {B : Type u} {M : CoxeterMatrix B} {R : Type v}

/-- Whether a piece is an end dot (a dot on the top end of its edge).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-boundary-dot. -/
def GraphPiece.isEndDot {a b : List B} : M.GraphPiece R a b → Bool
  | .endDot _ => true
  | _ => false

/-- Whether a piece is a start dot (a dot on the bottom end of its edge).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-double-dot. -/
def GraphPiece.isStartDot {a b : List B} : M.GraphPiece R a b → Bool
  | .startDot _ => true
  | _ => false

/-- The edge at bottom position `p` runs up, past no vertex (boxes lie in regions), into a dot.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
See more: Elias–Williamson, Soergel calculus, p. 38, prose.
Catalogue: rt-def-boundary-dot. -/
def PlanarGraph.IsBottomBoundaryDot : {a b : List B} → M.PlanarGraph R a b → ℕ → Prop
  | _, _, .id _, _ => False
  | _, _, @StringDiagram.layer _ _ l s t f _ _ rest, p =>
    if p < l.length then IsBottomBoundaryDot rest p
    else if p < l.length + s.length then f.isEndDot = true
    else IsBottomBoundaryDot rest (p + t.length - s.length)

/-- The edge at top position `p` is a top boundary dot: a bottom boundary dot of the flipped graph.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
See more: Elias–Williamson, Soergel calculus, p. 38, prose.
Catalogue: rt-def-boundary-dot. -/
def PlanarGraph.IsTopBoundaryDot {a b : List B} (d : M.PlanarGraph R a b) (p : ℕ) : Prop :=
  d.adjoint.IsBottomBoundaryDot p

/-- A graph has a double dot: a start dot whose edge runs up, past no vertex, into an end dot.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-double-dot. -/
def PlanarGraph.HasDoubleDot : {a b : List B} → M.PlanarGraph R a b → Prop
  | _, _, .id _ => False
  | _, _, .layer l f _ rest .. =>
    (f.isStartDot = true ∧ PlanarGraph.IsBottomBoundaryDot rest l.length) ∨ HasDoubleDot rest

/-- The edge of colour `c` between the strands `l` and `r`, broken: an end dot, then a start dot.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (cf. (3.16)).
Catalogue: rt-def-breaking-edge. -/
def PlanarGraph.brokenEdge (l : List B) (c : B) (r : List B) :
    M.PlanarGraph R (l ++ [c] ++ r) (l ++ [c] ++ r) :=
  .layer l (.endDot c) r (.layer l (.startDot c) r (.id _))

/-- The graph `d₁ ≫ d₂` with the edge crossing the cut at position `|l|` broken.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (cf. (3.16)).
Catalogue: rt-def-breaking-edge. -/
def PlanarGraph.breakEdge {a b l r : List B} {c : B} (d₁ : M.PlanarGraph R a (l ++ [c] ++ r))
    (d₂ : M.PlanarGraph R (l ++ [c] ++ r) b) : M.PlanarGraph R a b :=
  d₁.comp ((brokenEdge l c r).comp d₂)

/-- The sign of a piece, the change of width read bottom to top: `.gt` positive (start dot,
split, cup), `.eq` neutral (`2m_st`-valent vertex, box), `.lt` negative (end dot, merge, cap).
See more: Elias–Williamson, Soergel calculus, §7.1, unnumbered.
Catalogue: rt-def-positive-neutral-negative-generators. -/
def GraphPiece.sign {a b : List B} (_ : M.GraphPiece R a b) : Ordering := compare b.length a.length

/-- The negative height: the number of negative generators used.
See more: Elias–Williamson, Soergel calculus, §7.1, unnumbered.
Catalogue: rt-def-negative-height-positive-height. -/
def PlanarGraph.negativeHeight : {a b : List B} → M.PlanarGraph R a b → ℕ
  | _, _, .id _ => 0
  | _, _, .layer _ f _ rest .. => (if f.sign = .lt then 1 else 0) + negativeHeight rest

/-- The positive height: the number of positive generators used.
See more: Elias–Williamson, Soergel calculus, §7.1, unnumbered.
Catalogue: rt-def-negative-height-positive-height. -/
def PlanarGraph.positiveHeight : {a b : List B} → M.PlanarGraph R a b → ℕ
  | _, _, .id _ => 0
  | _, _, .layer _ f _ rest .. => (if f.sign = .gt then 1 else 0) + positiveHeight rest

/-- A graph is non-negative: it uses only positive and neutral generators.
See more: Elias–Williamson, Soergel calculus, §7.1, unnumbered.
Catalogue: rt-def-negative-positive-graph. -/
def PlanarGraph.IsNonNegative : {a b : List B} → M.PlanarGraph R a b → Prop
  | _, _, .id _ => True
  | _, _, .layer _ f _ rest .. => f.sign ≠ .lt ∧ IsNonNegative rest

/-- A graph is negative-positive: non-positive generators, then non-negative ones (bottom to top).
See more: Elias–Williamson, Soergel calculus, §7.1, unnumbered.
Catalogue: rt-def-negative-positive-graph. -/
def PlanarGraph.IsNegativePositive : {a b : List B} → M.PlanarGraph R a b → Prop
  | _, _, .id _ => True
  | _, _, .layer _ f _ rest .. =>
    if f.sign = .gt then PlanarGraph.IsNonNegative rest else IsNegativePositive rest

/-- Strictly negative-positive: negative-positive, and the width shrinks non-trivially, below
both the bottom and the top width (so both halves carry a non-neutral generator).
See more: Elias–Williamson, Soergel calculus, §7.1, unnumbered.
Catalogue: rt-def-negative-positive-graph. -/
def PlanarGraph.IsStrictlyNegativePositive {a b : List B} (d : M.PlanarGraph R a b) : Prop :=
  d.IsNegativePositive ∧ d.minWidth < a.length ∧ d.minWidth < b.length

variable {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h]
  [Module.Finite k h] {P : M.Realization k h}
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- A negative-positive decomposition of `φ : B_a ⟶ B_b`: a `k`-linear combination of
negative-positive Soergel graphs whose evaluation is `φ`.
See more: Elias–Williamson, Soergel calculus, §7.1, unnumbered.
Catalogue: rt-def-negative-positive-decomposition. -/
structure NegativePositiveDecomposition (G : P.SoergelGenerators C) {a b : List B}
    (φ : StringDiagram.tensorWord G.obj a ⟶ StringDiagram.tensorWord G.obj b) where
  /-- The coefficients of the Soergel graphs. -/
  coeff : M.SoergelGraph (SymmetricAlgebra k (Module.Dual k h)) a b →₀ k
  /-- Every graph in the combination is negative-positive. -/
  isNegativePositive : ∀ d ∈ coeff.support, d.1.IsNegativePositive
  /-- The combination evaluates to `φ`. -/
  sum_eval : coeff.sum (fun d c ↦ c • d.1.eval G) = φ

end CoxeterMatrix
