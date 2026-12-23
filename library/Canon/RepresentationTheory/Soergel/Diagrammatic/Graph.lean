import Canon.RepresentationTheory.Soergel.Diagrammatic.Generators
import Canon.RepresentationTheory.Soergel.Bimodule.Monoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

universe u v

open CategoryTheory MonoidalCategory
open CoxeterSystem (braidWord)

namespace CategoryTheory.StringDiagram

variable {ι : Type u} {Box : List ι → List ι → Type v}

/-- The words at the levels of a diagram, bottom to top: the source of each layer, then the top.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose), p. 34.
Catalogue: rt-def-colored-graphs-boundary-planar-strip. -/
def levels : {a b : List ι} → StringDiagram Box a b → List (List ι)
  | _, _, .id a => [a]
  | _, _, @layer _ _ l s _ _ r _ rest => (l ++ s ++ r) :: levels rest

/-- The shape `(|l|, |s|, |t|)` of each layer `l ⊗ (f : s → t) ⊗ r`, bottom to top.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose), p. 34.
Catalogue: rt-def-colored-graphs-boundary-planar-strip. -/
def shapes : {a b : List ι} → StringDiagram Box a b → List (ℕ × ℕ × ℕ)
  | _, _, .id _ => []
  | _, _, @layer _ _ l s t _ _ _ rest => (l.length, s.length, t.length) :: shapes rest

/-- The regions into which a diagram divides the strip: classes of gaps `(i, j)` (the `j`-th of
the `n + 1` gaps between the `n` strands of level `i`), where the layer above level `i` keeps a
gap left of its piece, moves a gap right of it by `|t| - |s|`, and ends (begins) the gaps between
its inputs (outputs).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose), p. 34.
Catalogue: rt-def-colored-graphs-boundary-planar-strip. -/
def Region {a b : List ι} (d : StringDiagram Box a b) : Type :=
  Quot fun p q : {p : ℕ × ℕ // ∃ w ∈ d.levels[p.1]?, p.2 ≤ w.length} ↦
    ∃ n i o, d.shapes[p.1.1]? = some (n, i, o) ∧ q.1.1 = p.1.1 + 1 ∧
      (p.1.2 ≤ n ∧ q.1.2 = p.1.2 ∨ n + i ≤ p.1.2 ∧ q.1.2 + i = p.1.2 + o)

/-- The lefthand region (containing `-∞`): the gap left of every strand at the bottom.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose), p. 34.
Catalogue: rt-def-colored-graphs-boundary-planar-strip. -/
def leftRegion {a b : List ι} (d : StringDiagram Box a b) : d.Region :=
  Quot.mk _ ⟨(0, 0), a, by cases d <;> exact rfl, Nat.zero_le _⟩

/-- The righthand region (containing `+∞`): the gap right of every strand at the bottom.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose), p. 34.
Catalogue: rt-def-colored-graphs-boundary-planar-strip. -/
def rightRegion {a b : List ι} (d : StringDiagram Box a b) : d.Region :=
  Quot.mk _ ⟨(0, a.length), a, by cases d <;> exact rfl, le_rfl⟩

/-- A diagram has a boundary if it has a boundary line: its bottom or top word is non-empty.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose), p. 34.
Catalogue: rt-def-colored-graphs-boundary-planar-strip. -/
def HasBoundary {a b : List ι} (_d : StringDiagram Box a b) : Prop := a ≠ [] ∨ b ≠ []

/-- The object of a word as a right fold, `(l.map obj).foldr (· ⊗ ·) (𝟙_ C)` (the boundary of the
`2m_st`-valent vertex in `SoergelGenerators`), is `tensorWord obj l`.
See more: Elias–Williamson, *Soergel calculus*, §7.1, unnumbered, p. 70.
Catalogue: rt-def-soergel-graph.
Definition obligation of `CoxeterMatrix.GraphPiece.eval` (the cast of the vertex). -/
theorem foldr_map_tensor_eq_tensorWord {C : Type*} [Category C] [MonoidalCategory C]
    (obj : ι → C) (l : List ι) : (l.map obj).foldr (· ⊗ ·) (𝟙_ C) = tensorWord obj l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (obj x ⊗ ·) ih

end CategoryTheory.StringDiagram

namespace CoxeterMatrix

variable {B : Type u} (M : CoxeterMatrix B) (R : Type v)

/-- The pieces of a graph coloured by `S`, with their bottom and top colour words: start and end
dots, merging and splitting trivalent vertices, the `2m_st`-valent vertex (`s ≠ t`, `m_st < ∞`;
Elias–Khovanov's 4- and 6-valent vertices are `m_st = 2, 3`), a box `f ∈ R`, and the cup and cap,
turning points of an edge (a horizontal line coloured `s` stands for one of them).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose), p. 34.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Remark 3.3.
Catalogue: rt-def-colored-graphs-boundary-planar-strip,
rt-not-side-boundary-diagrams-horizontal-line-shorthand. -/
inductive GraphPiece : List B → List B → Type (max u v)
  | startDot (s : B) : GraphPiece [] [s]
  | endDot (s : B) : GraphPiece [s] []
  | merge (s : B) : GraphPiece [s, s] [s]
  | split (s : B) : GraphPiece [s] [s, s]
  | vertex (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) :
      GraphPiece (braidWord M s t) (braidWord M t s)
  | poly (f : R) : GraphPiece [] []
  | cup (s : B) : GraphPiece [] [s, s]
  | cap (s : B) : GraphPiece [s, s] []

/-- A coloured graph with boundary in the planar strip, in Morse position: a string diagram of
pieces from the bottom word `a` to the top word `b`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose), p. 34.
Catalogue: rt-def-colored-graphs-boundary-planar-strip. -/
abbrev PlanarGraph (a b : List B) : Type (max u v) := StringDiagram (M.GraphPiece R) a b

variable {M R}

/-- Whether a piece is a polynomial box.
See more: Elias–Williamson, *Soergel calculus*, §7.1, unnumbered, p. 70.
Catalogue: rt-def-height-soergel-graph. -/
def GraphPiece.isPoly {a b : List B} : M.GraphPiece R a b → Bool
  | .poly _ => true
  | _ => false

/-- Whether a piece is a cup or a cap (a horizontal tangent).
See more: Elias–Williamson, *Soergel calculus*, §7.1, unnumbered, p. 70.
Catalogue: rt-def-soergel-graph. -/
def GraphPiece.isTurn {a b : List B} : M.GraphPiece R a b → Bool
  | .cup _ | .cap _ => true
  | _ => false

/-- A planar graph has no horizontal tangent: none of its layers is a cup or a cap.
See more: Elias–Williamson, *Soergel calculus*, §7.1, unnumbered, p. 70.
Catalogue: rt-def-soergel-graph. -/
def PlanarGraph.HasNoTurn : {a b : List B} → M.PlanarGraph R a b → Prop
  | _, _, .id _ => True
  | _, _, .layer _ f _ rest .. => f.isTurn = false ∧ HasNoTurn rest

variable (M R) in
/-- A Soergel graph: an embedded graph without horizontal tangents, i.e. a product of generators
(dots, trivalent and `2m_st`-valent vertices, polynomials) tensored with identities.
See more: Elias–Williamson, *Soergel calculus*, §7.1, unnumbered, p. 70.
Catalogue: rt-def-soergel-graph. -/
abbrev SoergelGraph (a b : List B) : Type (max u v) := {d : M.PlanarGraph R a b // d.HasNoTurn}

/-- The number of layers of a planar graph that are not polynomial boxes.
See more: Elias–Williamson, *Soergel calculus*, §7.1, unnumbered, p. 70.
Catalogue: rt-def-height-soergel-graph. -/
def PlanarGraph.height : {a b : List B} → M.PlanarGraph R a b → ℕ
  | _, _, .id _ => 0
  | _, _, .layer _ f _ rest .. => (bif f.isPoly then 0 else 1) + height rest

/-- The height of a Soergel graph: the number of generators it is a product of, ignoring the
polynomials.
See more: Elias–Williamson, *Soergel calculus*, §7.1, unnumbered, p. 70.
Catalogue: rt-def-height-soergel-graph. -/
def SoergelGraph.height {a b : List B} (d : M.SoergelGraph R a b) : ℕ := d.1.height

section Eval

variable {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h]
  [Module.Finite k h] {P : M.Realization k h}
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (G : P.SoergelGenerators C)

/-- The morphism a piece denotes, between the objects `tensorWord G.obj` of its boundary words
(`B_{s₁} ⊗ (⋯ ⊗ (B_{sₙ} ⊗ 𝟙))`): the dots, merge and split are `G.startDot`, `G.endDot`,
`G.merge`, `G.split` composed with right unitors, the vertex of `(s, t)` is `G.vertex s t`
through `foldr_map_tensor_eq_tensorWord`, a box `f` is `G.box f`, the cup and cap are `G.cup`,
`G.cap` (with right unitors).
See more: Elias–Williamson, *Soergel calculus*, §7.1, unnumbered, p. 70.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.3, unnumbered.
Catalogue: rt-def-soergel-graph, rt-def-adjoint-morphism. -/
def GraphPiece.eval : {a b : List B} → M.GraphPiece (SymmetricAlgebra k (Module.Dual k h)) a b →
    (StringDiagram.tensorWord G.obj a ⟶ StringDiagram.tensorWord G.obj b)
  | _, _, .startDot s => G.startDot s ≫ (ρ_ _).inv
  | _, _, .endDot s => (ρ_ _).hom ≫ G.endDot s
  | _, _, .merge s => G.obj s ◁ (ρ_ _).hom ≫ G.merge s ≫ (ρ_ _).inv
  | _, _, .split s => (ρ_ _).hom ≫ G.split s ≫ G.obj s ◁ (ρ_ _).inv
  | _, _, .vertex s t hst hm =>
    eqToHom (StringDiagram.foldr_map_tensor_eq_tensorWord G.obj (braidWord M s t)).symm ≫
      G.vertex s t hst hm ≫
        eqToHom (StringDiagram.foldr_map_tensor_eq_tensorWord G.obj (braidWord M t s))
  | _, _, .poly f => (G.box f : 𝟙_ C ⟶ 𝟙_ C)
  | _, _, .cup s => G.cup s ≫ G.obj s ◁ (ρ_ _).inv
  | _, _, .cap s => G.obj s ◁ (ρ_ _).hom ≫ G.cap s

/-- The morphism `⟦a⟧ ⟶ ⟦b⟧` a graph denotes in a category with Soergel generators `G`: the
string-diagram evaluation of its layers, each piece evaluated by `GraphPiece.eval G` and
tensored with the identities of the strands to its left and right. On a Soergel graph it is the
product of generators tensored with identities that the graph is a picture of.
See more: Elias–Williamson, *Soergel calculus*, §7.1, unnumbered, p. 70.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.3, unnumbered.
Catalogue: rt-def-soergel-graph, rt-def-adjoint-morphism. -/
def PlanarGraph.eval {a b : List B} (d : M.PlanarGraph (SymmetricAlgebra k (Module.Dual k h)) a b) :
    StringDiagram.tensorWord G.obj a ⟶ StringDiagram.tensorWord G.obj b :=
  StringDiagram.eval G.obj (GraphPiece.eval G) d

end Eval

/-- A piece upside down: dots and trivalent vertices swap, the vertex of `(s, t)` becomes that
of `(t, s)`, cup and cap swap, boxes stay.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.3, unnumbered.
Catalogue: rt-def-adjoint-morphism. -/
def GraphPiece.flip {a b : List B} : M.GraphPiece R a b → M.GraphPiece R b a
  | .startDot s => .endDot s
  | .endDot s => .startDot s
  | .merge s => .split s
  | .split s => .merge s
  | .vertex s t hst hm => .vertex t s hst.symm (by rwa [M.symmetric])
  | .poly f => .poly f
  | .cup s => .cap s
  | .cap s => .cup s

/-- The adjoint `f^a` of a graph: the picture flipped upside down, from the top word to the
bottom word (the layers in reverse order, each piece flipped). As a morphism, the adjoint of the
morphism `d.eval G` denoted by `d` is `d.adjoint.eval G`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.3, unnumbered.
Catalogue: rt-def-adjoint-morphism. -/
def PlanarGraph.adjoint : {a b : List B} → M.PlanarGraph R a b → M.PlanarGraph R b a
  | _, _, .id a => .id a
  | _, _, .layer l f r rest .. => StringDiagram.comp (adjoint rest) (.layer l f.flip r (.id _))

/-- The simple twist taking the rightmost top line down to the bottom by a cap on the right.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Remark 3.1.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
def PlanarGraph.twistDownRight {a b : List B} {s : B} (d : M.PlanarGraph R a (b ++ [s])) :
    M.PlanarGraph R (a ++ [s]) b :=
  StringDiagram.comp (StringDiagram.whiskerRight d [s]) <|
    StringDiagram.cast (by simp only [List.append_nil, List.append_assoc, List.singleton_append])
      (by simp only [List.append_nil])
    (.layer b (GraphPiece.cap (M := M) (R := R) s) [] (.id _))

/-- The simple twist taking the leftmost top line down to the bottom by a cap on the left.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Remark 3.1.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
def PlanarGraph.twistDownLeft {a b : List B} {s : B} (d : M.PlanarGraph R a (s :: b)) :
    M.PlanarGraph R (s :: a) b :=
  StringDiagram.comp (StringDiagram.whiskerLeft [s] d)
    (.layer [] (GraphPiece.cap (M := M) (R := R) s) b (.id _))

/-- The simple twist taking the rightmost bottom line up to the top by a cup on the right.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Remark 3.1.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
def PlanarGraph.twistUpRight {a b : List B} {s : B} (d : M.PlanarGraph R (a ++ [s]) b) :
    M.PlanarGraph R a (b ++ [s]) :=
  StringDiagram.comp (StringDiagram.cast (by simp only [List.append_nil])
      (by simp only [List.append_nil, List.append_assoc, List.singleton_append])
    (.layer a (GraphPiece.cup (M := M) (R := R) s) [] (.id _))) (StringDiagram.whiskerRight d [s])

/-- The simple twist taking the leftmost bottom line up to the top by a cup on the left.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Remark 3.1.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
def PlanarGraph.twistUpLeft {a b : List B} {s : B} (d : M.PlanarGraph R (s :: a) b) :
    M.PlanarGraph R a (s :: b) :=
  StringDiagram.comp (.layer [] (GraphPiece.cup (M := M) (R := R) s) a (.id _))
    (StringDiagram.whiskerLeft [s] d)

/-- Auxiliary: `e` is a simple twist of `d` (graphs paired with their bottom and top words).
This relates Morse-position representatives by literal equality: `e` is `d` with one cap or cup
layer added on the right or left. The
morphism-level relation, for morphisms denoted by graphs, is `PlanarGraph.SimpleTwistIn`.
Source (auxiliary): Elias–Khovanov, *Diagrammatics for Soergel categories*, Remark 3.1.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
inductive PlanarGraph.SimpleTwist :
    ((a : List B) × (b : List B) × M.PlanarGraph R a b) →
      ((a : List B) × (b : List B) × M.PlanarGraph R a b) → Prop
  | downRight {a b : List B} {s : B} (d : M.PlanarGraph R a (b ++ [s])) :
      SimpleTwist ⟨a, b ++ [s], d⟩ ⟨a ++ [s], b, d.twistDownRight⟩
  | downLeft {a b : List B} {s : B} (d : M.PlanarGraph R a (s :: b)) :
      SimpleTwist ⟨a, s :: b, d⟩ ⟨s :: a, b, d.twistDownLeft⟩
  | upRight {a b : List B} {s : B} (d : M.PlanarGraph R (a ++ [s]) b) :
      SimpleTwist ⟨a ++ [s], b, d⟩ ⟨a, b ++ [s], d.twistUpRight⟩
  | upLeft {a b : List B} {s : B} (d : M.PlanarGraph R (s :: a) b) :
      SimpleTwist ⟨s :: a, b, d⟩ ⟨a, s :: b, d.twistUpLeft⟩

/-- Two graphs are twists of each other: a series of simple twists (with cups and caps on the left
or right), each read in either direction, leads from one to the other, where a graph may at any
stage be exchanged for one between the same words that denotes the same morphism. The morphisms
are those of the calculus, a category with Soergel generators `G`. A side-boundary drawing denotes
any of its twists to a graph.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Remark 3.1.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Remark 3.3.
Catalogue: rt-def-twist-diagrammatic-morphism,
rt-not-side-boundary-diagrams-horizontal-line-shorthand. -/
def PlanarGraph.IsTwist {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h]
    [Module.Finite k h] {P : M.Realization k h} {C : Type*} [Category C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] (G : P.SoergelGenerators C)
    (d e : (a : List B) × (b : List B) ×
      M.PlanarGraph (SymmetricAlgebra k (Module.Dual k h)) a b) : Prop :=
  Relation.EqvGen (fun x y ↦ PlanarGraph.SimpleTwist x y ∨
    ∃ z, PlanarGraph.eval G z = x.2.2.eval G ∧ y = ⟨x.1, x.2.1, z⟩) d e

/-- The style of an edge of a mixed graph: solid (Soergel) or dashed (standard).
See more: Elias–Williamson, *Soergel calculus*, pp. 47–48, prose.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
inductive EdgeStyle
  | solid
  | dashed
  deriving DecidableEq

variable (M R) in
/-- The generators of `Kar(D_Q)` as pieces, with bottom and top words of coloured, styled edges:
every piece of a graph (`GraphPiece`: dots, trivalent and `2m_st`-valent vertices, boxes `f ∈ R`,
cup and cap) on solid edges; the dashed `2m_st`-valent vertex (`s ≠ t`, `m_st < ∞`); the dashed
cup and cap; and the bivalent vertices from a solid `s`-edge to a dashed one and back.
See more: Elias–Williamson, *Soergel calculus*, pp. 47–48, prose.
See more: Elias–Williamson, *Soergel calculus*, Definition 5.15.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
inductive MixedPiece : List (B × EdgeStyle) → List (B × EdgeStyle) → Type (max u v)
  | solid {a b : List B} (p : M.GraphPiece R a b) :
      MixedPiece (a.map (·, .solid)) (b.map (·, .solid))
  | dashedVertex (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) :
      MixedPiece ((braidWord M s t).map (·, .dashed)) ((braidWord M t s).map (·, .dashed))
  | dashedCup (s : B) : MixedPiece [] [(s, .dashed), (s, .dashed)]
  | dashedCap (s : B) : MixedPiece [(s, .dashed), (s, .dashed)] []
  | solidToDashed (s : B) : MixedPiece [(s, .solid)] [(s, .dashed)]
  | dashedToSolid (s : B) : MixedPiece [(s, .dashed)] [(s, .solid)]

variable (M R) in
/-- A mixed graph: a graph in `Kar(D_Q)`, a string diagram of its generators (`MixedPiece`) whose
edges carry a colour and a style; a representative, not its isotopy class, and not signed.
See more: Elias–Williamson, *Soergel calculus*, pp. 47–48, prose.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
abbrev MixedGraph (a b : List (B × EdgeStyle)) : Type (max u v) :=
  StringDiagram (M.MixedPiece R) a b

/-- A solid graph: a mixed graph without dashed edges (every edge crosses some level).
See more: Elias–Williamson, *Soergel calculus*, pp. 47–48, prose.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
def MixedGraph.IsSolid {a b : List (B × EdgeStyle)} (d : M.MixedGraph R a b) : Prop :=
  ∀ w ∈ StringDiagram.levels d, ∀ e ∈ w, e.2 = .solid

/-- A dashed graph: a mixed graph without solid edges.
See more: Elias–Williamson, *Soergel calculus*, pp. 47–48, prose.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
def MixedGraph.IsDashed {a b : List (B × EdgeStyle)} (d : M.MixedGraph R a b) : Prop :=
  ∀ w ∈ StringDiagram.levels d, ∀ e ∈ w, e.2 = .dashed

/-- A graph as a mixed graph with every edge solid: each piece becomes the solid piece.
See more: Elias–Williamson, *Soergel calculus*, pp. 47–48, prose.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
def PlanarGraph.toMixed : {a b : List B} → M.PlanarGraph R a b →
    M.MixedGraph R (a.map (·, .solid)) (b.map (·, .solid))
  | _, _, .id a => .id _
  | _, _, .layer l f r rest .. =>
    (StringDiagram.layer (l.map (·, .solid)) (.solid f) (r.map (·, .solid))
      ((toMixed rest).cast (by simp only [List.map_append]) rfl)).cast
      (by simp only [List.map_append]) rfl

/-- A Soergel graph as a mixed graph all of whose strands are solid (a solid graph in the
source's sense).
See more: Elias–Williamson, *Soergel calculus*, pp. 47–48, prose.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
def SoergelGraph.toMixed {a b : List B} (d : M.SoergelGraph R a b) :
    M.MixedGraph R (a.map (·, .solid)) (b.map (·, .solid)) :=
  d.1.toMixed

end CoxeterMatrix

namespace CategoryTheory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- `f : X ⟶ Y` is cyclic with respect to fixed biadjunctions `X ⊣ X' ⊣ X`, `Y ⊣ Y' ⊣ Y`
(exact pairings `pX`, `qX`, `pY`, `qY`): its rotation by 360°, the right mate of its right mate
`(fᘁ)ᘁ : X ⟶ Y` (through `pX, pY`, then `qY, qX`), is `f`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, p. 19, prose (unnumbered).
Catalogue: rt-def-cyclic-morphism. -/
def IsCyclicMorphism {X X' Y Y' : C} (pX : ExactPairing X X') (qX : ExactPairing X' X)
    (pY : ExactPairing Y Y') (qY : ExactPairing Y' Y) (f : X ⟶ Y) : Prop :=
  @rightAdjointMate C _ _ Y' X' (@HasRightDual.mk C _ _ Y' Y qY) (@HasRightDual.mk C _ _ X' X qX)
    (@rightAdjointMate C _ _ X Y (@HasRightDual.mk C _ _ X X' pX)
      (@HasRightDual.mk C _ _ Y Y' pY) f) = f

end CategoryTheory
