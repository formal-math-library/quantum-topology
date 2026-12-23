/-
Skein reductions of curve diagrams on a marked surface, the skein algebra at `q = 1`, the
complexity of a diagram, irreducible diagrams and integer laminations.
-/
import Canon.Skein.Diagram.Curve
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.PNat.Defs
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Skein reductions of curve diagrams and the skein algebra at `q = 1`

A marked surface is a surface `S` with a finite set `P` of marked points, and
`CurveDiagram I S P` is the type of the curve diagrams on it. This file sets up the skein algebra
of a marked surface at `q = 1` as a quotient of the free abelian group on the diagrams up to
ambient isotopy, after D. Thurston, *Positive basis for surface skein algebras*, Sections 3
and 4.

## Pictures

Each of the four skein reductions happens inside a reduction disc, an embedded closed disc. It is
described by what the diagram looks like there, before and after, through an embedding `e` of
the closed unit disc of `ℂ`: `CurveDiagram.IsPictureIn` says that the diagram is a given subset
of the unit disc inside the disc `e`, and `CurveDiagram.Replaces` that a second diagram differs
from it in that disc only. The subsets are `CurveDiagram.crossPicture` (two diameters),
`CurveDiagram.smoothingPicture` (the two ways to join the four ends of the diameters),
`CurveDiagram.circlePicture` (a circle round the centre) and `CurveDiagram.monogonPicture` (a
circle through the point `1` of the rim).

## Main definitions

* `CurveDiagram.ambientClass` : the class of a diagram up to ambient isotopy.
* `Kauffman.IsSkeinReduction` : the skein reductions (C), (U), (P), (M) of a diagram.
* `Kauffman.ElementarySkeinReduction`, `Kauffman.SkeinReducesTo` : reduction of formal linear
  combinations of diagrams.
* `Kauffman.curveSkeinRelations`, `Kauffman.DiagramSkeinAlgebra`, `Kauffman.diagramSkeinClass` :
  the skein algebra `Sk(Σ)` and the class `⟨D⟩` of a diagram in it.
* `CurveDiagram.complexity`, `CurveDiagram.complexityList`, `CurveDiagram.IsIrreducible` : the
  complexity of a diagram and of a linear combination of diagrams, and irreducible diagrams.
* `IntegerLamination` : integer laminations.
-/

open Set Topology

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} (D : CurveDiagram I S P)

/-! ### Pictures in a reduction disc -/

/-- The picture of a crossing in the unit disc of `ℂ`: the real axis and the imaginary axis,
which meet the disc in two diameters crossing at the centre. -/
def crossPicture : Set ℂ := {z | z.re = 0 ∨ z.im = 0}

/-- The picture of a resolved crossing: the two circles of radius `1` about `w` and `-w`. For
`w = 1 + i` and for `w = 1 - i` they meet the unit disc in two arcs, which join the four ends
`1`, `i`, `-1`, `-i` of the two diameters in pairs, in the two possible ways. -/
def smoothingPicture (w : ℂ) : Set ℂ := {z | ‖z - w‖ = 1 ∨ ‖z + w‖ = 1}

/-- The picture of a small loop in the unit disc of `ℂ`: the circle of radius `1 / 2` about the
centre. -/
def circlePicture : Set ℂ := {z | ‖z‖ = 2⁻¹}

/-- The picture of a monogon in the unit disc of `ℂ`: the circle of radius `1 / 2` about `1 / 2`.
It passes through the point `1` of the rim and lies in the open disc otherwise. -/
def monogonPicture : Set ℂ := {z | ‖z - 2⁻¹‖ = 2⁻¹}

/-- The diagram `D` shows the picture `A` in the disc `e`, with the marks `Q`: the map `e` embeds
the closed unit disc of `ℂ` in the surface, the marked points of the surface in this disc are the
images of the points of `Q`, and inside the open disc the diagram covers the image of `A` and
nothing else. -/
def IsPictureIn (e : Metric.closedBall (0 : ℂ) 1 → S) (Q A : Set ℂ) : Prop :=
  IsEmbedding e ∧ ↑P ∩ range e = e '' {z | ↑z ∈ Q} ∧
    D.support ∩ e '' {z | ‖(z : ℂ)‖ < 1} = e '' {z | ‖(z : ℂ)‖ < 1 ∧ ↑z ∈ A}

/-- The diagram `D'` is the diagram `D` with the picture `A` in the disc `e` replaced by the
picture `B`: in the disc `e`, with the marks `Q`, the diagram `D` shows `A` and the diagram `D'`
shows `B`, and away from the open disc and from the marked points the two diagrams cover the
same set. -/
def Replaces (e : Metric.closedBall (0 : ℂ) 1 → S) (Q A B : Set ℂ) (D' : CurveDiagram I S P) :
    Prop :=
  D.IsPictureIn e Q A ∧ D'.IsPictureIn e Q B ∧
    D.support \ (e '' {z | ‖(z : ℂ)‖ < 1} ∪ ↑P) = D'.support \ (e '' {z | ‖(z : ℂ)‖ < 1} ∪ ↑P)

/-! ### Diagrams up to ambient isotopy -/

/-- The class of the curve diagram `D` up to ambient isotopy, an element of the set `D(Σ)` of
the diagrams on the marked surface taken up to ambient isotopy.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4 -/
def ambientClass : AmbientClass I S P := Quot.mk _ D

/-! ### Complexity -/

/-- The component `c` of the diagram `D` is reducible: no crossing of `D` lies on it, and it is the
rim of an embedded closed disc which holds at most one marked point. So `c` is a loop whose disc
holds no mark, a loop round one puncture, or an arc whose two ends are the only mark of its disc.
Other components of `D` may lie in the disc; as soon as they are removed, the move (U), (P) or (M)
applies to `c`. -/
def IsReducibleComponent (c : Fin D.nA ⊕ Fin D.nL) : Prop :=
  Disjoint (D.path c '' dom c) D.cross ∧ ∃ e : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e ∧
    D.path c '' dom c = e '' {z | ‖(z : ℂ)‖ = 1} ∧ (↑P ∩ range e).Subsingleton

/-- The number `r(D)` of reducible components of the diagram `D`. -/
noncomputable def reducibleCount : ℕ := Nat.card {c // D.IsReducibleComponent c}

/-- The complexity of the diagram `D`: the pair `(c(D), r(D))` of the number of its crossings
and the number of its reducible components. Pairs are compared in the lexicographic order. -/
noncomputable def complexity : ℕ ×ₗ ℕ := toLex (D.cross.ncard, D.reducibleCount)

/-- The complexity of a formal linear combination `z` of curve diagrams: the list of the
complexities `(c(D), r(D))` of its terms with non-zero coefficient, in decreasing order. Here
`c(D)` is the number of crossings of `D` and `r(D)` the number of its reducible components, the
places where one of the moves (U), (P), (M) applies; pairs are compared in the lexicographic
order, and so are lists, which is the order of the type `List`.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4
Convention: terms are classes up to ambient isotopy; a class has the complexity of its diagrams. -/
noncomputable def complexityList (z : AmbientClass I S P →₀ ℤ) : List (ℕ ×ₗ ℕ) :=
  (z.support.val.map fun x : AmbientClass I S P ↦
    (Quot.out x : CurveDiagram I S P).complexity).sort (· ≥ ·)

/-- The diagram `D` is irreducible: its complexity is `(0, 0)`, that is, it has no crossing and
no reducible component.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4 -/
def IsIrreducible : Prop := D.complexity = toLex (0, 0)

end CurveDiagram

namespace Kauffman

open CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S}

/-! ### Skein reductions -/

/-- The formal linear combination `z` of diagrams is a skein reduction of the diagram `D`: it is
obtained from `D` by one of four moves inside a reduction disc `e`.

* (C) Crossing resolution: the disc holds no mark and shows a crossing of `D`; `z` is the sum of
  the two diagrams in which the crossing is resolved in one and in the other way.
* (U) Unknot removal: the disc holds no mark and shows a small loop of `D`; `z` is `-2` times
  the diagram without this loop.
* (P) Punctured disc removal: the disc holds one mark, its centre, and shows a small loop of `D`
  round it; `z` is `2` times the diagram without this loop.
* (M) Monogon removal: the disc holds one mark, on its rim, and shows a monogon of `D` at this
  mark; `z` is `0`.

In each case `D` meets the interior of the disc in the pictured curves only; in (M) other arcs
may end at the mark, from outside the disc.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4 -/
def IsSkeinReduction (D : CurveDiagram I S P) (z : AmbientClass I S P →₀ ℤ) : Prop :=
  ∃ e, (∃ D₁ D₂, D.Replaces e ∅ crossPicture (smoothingPicture (1 + Complex.I)) D₁ ∧
      D.Replaces e ∅ crossPicture (smoothingPicture (1 - Complex.I)) D₂ ∧
      z = .single D₁.ambientClass 1 + .single D₂.ambientClass 1) ∨
    (∃ D', D.Replaces e ∅ circlePicture ∅ D' ∧ z = .single D'.ambientClass (-2)) ∨
    (∃ D', D.Replaces e {0} circlePicture ∅ D' ∧ z = .single D'.ambientClass 2) ∨
    (∃ D', D.Replaces e {1} monogonPicture ∅ D' ∧ z = 0)

/-! ### The skein algebra -/

variable (I S P) in
/-- The skein relations at `q = 1`: the subgroup of the free abelian group `ℤD(Σ)` on the
diagrams up to ambient isotopy which is generated by the differences `D - z`, for a diagram `D`
and a skein reduction `z` of `D`.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4 -/
noncomputable def curveSkeinRelations : Submodule ℤ (AmbientClass I S P →₀ ℤ) :=
  Submodule.span ℤ {w | ∃ D z, IsSkeinReduction D z ∧ w = .single D.ambientClass 1 - z}

variable (I S P) in
/-- The skein algebra `Sk(Σ)` of the marked surface at `q = 1`: the free abelian group `ℤD(Σ)`
on the diagrams up to ambient isotopy modulo the skein relations.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4 -/
abbrev DiagramSkeinAlgebra : Type _ := (AmbientClass I S P →₀ ℤ) ⧸ curveSkeinRelations I S P

/-- The class `⟨D⟩` of the diagram `D` in the skein algebra `Sk(Σ)`.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4 -/
noncomputable def diagramSkeinClass (D : CurveDiagram I S P) : DiagramSkeinAlgebra I S P :=
  Submodule.Quotient.mk (.single D.ambientClass 1)

open Classical in
/-- The product of the skein algebra, by superposition of diagrams: a bilinear map which sends
the classes of `D₁` and `D₂` to the class of `D` whenever `D` is a union of `D₁` and `D₂`, if
there is such a map, and `0` otherwise. -/
noncomputable instance : Mul (DiagramSkeinAlgebra I S P) :=
  ⟨fun x y ↦ if h : ∃ m : DiagramSkeinAlgebra I S P →ₗ[ℤ] DiagramSkeinAlgebra I S P →ₗ[ℤ]
      DiagramSkeinAlgebra I S P, ∀ D D₁ D₂ : CurveDiagram I S P, D.IsUnion D₁ D₂ →
        m (diagramSkeinClass D₁) (diagramSkeinClass D₂) = diagramSkeinClass D
    then h.choose x y else 0⟩

/-- The unit of the skein algebra: the class of the empty diagram. -/
noncomputable instance : One (DiagramSkeinAlgebra I S P) := ⟨diagramSkeinClass (empty I S P)⟩

/-! ### Reduction of linear combinations -/

/-- An elementary skein reduction of formal linear combinations of diagrams: `z₁` is `a⟨D⟩ + z₃`
for a diagram `D`, a non-zero integer `a` and a combination `z₃` with coefficient `0` at `D`,
and `z₂` is `a • z + z₃` for a skein reduction `z` of `D`.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4 -/
def ElementarySkeinReduction (z₁ z₂ : AmbientClass I S P →₀ ℤ) : Prop :=
  ∃ (D : CurveDiagram I S P) (z z₃ : AmbientClass I S P →₀ ℤ) (a : ℤ), a ≠ 0 ∧
    IsSkeinReduction D z ∧ z₃ D.ambientClass = 0 ∧ z₁ = .single D.ambientClass a + z₃ ∧
      z₂ = a • z + z₃

/-- The formal linear combination `z₁` of diagrams skein reduces to `z₂`: a finite chain of
elementary skein reductions, possibly empty, leads from `z₁` to `z₂`.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4 -/
def SkeinReducesTo (z₁ z₂ : AmbientClass I S P →₀ ℤ) : Prop :=
  Relation.ReflTransGen ElementarySkeinReduction z₁ z₂

end Kauffman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
  [ChartedSpace H S] (P : Finset S) in
/-- An integer lamination on the marked surface: a finite set of pairs `(a, C)` of a positive
integer `a` and an irreducible diagram `C` with one component, an arc or a loop. Two distinct
pairs carry diagrams which meet at marked points only and are not ambient isotopic.

See more: thurston-positive-basis-skein p.5
See more: thurston-positive-basis-skein p.5 -/
structure IntegerLamination where
  /-- The pairs `(a, C)` of the lamination. -/
  pairs : Finset (ℕ+ × CurveDiagram I S P)
  /-- Each diagram has one component. -/
  connected : ∀ p ∈ pairs, p.2.Connected
  /-- Each diagram is irreducible. -/
  isIrreducible : ∀ p ∈ pairs, p.2.IsIrreducible
  /-- Two diagrams of the lamination meet at marked points only. -/
  disjoint : (pairs : Set (ℕ+ × CurveDiagram I S P)).Pairwise fun p q ↦
    p.2.support ∩ q.2.support ⊆ ↑P
  /-- Two diagrams of the lamination are not ambient isotopic. -/
  not_ambientIsotopic : (pairs : Set (ℕ+ × CurveDiagram I S P)).Pairwise fun p q ↦
    ¬ p.2.AmbientIsotopic q.2
