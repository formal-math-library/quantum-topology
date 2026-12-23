import Canon.PlanarAlgebra.AnnularTL.Compose
import Canon.PlanarAlgebra.AnnularTL.Shaded
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Hilbert representations of annular Temperley–Lieb categories

An annular Temperley–Lieb category has boundaries of annuli as objects and, as morphisms, the
combinations of annular diagrams up to isotopy that may turn either circle through whole turns. A
Hilbert representation is a linear functor to Hilbert spaces and bounded operators that carries
the reflection of diagrams to the adjoint; being linear, it is given by its values on diagrams.

## Main definitions

* `AnnularTL.HilbertRep`: Hilbert representations, for a family of objects and of diagrams.
* `AnnularTL.ShadedRep`, `AnnularTL.UnshadedRep`: the shaded category and the unshaded one.
* `AnnularTL.HilbertRep.IsIrreducible`: no proper nonzero closed invariant family of subspaces.
* `AnnularTL.HilbertRep.UnitarilyEquivalent`: intertwining unitaries exist.
-/

universe u v

namespace AnnularTL

/-- A Hilbert representation, at loop value `δ`, of the annular Temperley–Lieb diagrams between
circles `x` with `size x` points that `Admissible` selects: a Hilbert space for each object and a
bounded operator for each selected diagram, such that diagrams differing by a Dehn twist act
alike, the radial diagram acts as the identity, the product of two diagrams is `δ` to the number
of erased circles times their composite, and the reflected diagram acts as the adjoint, each law
asking of the composite, radial or reflected diagram that it is selected. The shaded diagrams
contain the radial ones and are closed under gluing and reflection (`Diagram.isShaded_id`,
`Diagram.IsShaded.comp`, `Diagram.IsShaded.adjoint`), so for them, as for the selection of all
diagrams, these are the functors on the category that the diagrams span which carry reflection to
adjoints: for `ShadedObj.size` and `Diagram.IsShaded`, the Hilbert modules over the Temperley–Lieb
planar algebra.

See more: jones-annular-structure-subfactors p.8
See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §2)
Convention: given by values on basis diagrams, extended linearly; finite dimensionality is a predicate; objects are any circles and any selection of diagrams. That a selection is a category is no datum but is proved for `ShadedRep` and `UnshadedRep`; the laws bind selected diagrams only. -/
structure HilbertRep {X : Type} (size : X → ℕ)
    (Admissible : ∀ x y, Diagram (size x) (size y) → Prop) (δ : ℝ) where
  /-- The Hilbert space of an object. -/
  space : X → Type u
  [normedAddCommGroup : ∀ x, NormedAddCommGroup (space x)]
  [innerProductSpace : ∀ x, InnerProductSpace ℂ (space x)]
  [completeSpace : ∀ x, CompleteSpace (space x)]
  /-- The operator of a diagram. -/
  map : ∀ {x y : X}, {D // Admissible x y D} → (space x →L[ℂ] space y)
  map_eq_of_looselyEquivalent : ∀ {x y : X} (D D' : {D // Admissible x y D}),
    D.1.LooselyEquivalent D'.1 → map D = map D'
  map_id : ∀ (x : X) (h : Admissible x x (Diagram.id (size x))),
    map ⟨Diagram.id (size x), h⟩ = ContinuousLinearMap.id ℂ (space x)
  map_comp : ∀ {x y z : X} (E : {D // Admissible y z D}) (D : {D // Admissible x y D})
    (h : Admissible x z (E.1.comp D.1)),
    (map E).comp (map D) = (δ : ℂ) ^ E.1.circles D.1 • map ⟨E.1.comp D.1, h⟩
  inner_map : ∀ {x y : X} (D : {D // Admissible x y D}) (h : Admissible y x D.1.adjoint)
    (v : space x) (w : space y),
    inner ℂ (map D v) w = inner ℂ v (map ⟨D.1.adjoint, h⟩ w)

/-- The spaces of a Hilbert representation are normed groups. -/
instance HilbertRep.instNormedAddCommGroup {X : Type} {size : X → ℕ}
    {Admissible : ∀ x y, Diagram (size x) (size y) → Prop} {δ : ℝ}
    (V : HilbertRep.{u} size Admissible δ) (x : X) : NormedAddCommGroup (V.space x) :=
  V.normedAddCommGroup x

/-- The spaces of a Hilbert representation are complex inner product spaces. -/
instance HilbertRep.instInnerProductSpace {X : Type} {size : X → ℕ}
    {Admissible : ∀ x y, Diagram (size x) (size y) → Prop} {δ : ℝ}
    (V : HilbertRep.{u} size Admissible δ) (x : X) : InnerProductSpace ℂ (V.space x) :=
  V.innerProductSpace x

/-- The spaces of a Hilbert representation are complete. -/
instance HilbertRep.instCompleteSpace {X : Type} {size : X → ℕ}
    {Admissible : ∀ x y, Diagram (size x) (size y) → Prop} {δ : ℝ}
    (V : HilbertRep.{u} size Admissible δ) (x : X) : CompleteSpace (V.space x) :=
  V.completeSpace x

/-- A Hilbert representation of the shaded annular Temperley–Lieb category `ATL(δ)`, with
objects `0⁺`, `0⁻` and `[k]` for `1 ≤ k` and the shaded diagrams as morphisms.

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §2)
See more: jones-planar-algebras-i p.109 -/
abbrev ShadedRep (δ : ℝ) : Type (u + 1) :=
  HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ

/-- The number of marked points of the object `m` of the unshaded annular category with an even
number of points on each circle.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §1) -/
abbrev unshadedSize (m : ℕ) : ℕ :=
  2 * m

/-- A Hilbert representation of the unshaded annular category with an even number of points on
each circle: the object `m` is a circle with `2m` points and every diagram is a morphism.

See more: standard notion (Jones, The annular structure of subfactors, §§2–3, with the shading forgotten)
See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2)
Convention: as the boundary circles of a planar algebra have an even number of points, the objects are the circles with `2m` points, the part of the category of Graham and Lehrer that has the empty circle; a whole turn of either circle acts trivially and a closed contractible curve counts `δ`. -/
abbrev UnshadedRep (δ : ℝ) : Type (u + 1) :=
  HilbertRep.{u} unshadedSize (fun _ _ _ => True) δ

namespace HilbertRep

variable {X : Type} {size : X → ℕ} {Admissible : ∀ x y, Diagram (size x) (size y) → Prop}
  {δ : ℝ}

/-- Every space of the representation is finite-dimensional.

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §2) -/
def IsFiniteDimensional (V : HilbertRep size Admissible δ) : Prop :=
  ∀ x, FiniteDimensional ℂ (V.space x)

/-- A family of closed subspaces that is mapped into itself by every diagram. -/
def IsInvariantFamily (V : HilbertRep size Admissible δ)
    (W : ∀ x, Submodule ℂ (V.space x)) : Prop :=
  (∀ x, IsClosed (W x : Set (V.space x))) ∧
    ∀ x y (D : {D // Admissible x y D}), ∀ v ∈ W x, V.map D v ∈ W y

/-- A Hilbert representation is irreducible when it is not zero and its only invariant families
of closed subspaces are zero and the whole representation.

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §2) -/
def IsIrreducible (V : HilbertRep size Admissible δ) : Prop :=
  (∃ x, Nontrivial (V.space x)) ∧
    ∀ W, V.IsInvariantFamily W → (∀ x, W x = ⊥) ∨ ∀ x, W x = ⊤

/-- Two Hilbert representations are unitarily equivalent when a family of unitaries between
their spaces intertwines the operators of all diagrams.

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §2) -/
def UnitarilyEquivalent (V : HilbertRep.{u} size Admissible δ)
    (W : HilbertRep.{v} size Admissible δ) : Prop :=
  ∃ U : ∀ x, V.space x ≃ₗᵢ[ℂ] W.space x,
    ∀ x y (D : {D // Admissible x y D}) (a : V.space x), U y (V.map D a) = W.map D (U x a)

/-- The representation has lowest weight `k`: some object with `2k` points has a nonzero space,
and every object with fewer points has the zero space: `k` is the weight of the representation.

See more: jones-annular-structure-subfactors p.7
See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §2) -/
def HasLowestWeight (V : HilbertRep size Admissible δ) (k : ℕ) : Prop :=
  (∃ x, size x = 2 * k ∧ Nontrivial (V.space x)) ∧
    ∀ x, size x < 2 * k → Subsingleton (V.space x)

/-- The vectors at the object `x` that every diagram to an object with fewer points kills: the
lowest weight vectors.

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §3) -/
def lowestWeightVectors (V : HilbertRep size Admissible δ) (x : X) : Submodule ℂ (V.space x) :=
  ⨅ y, ⨅ (_ : size y < size x), ⨅ D : {D // Admissible x y D}, (V.map D).ker

end HilbertRep

end AnnularTL
