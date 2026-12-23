/-
The stated skein module of a surface with boundary: boundary relations and the quotient.
-/
import Canon.Skein.TangleRelations
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The stated skein module

Let `S` be an oriented surface with boundary.  A stated tangle is a boundary tangle of the
thickened surface `S × ℝ` with ends over the boundary of `S`, each end carrying a sign.  The
stated skein module of `S` is the free module on the isotopy classes of stated tangles divided by
the skein relation, the trivial loop relation and two boundary relations: the values of the
trivial arcs, and the exchange of the states of two consecutive ends.

The boundary relations are given by standard pictures in the thickened half-plane, transported by
an orientation-preserving chart of `S` at a boundary point together with an increasing change of
heights.  In the half-plane `{x₀ ≥ 0}` with its standard orientation the boundary is oriented in
the direction of decreasing `x₁`; in the pictures the end over the point `(0, -1)` is the higher
one, so that the two ends are in positive order.

## Main definitions

* `Skein.IsOrientedHalfDisc o ψ`: `ψ` is an orientation-preserving chart of `S` at a boundary
  point, defined on the half-plane.
* `Skein.IsHeightChange f`: `f` is a smooth change of heights with positive derivative.
* `Skein.standardHalfBall`, `Skein.upperEnd`, `Skein.lowerEnd`, `Skein.returnArc`,
  `Skein.endStrands`, `Skein.endCap`: the standard pictures in the thickened half-plane.
* `Skein.StatedTangle.IsTrivialArcUnion o μ ν T T'`: `T'` is `T` together with a trivial arc at
  the boundary whose higher end is labelled `μ` and whose lower end is labelled `ν`.
* `Skein.StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃`: `T₁` and `T₂` have two consecutive
  strands ending on the boundary, with labels `μ`, `ν` and `ν`, `μ`, and `T₃` has a cap instead.
* `Skein.statedSkeinSubmodule o R r`: the submodule of defining relations.
* `Skein.StatedSkein o R r`: the stated skein module, an `R`-module; `r` is the square root
  `q^(1/2)` of the quantum parameter.
* `Skein.StatedSkein.mk`, `Skein.StatedSkein.ofTangleSkein`: the class of a stated tangle and the
  quotient map from the skein module of tangles.

## Main statements

* `Skein.trivialArc_mem_statedSkeinSubmodule`, `Skein.trivialArc_same_mem_statedSkeinSubmodule`,
  `Skein.stateExchange_mem_statedSkeinSubmodule`: the boundary relations, as elements of the
  submodule of relations.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Skein

/-- The standard orientation of the half-plane `{x₀ ≥ 0}` of `ℝ²`, given by the standard basis in
its usual order. -/
def halfPlaneOrientation : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2) :=
  Manifold.Orientation.ofModel (𝓡∂ 2)
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)

/-- The standard half-disc of the half-plane: the points both of whose coordinates lie in
`[-3, 3]`, that is the rectangle `[0, 3] × [-3, 3]`, one side of which lies on the boundary. -/
abbrev standardHalfDisc : Set (EuclideanHalfSpace 2) :=
  {x | ∀ k, |x.1 k| ≤ 3}

/-- The standard half-ball of the thickened half-plane: the points over the standard half-disc
whose height lies in `[-3, 3]`.  It contains the standard pictures below, except for the parts
of the strands and of the cap over the points with `x₀ > 3`. -/
abbrev standardHalfBall : Set (EuclideanHalfSpace 2 × ℝ) :=
  standardHalfDisc ×ˢ Icc (-3) 3

/-- The end of the standard pictures over the boundary point `(0, -1)` of the half-plane: the
vertical segment of heights `[3/4, 5/4]` over it.  It is the higher of the two ends. -/
abbrev upperEnd : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - 1| ≤ 1 / 4}

/-- The end of the standard pictures over the boundary point `(0, 1)` of the half-plane: the
vertical segment of heights `[-1/4, 1/4]` over it.  It is the lower of the two ends. -/
abbrev lowerEnd : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4}

/-- The standard trivial arc in the thickened half-plane: the vertical ribbon of half-width `1/4`
over the arc of parabola `4 x₀ = 1 - x₁²`, which leaves the boundary at the point `(0, -1)`,
turns back at the point `(1/4, 0)` and returns to the boundary at the point `(0, 1)`.  Its middle
line is at height `(1 - x₁) / 2`: it descends from height `1` over `(0, -1)` to height `0` over
`(0, 1)`.  Its two ends are `Skein.upperEnd` and `Skein.lowerEnd`. -/
abbrev returnArc : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | 4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 ∧ |p.2 - (1 - p.1.1 1) / 2| ≤ 1 / 4}

/-- Two standard strands ending on the boundary of the thickened half-plane: vertical ribbons of
half-width `1/4` over the two half-lines `x₁ = -1` and `x₁ = 1`.  The middle line of the first
is at height `1` over the boundary and descends to height `0`, which it keeps where `x₀ ≥ 1`;
the middle line of the second is at height `0`.  The two strands end in `Skein.upperEnd` and
`Skein.lowerEnd`. -/
abbrev endStrands : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 1 = -1 ∧ |p.2 - Real.smoothTransition (1 - p.1.1 0)| ≤ 1 / 4} ∪
    {p | p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4}

/-- The standard cap in the thickened half-plane: the vertical ribbon `|h| ≤ 1/4` over the curve
`x₁² + 2 * smoothTransition (2 - x₀) = 1`.  This curve consists of the two half-lines `x₁ = -1`
and `x₁ = 1` where `x₀ ≥ 2`, joined by an arc that turns back at the point `(3/2, 0)` and does
not meet the boundary.  Where `x₀ ≥ 2` the cap coincides with the standard strands. -/
abbrev endCap : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 1 * p.1.1 1 + 2 * Real.smoothTransition (2 - p.1.1 0) = 1 ∧ |p.2| ≤ 1 / 4}

/-- A smooth change of heights: a smooth function on the real line with positive derivative
everywhere.  It moves the standard pictures to other heights without changing which of two
points is the higher one. -/
abbrev IsHeightChange (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ h, 0 < deriv f h

/-- The state obtained from the state `e` by adding the end `U` with the label `μ` and the end
`V` with the label `ν`. -/
def addEnds {M : Type*} {L : Type*} (e : L → Set M) (U V : Set M) (μ ν : L) : L → Set M :=
  fun l => e l ∪ {p | p ∈ U ∧ μ = l} ∪ {p | p ∈ V ∧ ν = l}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The map `ψ` from the half-plane to the oriented surface `S` is an orientation-preserving
chart of `S` at a boundary point: it is smooth, at every point its differential is a linear
isomorphism carrying the standard orientation of the half-plane to the orientation of `S`, it is
injective on the standard half-disc, and it sends exactly the boundary points of the half-plane
to boundary points of `S`.  Since the boundary of the half-plane is oriented in the direction of
decreasing second coordinate, `ψ` carries this direction to the direction of the boundary of
`S`. -/
def IsOrientedHalfDisc (o : Manifold.Orientation I S) (ψ : EuclideanHalfSpace 2 → S) : Prop :=
  ContMDiff (𝓡∂ 2) I ∞ ψ ∧ halfPlaneOrientation.Preserves o ψ ∧ InjOn ψ standardHalfDisc ∧
    ∀ x, ψ x ∈ I.boundary S ↔ x.1 0 = 0

/-- No boundary point of the set `B` lying over the boundary component of the point `x` of `S`
has a height between the height of a point of `V` and the height of a point of `U`.  With `V`
and `U` two ends of a tangle over this boundary component, `V` the lower one, this says that no
end of `B` separates them in the height order: they are consecutive. -/
def NoEndBetween (I : ModelWithCorners ℝ E H) (B : Set (S × ℝ)) (x : S) (V U : Set (S × ℝ)) :
    Prop :=
  ∀ p ∈ B, p.1 ∈ I.boundary S →
    connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) x →
    ∀ q ∈ V, ∀ q' ∈ U, p.2 ∉ Icc q.2 q'.2

variable {L : Type*}

/-- The stated tangle `T'` is the stated tangle `T` together with a trivial arc at the boundary
whose higher end is labelled `μ` and whose lower end is labelled `ν`, the two ends being in
positive order and consecutive.  That is, there are an orientation-preserving chart `ψ` of `S`
at a boundary point and a smooth change of heights `f` with positive derivative such that: `T`
does not meet the image under `ψ × f` of the standard half-ball; the bands of `T'` are those of
`T` and the image of the standard trivial arc; no end of `T` on the same boundary component lies
at a height between the two ends of the arc; and the state of `T'` is that of `T` with the label
`μ` on the image of the upper end and the label `ν` on the image of the lower end.  The upper
end comes after the lower end in the direction of the boundary induced by the orientation of the
surface (outward normal first).  Parts of `T` may lie over the half-disc, above or below the
image of the half-ball. -/
def StatedTangle.IsTrivialArcUnion (o : Manifold.Orientation I S) (μ ν : L)
    (T T' : StatedTangle I (I.boundary S) L) : Prop :=
  ∃ (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ), IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧
    Disjoint (Prod.map ψ f '' standardHalfBall) T.1.1 ∧
    NoEndBetween I T.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd) ∧
    T'.1.1 = T.1.1 ∪ Prod.map ψ f '' returnArc ∧
    T'.1.2 = addEnds T.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν

/-- The stated tangles `T₁`, `T₂`, `T₃` are related by an exchange of states at the boundary:
`T₁` has two strands ending on the boundary at two consecutive ends in positive order, the higher
end labelled `μ` and the lower end labelled `ν`; `T₂` is the same tangle with these two labels
exchanged; and in `T₃` the two strands are replaced by a cap joining them.  That is, there are an
orientation-preserving chart `ψ` of `S` at a boundary point and a smooth change of heights `f`
with positive derivative such that: inside the image under `ψ × f` of the standard half-ball,
`T₁` is the image of the two standard strands and `T₃` the image of the standard cap; `T₁` and
`T₃` coincide outside it; `T₂` has the same bands as `T₁`; no end of `T₃` on the same boundary
component lies at a height between the two ends of the strands; and the states of `T₁` and `T₂`
are that of `T₃` with the labels `μ`, `ν`, respectively `ν`, `μ`, on the images of the upper and
the lower end.  The upper end comes after the lower end in the direction of the boundary induced
by the orientation of the surface (outward normal first). -/
def StatedTangle.IsStateExchange (o : Manifold.Orientation I S) (μ ν : L)
    (T₁ T₂ T₃ : StatedTangle I (I.boundary S) L) : Prop :=
  ∃ (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ), IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧
    T₁.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrands ∩ standardHalfBall) ∧
    T₃.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (endCap ∩ standardHalfBall) ∧
    T₁.1.1 \ Prod.map ψ f '' standardHalfBall = T₃.1.1 \ Prod.map ψ f '' standardHalfBall ∧
    T₂.1.1 = T₁.1.1 ∧
    NoEndBetween I T₃.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd) ∧
    T₁.1.2 = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν ∧
    T₂.1.2 = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ν μ

/-- The generators of the submodule of relations of the stated skein module, for the square root
`r` of the quantum parameter `q = r²`: the skein expressions `T₊ - q T₀ - q⁻¹ T∞` and
`T ⊔ O + (q² + q⁻²) T`; the expressions `T' - r⁻¹ T` for `T'` the union of `T` with a trivial
arc whose higher end has the state `+` and whose lower end has the state `-`; the elements `T'`
for `T'` the union of a stated tangle with a trivial arc both of whose ends have the same state;
and the expressions `T₁ - q² T₂ - r⁻¹ T₃` for an exchange of states in which `T₁` has the state
`-` on the higher end and the state `+` on the lower end.  The states `+` and `-` are the units
`1` and `-1` of `ℤ`. -/
def statedSkeinRelators (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ) :
    Set (StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) :=
  tangleSkeinRelators o (I.boundary S) ℤˣ R (r ^ 2) ∪
    {x | ∃ T T' : StatedSurfaceTangle I S,
      StatedTangle.IsTrivialArcUnion o 1 (-1) T T' ∧
      x = Finsupp.single (Quot.mk _ T') 1 - ((r⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ T) 1} ∪
    {x | ∃ T T' : StatedSurfaceTangle I S,
      (StatedTangle.IsTrivialArcUnion o 1 1 T T' ∨
        StatedTangle.IsTrivialArcUnion o (-1) (-1) T T') ∧
      x = Finsupp.single (Quot.mk _ T') 1} ∪
    {x | ∃ T₁ T₂ T₃ : StatedSurfaceTangle I S,
      StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃ ∧
      x = Finsupp.single (Quot.mk _ T₁) 1 - ((r ^ 4 : Rˣ) : R) • Finsupp.single (Quot.mk _ T₂) 1 -
        ((r⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ T₃) 1}

/-- The submodule of defining relations of the stated skein module, in the free `R`-module on
the isotopy classes of stated tangles of the oriented surface `S`; the unit `r` of `R` has the
role of the square root `q^(1/2)` of the quantum parameter `q = r²`.  It is generated by: the
skein relation `T₊ = q T₀ + q⁻¹ T∞`; the trivial loop relation `T ⊔ O = -(q² + q⁻²) T`; the
trivial arc relations, by which a trivial arc with consecutive ends in positive order has the
value `q^(-1/2)` if its higher end has the state `+` and its lower end the state `-`, and the
value `0` if both ends have the same state; and the state exchange relation
`T₁ = q² T₂ + q^(-1/2) T₃` for two consecutive ends in positive order, where `T₁` has the state
`-` on the higher and `+` on the lower end, `T₂` has the two states exchanged and `T₃` has a cap
in place of the two strands.  The states are the units of `ℤ`: `+` is `1` and `-` is `-1`.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: r is the source's q^(1/2); the states + and - are the units 1 and -1 of ℤ; positive order follows the boundary orientation induced by the surface (outward normal first); relations are given by standard pictures in charts; no condition on punctures or boundary components is imposed. -/
def statedSkeinSubmodule (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ) :
    Submodule R (StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) :=
  Submodule.span R (statedSkeinRelators o R r)

/-- **Trivial arc relation.**  For a trivial arc at the boundary whose higher end has the state
`+` and whose lower end has the state `-`, the ends being consecutive and in positive order, the
element `T' - r⁻¹ T` of the free module is a relation: the arc has the value `r⁻¹`, that is
`q^(-1/2)`. -/
theorem trivialArc_mem_statedSkeinSubmodule {o : Manifold.Orientation I S} {R : Type*}
    [CommRing R] {r : Rˣ} {T T' : StatedSurfaceTangle I S}
    (h : StatedTangle.IsTrivialArcUnion o 1 (-1) T T') :
    Finsupp.single (Quot.mk _ T') 1 - ((r⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ T) 1 ∈
      statedSkeinSubmodule o R r :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨T, T', h, rfl⟩)))

/-- **Trivial arc relation.**  For a trivial arc at the boundary whose two ends have the same
state, the element `T'` of the free module is a relation: the arc has the value `0`. -/
theorem trivialArc_same_mem_statedSkeinSubmodule {o : Manifold.Orientation I S} {R : Type*}
    [CommRing R] {r : Rˣ} {T T' : StatedSurfaceTangle I S}
    (h : StatedTangle.IsTrivialArcUnion o 1 1 T T' ∨
      StatedTangle.IsTrivialArcUnion o (-1) (-1) T T') :
    Finsupp.single (Quot.mk _ T') 1 ∈ statedSkeinSubmodule o R r :=
  Submodule.subset_span (Or.inl (Or.inr ⟨T, T', h, rfl⟩))

/-- **State exchange relation.**  For two consecutive ends in positive order, the tangle `T₁`
with the state `-` on the higher and `+` on the lower end, the tangle `T₂` with the two states
exchanged and the tangle `T₃` with a cap in place of the two strands, the element
`T₁ - r⁴ T₂ - r⁻¹ T₃` of the free module is a relation; here `r⁴` is `q²` and `r⁻¹` is
`q^(-1/2)`. -/
theorem stateExchange_mem_statedSkeinSubmodule {o : Manifold.Orientation I S} {R : Type*}
    [CommRing R] {r : Rˣ} {T₁ T₂ T₃ : StatedSurfaceTangle I S}
    (h : StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃) :
    Finsupp.single (Quot.mk _ T₁) 1 - ((r ^ 4 : Rˣ) : R) • Finsupp.single (Quot.mk _ T₂) 1 -
      ((r⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ T₃) 1 ∈ statedSkeinSubmodule o R r :=
  Submodule.subset_span (Or.inr ⟨T₁, T₂, T₃, h, rfl⟩)

/-- The stated skein module of the oriented surface `S` over the commutative ring `R`, for a unit
`r` of `R` in the role of the square root `q^(1/2)` of the quantum parameter `q = r²`.  It is the
free `R`-module on the isotopy classes of stated tangles, that is of boundary tangles of `S × ℝ`
with ends over the boundary of `S` and a sign `+` or `-` on each end, the empty tangle included,
divided by the submodule generated by the defining relations: the skein relation
`T₊ = q T₀ + q⁻¹ T∞`; the trivial loop relation `T ⊔ O = -(q² + q⁻²) T`; the trivial arc
relations, by which a trivial arc with consecutive ends in positive order has the value
`q^(-1/2)` if its higher end has the state `+` and its lower end the state `-`, and the value `0`
if both ends have the same state; and the state exchange relation `T₁ = q² T₂ + q^(-1/2) T₃` for
two consecutive ends in positive order, where `T₁` has the state `-` on the higher and `+` on the
lower end, `T₂` has the two states exchanged and `T₃` has a cap in place of the two strands.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: r is the source's q^(1/2); the states + and - are the units 1 and -1 of ℤ; positive order follows the boundary orientation induced by the surface (outward normal first); relations are standard pictures in charts; the surface is any oriented manifold with boundary, thickened by the real line. -/
def StatedSkein (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ) : Type _ :=
  (StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) ⧸ statedSkeinSubmodule o R r
deriving AddCommGroup, Module R

namespace StatedSkein

variable (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The class of a stated tangle in the stated skein module: the element that the stated tangle
represents.

See more: le-triangular p.7 -/
def mk (T : StatedSurfaceTangle I S) : StatedSkein o R r :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk _ T) 1)

/-- The quotient map from the skein module of stated tangles without boundary relations, at the
unit `r²`, onto the stated skein module: it sends the class of a stated tangle to its class.  The
stated skein module is the quotient of that module by the trivial arc relations and the state
exchange relation.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12 -/
def ofTangleSkein : CoarseStatedSkein o R (r ^ 2) →ₗ[R] StatedSkein o R r :=
  Submodule.mapQ _ _ LinearMap.id (Submodule.span_mono fun _ hx => Or.inl (Or.inl (Or.inl hx)))

end StatedSkein

end Skein
