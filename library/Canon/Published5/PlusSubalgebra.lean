/-
Muller's skein algebra inside the stated and the reduced stated skein algebra of a surface.
-/
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Skein.MullerBasis

/-!
# Muller's skein algebra as the algebra of the tangles with positive states

Let `S` be an oriented surface with boundary.  The stated tangles of `S` all of whose states are `+`
span a subalgebra `S⁺` of the stated skein algebra of `S`, isomorphic to the skein algebra that
Muller attached to a marked surface.  The quotient map onto the reduced stated skein algebra is
injective on `S⁺`, which gives a copy of Muller's algebra there.  The tangles with positive states
over simple diagrams, in the positive order, represent a basis of it.

The surfaces of the source are the punctured bordered surfaces, with or without boundary; the
definitions make sense for every oriented surface, and the isomorphism, the injectivity and the
basis are claimed for the surfaces of the source alone.

## Main definitions

* `Published5.plusSubalgebra o R r`: the subalgebra `S⁺` of the stated skein algebra.
* `Published5.reducedPlusSubalgebra o R r`: its image in the reduced stated skein algebra.
* `Published5.IsPlusDiagram o T`: `T` stands vertically over a simple diagram, in the positive
  order, and all its states are `+`.
* `Published5.reducedPlusBasis o R r`: the standard basis of Muller's skein algebra, as a subset of
  the reduced stated skein algebra.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace Published5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

section Subalgebra

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The classes, in the stated skein algebra of the oriented surface `S`, of the stated tangles all
of whose states are `+`: such a tangle has no end with the state `-`. -/
def plusClasses : Set (StatedSkein o R r) :=
  {x | ∃ T : StatedSurfaceTangle I S, T.1.2 (-1) = ∅ ∧ x = StatedSkein.mk o R r T}

/-- The unit of the stated skein algebra is the class of the empty tangle, which has no end. -/
theorem one_mem_plusClasses : 1 ∈ plusClasses o R r :=
  ⟨StatedTangle.empty I (I.boundary S) ℤˣ, rfl, rfl⟩

/-- A stack of two stated tangles all of whose states are `+` has the state `+` at every end, so the
product of their classes is again the class of such a tangle. -/
theorem mul_mem_plusClasses {x y : StatedSkein o R r} (hx : x ∈ plusClasses o R r)
    (hy : y ∈ plusClasses o R r) : x * y ∈ plusClasses o R r := by
  obtain ⟨T, hT, rfl⟩ := hx
  obtain ⟨T', hT', rfl⟩ := hy
  exact ⟨T.stack T', by simp [StatedTangle.stack, hT, hT'], StatedSkein.mk_mul_mk o R r T T'⟩

/-- The subalgebra `S⁺` of the stated skein algebra of the oriented surface `S`: the set of the
linear combinations of the classes of the stated tangles all of whose states are `+`.  For a
punctured bordered surface `S` it is a copy of Muller's skein algebra.

See more: costantino-le-stated-skein p.12
See more: standard textbooks
Convention: S is any oriented manifold with boundary; for a punctured bordered surface this is the source's copy of Muller's skein algebra. -/
def plusSubalgebra : Subalgebra R (StatedSkein o R r) :=
  (Submodule.span R (plusClasses o R r)).toSubalgebra
    (Submodule.subset_span (one_mem_plusClasses o R r)) fun x y hx hy => by
      have h := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact mul_mem_plusClasses o R r hx hy

/-- The copy of Muller's skein algebra inside the reduced stated skein algebra of the oriented
surface `S`: the image of the subalgebra `S⁺` (`Published5.plusSubalgebra`) under the quotient map.
It is spanned by the classes of the stated tangles all of whose states are `+`.

See more: costantino-le-stated-skein p.55
See more: costantino-le-stated-skein p.12
Convention: S is any oriented manifold with boundary; for a punctured bordered surface the quotient map is injective on S⁺, so the image is a copy of S⁺. -/
def reducedPlusSubalgebra : Subalgebra R (ReducedStatedSkein o R r) :=
  (plusSubalgebra o R r).map (ReducedStatedSkein.ofStatedSkein o R r)

end Subalgebra

/-- The stated tangle `T` of the oriented surface `S` is a *simple diagram with positive states*, in
the positive order.

* The projection of the bands of `T` to `S` is a simple diagram (`Skein.IsSimpleDiagram`): a union
  of finitely many pairwise disjoint loops, none of which bounds a disc, and properly embedded arcs,
  none of which cuts off a half-disc from `S`.
* `T` stands vertically over its projection, without crossings: over every point of `S` the points
  of the bands form an interval of the vertical line.
* `T` is positively ordered (`Skein.StatedTangle.IsPositivelyOrdered`): the heights of its ends
  increase along every boundary edge.
* All states of `T` are `+`: there is no end with the state `-`. -/
def IsPlusDiagram (T : StatedSurfaceTangle I S) : Prop :=
  IsSimpleDiagram I (Prod.fst '' T.1.1) ∧
  (∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) ∧
  T.IsPositivelyOrdered o ∧
  T.1.2 (-1) = ∅

/-- The standard basis of Muller's skein algebra, inside the reduced stated skein algebra of the
oriented surface `S`: the set of the classes of the simple diagrams with positive states
(`Published5.IsPlusDiagram`), each taken in the positive order.  These are the classes of the stated
diagrams without crossings and without trivial components all of whose states are `+`.

See more: costantino-le-stated-skein p.55
See more: costantino-le-stated-skein p.15
See more: standard textbooks
Convention: this is the image in the reduced algebra, as on p.55, of the source's B⁺ for the positive order, which the orientation of S induces on the boundary; a diagram is given by a tangle standing vertically over it; a basis is claimed for punctured bordered surfaces only. -/
def reducedPlusBasis (R : Type*) [CommRing R] (r : Rˣ) : Set (ReducedStatedSkein o R r) :=
  {x | ∃ T : StatedSurfaceTangle I S, IsPlusDiagram o T ∧
    x = ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T)}

end Published5
