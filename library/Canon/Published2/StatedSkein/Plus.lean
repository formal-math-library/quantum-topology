/-
The skein algebra of Muller inside the stated skein algebra, and its basis.
-/
import Canon.Skein.MullerBasis
import Canon.Export.Skein.PlusStated
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# The part of the stated skein algebra with all states `+`

The stated tangles of an oriented surface all of whose states are `+` span a subalgebra of the
stated skein algebra, which is the skein algebra of Muller.  The simple diagrams in the positive
order with all states `+` form a basis of it.  The quotient map to the reduced stated skein
algebra is injective on this subalgebra, so that Muller's algebra and its basis lie in the reduced
stated skein algebra as well.

## Main definitions

* `Published2.StatedSkein.plusSubalgebra o R r`: the subalgebra of the stated skein algebra spanned
  by the tangles with all states `+`.
* `Published2.StatedSkein.reducedPlusSubalgebra o R r`: its image in the reduced stated skein
  algebra.
* `Published2.StatedSkein.IsPlusDiagram o T`: the stated tangle `T` is a simple diagram in the
  positive order, with all states `+`.
* `Published2.StatedSkein.plusBasis o R r`: the set of the classes of these diagrams in the stated
  skein algebra.
* `Published2.StatedSkein.reducedPlusBasis o R r`: the same set in the reduced stated skein algebra.
-/

noncomputable section

namespace Published2.StatedSkein

open Skein
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The classes of the stated tangles with all states `+`. -/
private def plusClasses : Set (Skein.StatedSkein o R r) :=
  {x | ∃ T : StatedSurfaceTangle I S, Export.IsPlusStated T ∧ x = Skein.StatedSkein.mk o R r T}

/-- The product of two combinations of stated tangles with all states `+` is one as well. -/
private theorem mul_mem_span_plusClasses {x y : Skein.StatedSkein o R r}
    (hx : x ∈ Submodule.span R (plusClasses o R r))
    (hy : y ∈ Submodule.span R (plusClasses o R r)) :
    x * y ∈ Submodule.span R (plusClasses o R r) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨T, hT, rfl⟩, _, ⟨T', hT', rfl⟩, rfl⟩
  refine ⟨T.stack T', ?_, Skein.StatedSkein.mk_mul_mk o R r T T'⟩
  unfold Export.IsPlusStated at hT hT' ⊢
  change _ '' T.1.2 (-1) ∪ _ '' T'.1.2 (-1) = ∅
  rw [hT, hT', Set.image_empty, Set.image_empty, Set.union_empty]

/-- The *subalgebra `S⁺(S)` of the stated skein algebra* of the oriented surface `S` that is spanned
over `R` by the classes of the stated tangles all of whose states are `+`
(`Export.IsPlusStated`).  It is the skein algebra of `S` in the sense of Muller.

See more: costantino-le-stated-skein p.12
Convention: r is the source's q^(1/2), and the state + is the unit 1 of ℤ; S is any oriented manifold with boundary, thickened by the real line. -/
def plusSubalgebra : Subalgebra R (Skein.StatedSkein o R r) :=
  (Submodule.span R (plusClasses o R r)).toSubalgebra
    (Submodule.subset_span ⟨StatedTangle.empty I (I.boundary S) ℤˣ, rfl, rfl⟩)
    fun _ _ hx hy => mul_mem_span_plusClasses o R r hx hy

/-- The *skein algebra of Muller inside the reduced stated skein algebra* of the oriented surface
`S`: the image of the subalgebra `S⁺(S)` (`Published2.StatedSkein.plusSubalgebra`) under the
quotient map.  It is spanned by the classes of the stated tangles all of whose states are `+`.

See more: costantino-le-stated-skein p.55
Convention: r is the source's q^(1/2), and the state + is the unit 1 of ℤ; S is any oriented manifold with boundary, while the quotient map is known to be injective on S⁺(S) for punctured bordered surfaces. -/
def reducedPlusSubalgebra : Subalgebra R (ReducedStatedSkein o R r) :=
  (plusSubalgebra o R r).map (ReducedStatedSkein.ofStatedSkein o R r)

/-- The stated tangle `T` of the oriented surface `S` is a *simple diagram with all states `+`*, in
the positive order.

* The projection of `T` to `S` is a simple diagram (`Skein.IsSimpleDiagram`): a union of finitely
  many disjoint loops and arcs, none of which is trivial.
* `T` stands vertically over it, without crossings: the points of `T` over a point of `S` form an
  interval.
* The heights of the ends increase along every boundary edge
  (`Skein.StatedTangle.IsPositivelyOrdered`).
* All states are `+` (`Export.IsPlusStated`).

See more: costantino-le-stated-skein p.15
Convention: the state + is the unit 1 of ℤ; the order is the positive one; a stated diagram is a tangle that stands vertically over it. -/
def IsPlusDiagram (T : StatedSurfaceTangle I S) : Prop :=
  IsSimpleDiagram I (Prod.fst '' T.1.1) ∧ (∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) ∧
    T.IsPositivelyOrdered o ∧ Export.IsPlusStated T

/-- The *standard basis `B⁺` of the skein algebra of Muller* in the stated skein algebra of the
oriented surface `S`: the set of the classes of the simple diagrams with all states `+`, in the
positive order (`Published2.StatedSkein.IsPlusDiagram`).

See more: costantino-le-stated-skein p.15
Convention: r is the source's q^(1/2); outside punctured bordered surfaces the set is not claimed to be a basis. -/
def plusBasis : Set (Skein.StatedSkein o R r) :=
  Skein.StatedSkein.mk o R r '' {T | IsPlusDiagram o T}

/-- The *standard basis of the skein algebra of Muller in the reduced stated skein algebra* of the
oriented surface `S`: the image of the set `Published2.StatedSkein.plusBasis` under the quotient
map, that is the set of the classes of the simple diagrams with all states `+`, in the positive
order.

See more: costantino-le-stated-skein p.55
Convention: r is the source's q^(1/2); outside punctured bordered surfaces the set is not claimed to be a basis. -/
def reducedPlusBasis : Set (ReducedStatedSkein o R r) :=
  ReducedStatedSkein.ofStatedSkein o R r '' plusBasis o R r

end Published2.StatedSkein
