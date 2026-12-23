/-
The classes of links in the skein algebras of a marked surface, as homomorphisms of monoids.
-/
import Canon.Skein.MarkedSkeinModule
import Canon.Lemmas.Skein.MullerAlgebra

/-!
# The class of a link in the skein algebra

The isotopy classes of links of a marked surface form a monoid under stacking, and the class of a
link in the skein algebra depends only on its isotopy class.  Sending an isotopy class to its
class in the skein algebra is a homomorphism from this monoid to the multiplicative monoid of the
algebra.  This file defines it for the two skein algebras of a marked surface: the Kauffman
bracket skein algebra, where an arc is not removed, and Muller's skein algebra, where a
contractible arc is zero.

## Main definitions

* `Published2.MarkedSkein.linkClass o B R A`: the class of a link of `(F, B)` in its Kauffman
  bracket skein algebra.
* `Published2.MarkedSkein.tangleClass o P R q`: the class of a `P`-tangle in Muller's skein
  algebra of `(S, P)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.MarkedSkein

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- The **class of a link in the Kauffman bracket skein algebra** of the marked surface `(F, B)`:
the homomorphism `L(F, B) → S(F, B)` from the monoid of isotopy classes of links of `(F, B)`,
the empty link included, to the multiplicative monoid of the skein algebra, which sends the
isotopy class of a link to the image of the corresponding basis element of `R L(F, B)` in the
quotient by the skein relations.  In both monoids the second factor of a product lies on top of
the first, and the unit is the empty link.

See more: przytycki-sikora-skein-algebras-surfaces p.1
See more: przytycki-sikora-skein-algebras-surfaces p.2
Convention: the source has a surface `F` and finitely many points `B` of its boundary; any other oriented manifold and set of points get the same formula as default. -/
def linkClass (o : Manifold.Orientation I F) (B : Set F) (R : Type*) [CommRing R] (A : Rˣ) :
    MarkedLinkClass I B →* MarkedSkeinModule o B R A where
  toFun c := Submodule.Quotient.mk (Finsupp.single c 1)
  map_one' := rfl
  map_mul' c d := by
    refine ((RelatorAlgebra.mk_single_mul_mk_single _
      (mapDomain_mul_left_mem_span_markedSkeinRelators o B R A)
      (mapDomain_mul_right_mem_span_markedSkeinRelators o B R A) c d 1 1).trans ?_).symm
    rw [mul_one]

/-- The **class of a tangle in Muller's skein algebra** of the marked surface `(S, P)`: the
homomorphism `X ↦ [X]` from the monoid of isotopy classes of `P`-tangles, the empty tangle
included, to the multiplicative monoid of the skein algebra.  In both monoids the first factor of
a product is stacked above the second, and the unit is the empty tangle.

See more: muller-skein-cluster-marked-surfaces p.10
See more: muller-skein-cluster-marked-surfaces p.12
See more: le-triangular p.28
Convention: links are tangles in the thickened surface with distinct heights over a marked point; the strand that passes over in a diagram is the higher one; the source has a surface and finitely many boundary points, other manifolds and sets get the same formula as default. -/
def tangleClass (o : Manifold.Orientation I F) (P : Set F) (R : Type*) [CommRing R] (q : Rˣ) :
    StatedTangle.Class I P Unit →* MullerSkein o P R q where
  toFun c := Submodule.Quotient.mk (Finsupp.single c 1)
  map_one' := rfl
  map_mul' c d := by
    induction c using Quot.ind with | _ T₁ =>
    induction d using Quot.ind with | _ T₂ =>
    exact (MullerSkein.mk_mul_mk o P R q T₁ T₂).symm

end Published2.MarkedSkein
