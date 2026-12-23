/-
The isomorphism between Chekhov–Fock algebras induced by a diffeomorphism of the surface.
-/
import Canon.Lemmas.QuantumTeichmuller.SymmetryAction

/-!
# The isomorphism of Chekhov–Fock algebras induced by a diffeomorphism

An orientation-preserving diffeomorphism of a surface carries an ideal triangulation `T` to an
ideal triangulation whose edges are the images of the edges of `T`, with the same indices.  The
edges of the two triangulations are arranged in the same way around the punctures, so the
generators of the two Chekhov–Fock algebras satisfy the same relations, and the algebras are
isomorphic, generator by generator.

## Main definitions

* `Published2.QuantumTeichmuller.mappingClassIso q φ T`: the isomorphism from the Chekhov–Fock
  algebra of `T` to that of its image.
-/

namespace Published2.QuantumTeichmuller

open FareySet FareySet.IdealTriangulation Skein

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

/-- The *isomorphism induced by a diffeomorphism* of a surface between the Chekhov–Fock algebra of
an ideal triangulation `T` and the Chekhov–Fock algebra of the image of `T`: the isomorphism of
algebras that sends the generator `X i` of every edge `i` of `T` to the generator `X i` of the image
of this edge.  On the basis of the Weyl ordered monomials it keeps the exponents.

See more: bonahon-liu-quantum-teichmuller-representations p.32
Convention: an orientation-preserving diffeomorphism is given by a lift `φ` to the Farey set, an element of `FareySet.orderNormalizer`; the algebras have a generator for every inner edge, that is for every edge when the surface has no boundary, over any commutative ring with a unit `q`. -/
noncomputable def mappingClassIso (q : Rˣ) (φ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) :
    T.InnerChekhovFock R q ≃ₐ[R] (T.map φ).InnerChekhovFock R q :=
  QuantumTorus.FractionField.mapEquiv (innerSymmMap φ T) (edgeFormInner_innerSymmMap φ T)

end Published2.QuantumTeichmuller
