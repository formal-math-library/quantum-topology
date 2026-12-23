/-
The action of the diffeomorphisms of a surface on its quantum Teichmüller space.
-/
import Canon.QuantumTeichmuller.ModularGroupoid
import Canon.QuantumTeichmuller.QuantumTeichmullerSpace

/-!
# The action of a diffeomorphism on the quantum Teichmüller space

An orientation-preserving diffeomorphism of a surface carries an ideal triangulation `T` to an
ideal triangulation whose edges are the images of the edges of `T`, with the same indices.  The
generators of the two Chekhov–Fock algebras satisfy the same relations, so that they are matched
by an isomorphism between the fraction algebras.  These isomorphisms commute with the coordinate
changes, and so they are glued to an automorphism of the quantum Teichmüller space.

## Main definitions

* `FareySet.IsMappingClassAction κ φ Ψ`: the automorphism `Ψ` of the quantum Teichmüller space
  is the action of the diffeomorphism with the lift `φ` to the Farey set.
-/

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R]

/-- The automorphism `Ψ` of the quantum Teichmüller space of a surface is the *action of the
diffeomorphism* of the surface that lifts to the symmetry `φ` of the Farey set.  This means that
`Ψ` is glued from isomorphisms between the fraction algebras of the triangulations: there is a
family of isomorphisms `A T`, from the fraction algebra of each ideal triangulation `T` to the
fraction algebra of its image `T.map φ` under the diffeomorphism, such that

* `A T` sends the generator `X i` of every inner edge `i` of `T` to the generator of the image
  of this edge, the edge of `T.map φ` with the same index `i`;
* for every element `x` of the space and every triangulation `T`, the representative of `Ψ x`
  in the fraction algebra of `T.map φ` is the image under `A T` of the representative of `x` in
  the fraction algebra of `T`.

See more: bonahon-liu-quantum-teichmuller-representations p.32
See more: bonahon-liu-quantum-teichmuller-representations p.33
Convention: the surface is given by its universal cover and its Farey set, and an orientation-preserving diffeomorphism acts through a lift `φ` to the Farey set, an element of `FareySet.orderNormalizer`; an element of the quantum Teichmüller space is the family of its representatives in the fraction algebras on the inner edges, over a commutative domain `R` with a unit `κ` in the place of the complex numbers and of `q`. -/
def IsMappingClassAction (κ : Rˣ) (φ : orderNormalizer G C)
    (Ψ : quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ) :
    Prop :=
  ∃ A : ∀ T : IdealTriangulation G p cusp ι,
      T.InnerFractionAlgebra R κ ≃ₐ[R] (T.map φ).InnerFractionAlgebra R κ,
    (∀ (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
      (hi' : (T.map φ).IsInnerEdge i),
      A T (T.innerFractionGen κ i hi) = (T.map φ).innerFractionGen κ i hi') ∧
    ∀ (x : quantumTeichmullerSpace G p cusp ι κ) (T : IdealTriangulation G p cusp ι),
      (Ψ x).1 (T.map φ) = A T (x.1 T)

end FareySet
