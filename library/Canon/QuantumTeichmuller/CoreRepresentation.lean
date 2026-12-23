/-
Representations of the polynomial core of the quantum Teichmüller space.
-/
import Canon.QuantumTeichmuller.ClusterSeed
import Canon.QuantumTeichmuller.ModularGroupoid

/-!
# Representations of the polynomial core

The fraction algebras of the Chekhov–Fock algebras of the ideal triangulations are identified by
the coordinate changes, but they have no finite-dimensional representations.  A representation
of the polynomial core is instead a family of representations, one of the Chekhov–Fock algebra
of every ideal triangulation on one vector space, compatible with the coordinate changes: the
image of a generator is a quotient `P * Q⁻¹` with `Q` invertible in the representation.

## Main definitions

* `FareySet.CoreRepresentation G p cusp ι κ V`: the representations of the polynomial core on `V`.
* `FareySet.CoreRepresentation.IsIrreducible ρ`: the representation is irreducible.
* `FareySet.CoreRepresentation.IsIsomorphic ρ τ`: the two representations are isomorphic.
* `FareySet.CoreRepresentation.IsIntertwiner ρ Φ L`: the automorphism `L` of the space intertwines
  `ρ` with its composition with the action of the symmetry `Φ`.
-/

namespace FareySet

open IdealTriangulation

variable {S : Type*} [TopologicalSpace S] (G : Type*) {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  (p : E → S) (cusp : C → Filter E) (ι : Type*) [Fintype ι]

/-- A *representation of the polynomial core* on the module `V`: a family `hom`, of a
representation on `V` of the Chekhov–Fock algebra of every ideal triangulation, any two members
of which are compatible under the coordinate changes `Θ`.  For triangulations `T`, `T'` and a
generator `X'` of `T'` there are `P`, `Q` in the algebra of `T` with `Θ T T' X' = P * Q⁻¹` in
the fraction algebra, `hom T Q` invertible and `hom T' X' = hom T P * (hom T Q)⁻¹`.

See more: bonahon-liu-quantum-teichmuller-representations p.24 ; bonahon-liu-quantum-teichmuller-representations p.22
Convention: indexed by triangulations with edges in `ι`; algebras on the inner edges (all, without boundary), over a commutative domain with a unit `κ` in place of `q`; `Θ` is the one family of coordinate changes; the denominator `Q` is non-zero, as it is when `V` is non-zero. -/
structure CoreRepresentation [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (κ : Rˣ)
    (V : Type*) [AddCommGroup V] [Module R V] where
  /-- The representations of the Chekhov–Fock algebras. -/
  hom : ∀ T : IdealTriangulation G p cusp ι, T.InnerChekhovFock R κ →ₐ[R] Module.End R V
  /-- Any two of them are compatible under the coordinate changes. -/
  compatible : ∃ Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
    IsCoordinateChange κ Θ ∧
    ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (hi : T'.IsInnerEdge i),
      ∃ P Q : T.InnerChekhovFock R κ, Q ≠ 0 ∧ IsUnit (hom T Q) ∧
        Θ T T' (T'.innerFractionGen κ i hi) =
          Skein.QuantumTorus.toFractionField κ T.edgeFormInner P *
            (Skein.QuantumTorus.toFractionField κ T.edgeFormInner Q)⁻¹ ∧
        hom T' (InnerChekhovFock.gen κ T' i hi) = hom T P * Ring.inverse (hom T Q)

variable {G p cusp ι} [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] {κ : Rˣ}
  {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

namespace CoreRepresentation

/-- A representation of the polynomial core is *irreducible* when its space is non-zero and no
subspace other than `0` and the whole space is invariant under all the members of the family.

See more: bonahon-liu-quantum-teichmuller-representations p.25 ; bonahon-liu-quantum-teichmuller-representations p.33
Convention: irreducibility is that of the family; a family with one irreducible member is irreducible. -/
def IsIrreducible (ρ : CoreRepresentation G p cusp ι κ V) : Prop :=
  Nontrivial V ∧ ∀ U : Submodule R V,
    (∀ (T : IdealTriangulation G p cusp ι) (X : T.InnerChekhovFock R κ), ∀ v ∈ U,
      ρ.hom T X v ∈ U) → U = ⊥ ∨ U = ⊤

/-- Two representations of the polynomial core are *isomorphic* when one linear isomorphism of
their spaces carries every member of the first to the member of the second at the same
triangulation.

See more: bonahon-liu-quantum-teichmuller-representations p.34 ; bonahon-liu-quantum-teichmuller-representations p.28
Convention: the relation is defined for representations on spaces in any universes. -/
def IsIsomorphic (ρ : CoreRepresentation G p cusp ι κ V)
    (τ : CoreRepresentation G p cusp ι κ W) : Prop :=
  ∃ B : V ≃ₗ[R] W, ∀ (T : IdealTriangulation G p cusp ι) (X : T.InnerChekhovFock R κ),
    τ.hom T X = B.conj (ρ.hom T X)

/-- The automorphism `L` of `V` *intertwines* the representation `ρ` with `ρ ∘ φ`, for the
diffeomorphism with the lift `Φ`: `ρ (φ X) = L * ρ X * L⁻¹` for every element `X`.  Here `φ` maps
the algebra of each triangulation `T` to that of the image `T.map Φ` by sending every generator
to the generator of the image edge, which has the same index, and `ρ ∘ φ` is the family of the
representations `ρ.hom (T.map Φ) ∘ φ`, so that `L` is an isomorphism from `ρ` to `ρ ∘ φ`.

See more: bonahon-liu-quantum-teichmuller-representations p.35 ; bonahon-liu-quantum-teichmuller-representations p.33 ; bonahon-liu-quantum-teichmuller-representations p.21
Convention: the polynomial core is, as p.21 defines it, the family of all Chekhov–Fock algebras inside the fraction algebra, not their intersection, so `X` runs over each of them and `ρ ∘ φ` is the family `ρ_φ(λ) ∘ φ_λ` of p.33; the diffeomorphism acts through a lift `Φ` to the Farey set. -/
def IsIntertwiner (ρ : CoreRepresentation G p cusp ι κ V) (Φ : orderNormalizer G C)
    (L : V ≃ₗ[R] V) : Prop :=
  ∀ T : IdealTriangulation G p cusp ι,
    ∃ A : T.InnerChekhovFock R κ →ₐ[R] (T.map Φ).InnerChekhovFock R κ,
      (∀ (i : ι) (hi : T.IsInnerEdge i) (hi' : (T.map Φ).IsInnerEdge i),
        A (InnerChekhovFock.gen κ T i hi) = InnerChekhovFock.gen κ (T.map Φ) i hi') ∧
      ∀ X : T.InnerChekhovFock R κ, ρ.hom (T.map Φ) (A X) = L.conj (ρ.hom T X)

end CoreRepresentation

end FareySet
