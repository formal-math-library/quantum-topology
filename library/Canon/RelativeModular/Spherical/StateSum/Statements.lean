/-
The invariance of the state sum of modified 6j-symbols.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.RelativeModular.Spherical
import Canon.RelativeModular.Spherical.AmbidextrousTrace
import Canon.RelativeModular.Spherical.ClassOnLoops
import Canon.RelativeModular.Spherical.StateSum

/-!
# The invariance of the state sum of modified 6j-symbols

The state sum of a link in a closed oriented 3-manifold with a first cohomology class does not
depend on the H-triangulation nor on the admissible colouring.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold

universe w₁ w v u

namespace RelativeModular

open AlgebraicTopology TuraevViro

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]

/-- **Triangulation independence of the modified 6j state sum.** Let `C` be a relative spherical
category with weight `b` and a modified trace on an ideal that contains the generic simple objects,
whose values at their identities are the modified dimension `d`; on an ideal the ambidextrous traces
are the modified traces (`FurtherTheory.isAmbidextrousTrace_iff_of_isIdeal`). Let `M` be a closed
connected oriented 3-manifold, `L` a set of points of `M` and `φ ∈ H¹(M; G)`.

For every H-triangulation of `(M, L)` with an admissible colouring representing `φ` the data of
the state sum exist: representatives, directions of the edges and positive numberings; there are
finitely many states and each has dual bases at the faces. The state sum is the same for all
H-triangulations, admissible colourings and data, and it is unchanged by orientation-preserving
homeomorphisms of pairs that respect the classes: with `M' = M` and the identity this is the
independence, so for an admissible triple it is an invariant `TV(M, L, φ)`.

Convention: `C` need only be pivotal, as on p.25 of the source, and the isomorphisms `w_i` of the basic data there are not asked for, so that a generic simple object may have the Frobenius–Schur indicator `-1`; manifolds carry a C¹ structure; `L` is a link as soon as `(M, L)` has an H-triangulation; `φ` is taken in `H¹(M; G)`.

Catalogue: qt-thm-w-triangulation-independence-of-the-geerpatureau-m
First proved or stated (we believe): Geer, Patureau-Mirand, Turaev (2009), Modified 6j-symbols and 3-manifold invariants. -/
theorem stateSum_independent (𝒞 : G → ObjectProperty C) (X : Set G) (d b : C → k)
    (hC : IsRelativeSpherical k 𝒞 X d)
    (hd : ∃ (I : ObjectProperty C) (t : ∀ V : C, (V ⟶ V) →ₗ[k] k), ModifiedTrace.IsIdeal I ∧
      FurtherTheory.IsAmbidextrousTrace k I t ∧
        ∀ V, IsGenericSimple k 𝒞 X V → I V ∧ t V (𝟙 V) = d V)
    (hb : IsStateSumWeight k 𝒞 X b)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) (L : Set M) (φ : singularCohomologyB ℤ M G 1) :
    (∀ (H : HTriangulation M L) (Φ : H.Colouring G),
      Φ.IsAdmissible X → Φ.Represents (onLoops φ) →
        Nonempty H.EdgeDirection ∧ Nonempty (RepresentativeSystem k 𝒞 X) ∧
        (∃ π, H.tri.IsPositiveNumbering o π) ∧
        ∀ (ε : H.EdgeDirection) (π : H.tri.Tet → Equiv.Perm (Fin 4))
          (A : RepresentativeSystem k 𝒞 X), H.tri.IsPositiveNumbering o π →
            (H.states Φ ε A).Finite ∧
              ∀ c ∈ H.states Φ ε A, Nonempty (H.FaceBases k 𝒞 X d c ε π)) ∧
    ∀ {M' : Type} [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M'] [CompactSpace M']
      [ConnectedSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
      (o' : Manifold.Orientation (𝓡 3) M') (L' : Set M') (φ' : singularCohomologyB ℤ M' G 1)
      (e : M ≃ₜ M'), o.HomeomorphPreserves o' e → e '' L = L' →
      singularCohomologyB.map ℤ G 1 (e : C(M, M')) φ' = φ →
      ∀ (H : HTriangulation M L) (Φ : H.Colouring G) (hΦ : Φ.IsAdmissible X)
        (ε : H.EdgeDirection) (π : H.tri.Tet → Equiv.Perm (Fin 4))
        (hπ : H.tri.IsPositiveNumbering o π) (A : RepresentativeSystem k 𝒞 X)
        (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π)
        (H' : HTriangulation M' L') (Φ' : H'.Colouring G) (hΦ' : Φ'.IsAdmissible X)
        (ε' : H'.EdgeDirection) (π' : H'.tri.Tet → Equiv.Perm (Fin 4))
        (hπ' : H'.tri.IsPositiveNumbering o' π') (A' : RepresentativeSystem k 𝒞 X)
        (B' : ∀ c ∈ H'.states Φ' ε' A', H'.FaceBases k 𝒞 X d c ε' π'),
        Φ.Represents (onLoops φ) → Φ'.Represents (onLoops φ') →
          H.stateSum o d b Φ hΦ ε π hπ A B = H'.stateSum o' d b Φ' hΦ' ε' π' hπ' A' B' := sorry

end RelativeModular
