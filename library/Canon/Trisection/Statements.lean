/-
Invariants of 4-manifolds from Hopf triplets: statements.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.CraneYetter.InvariantValue
import Canon.EulerStructure.Canonical
import Canon.FurtherTheory.TwoSidedIntegral
import Canon.HandleCalculus.Cosemisimple
import Canon.Hopf.DoubleTriplet
import Canon.Hopf.FDRep.RibbonCategory
import Canon.Hopf.Integral
import Canon.Trisection.Invariant
import Canon.Trisection.Manifold

/-!
# The trisection invariants of Chaidez, Cotler and Cui

* `Trisection.exists_normalisation_isMove_invariant`: the state sum of a semisimple admissible
  Hopf triplet on trisection diagrams, normalised by a function of the parameters, is an
  invariant of oriented 4-manifolds.
* `Trisection.invariantValue_quasitriangularTriplet_eq_craneYetter`: for the triplet of a
  semisimple quasitriangular Hopf algebra it is the Crane–Yetter invariant up to a power of
  the dimension.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Trisection

/-- **Hopf triplet state sums on trisection diagrams give 4-manifold invariants**
(Chaidez–Cotler–Cui).  Let `(A, B, C)` with pairings `P`, `Q`, `R` be a semisimple Hopf
triplet over `ℂ`.  Then:

* each of the three algebras is involutory and cosemisimple, and has exactly one two-sided
  integral `Λ` with `ε Λ = 1`;
* every trisection diagram has a datum, and the trisection bracket of its datum is the same for
  diffeomorphic diagrams; in particular it depends neither on the orientations nor on the base
  points of the curves;
* every closed connected oriented smooth 4-manifold has a balanced diagram, and a diagram
  determines its 4-manifold up to orientation preserving diffeomorphism;
* balanced diagrams of diffeomorphic manifolds are related by diffeomorphisms, isotopies, moves and
  their inverses;
* if the bracket of the standard stabilising datum is not zero, there is a nowhere zero
  function `N` of `(g; k 0, k 1, k 2)` for which `N` times the bracket is unchanged by
  diffeomorphisms, isotopies and moves, and the product is the same for all balanced diagrams of
  diffeomorphic manifolds.

Catalogue: qt-thm-w-hopf-triplet-state-sums-on-trisection-diagrams-g
First proved or stated (we believe): Chaidez–Cotler–Cui (2019), 4-Manifold Invariants From Hopf Algebras; Gay–Kirby (2012), Trisecting 4-manifolds [facts about trisections].
See more: ccc-4-manifold-invariants p.12

Convention: with plain pairings the text, as we formalise it, fails in Lean (`PlainTriplet.exists_not_exists_normalisation`), as three colours in a cycle cannot all cross in one direction: the pairings are the source's doublets (cop-dual), with identity (c) clockwise; uniqueness up to moves needs equal k i - k j, which every move keeps; diagrams of a manifold are balanced, with one number `k` for the three pairs of systems, as the source defines them; the state sum is the source's bracket, whose curves carry the cotraces `dim • Λ`, a factor that `N` takes up. -/
theorem exists_normalisation_isMove_invariant {A B C : Type} [Ring A] [HopfAlgebra ℂ A]
    [FiniteDimensional ℂ A] [Ring B] [HopfAlgebra ℂ B] [FiniteDimensional ℂ B] [Ring C]
    [HopfAlgebra ℂ C] [FiniteDimensional ℂ C] [IsSemisimpleRing A] [IsSemisimpleRing B]
    [IsSemisimpleRing C] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (Q : B →ₗ[ℂ] C →ₗ[ℂ] ℂ)
    (R : C →ₗ[ℂ] A →ₗ[ℂ] ℂ) (h : Hopf.IsTriplet P Q R) :
    (Hopf.IsInvolutory ℂ A ∧ Hopf.IsInvolutory ℂ B ∧ Hopf.IsInvolutory ℂ C) ∧
    (HandleCalculus.IsCosemisimple ℂ A ∧ HandleCalculus.IsCosemisimple ℂ B ∧
      HandleCalculus.IsCosemisimple ℂ C) ∧
    ((∃! Λ : A, FurtherTheory.IsTwoSidedIntegral ℂ Λ ∧
        Coalgebra.counit (R := ℂ) Λ = 1) ∧
      (∃! Λ : B, FurtherTheory.IsTwoSidedIntegral ℂ Λ ∧
        Coalgebra.counit (R := ℂ) Λ = 1) ∧
      ∃! Λ : C, FurtherTheory.IsTwoSidedIntegral ℂ Λ ∧
        Coalgebra.counit (R := ℂ) Λ = 1) ∧
    (∀ T : Diagram, ∃ D : Code T.genus, IsCode T D) ∧
    (∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
      ConnectedSpace X.carrier →
        ∃ T : Diagram, T.k 0 = T.k 1 ∧ T.k 1 = T.k 2 ∧ IsDiagramOf T X) ∧
    (∀ (T : Diagram) (X X' : Manifold.OrientedManifold.{0} (𝓡 4)),
      IsDiagramOf T X → IsDiagramOf T X' →
        ∃ ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier, X.orientation.Preserves X'.orientation ψ) ∧
    (∀ (T T' : Diagram) (X X' : Manifold.OrientedManifold.{0} (𝓡 4)),
      CompactSpace X.carrier → ConnectedSpace X.carrier →
      CompactSpace X'.carrier → ConnectedSpace X'.carrier →
      (∃ ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier, X.orientation.Preserves X'.orientation ψ) →
      IsDiagramOf T X → IsDiagramOf T' X' →
      T.k 0 = T.k 1 → T.k 1 = T.k 2 → T'.k 0 = T'.k 1 → T'.k 1 = T'.k 2 →
        Relation.EqvGen (fun S S' => IsDiffeomorphic S S' ∨ IsIsotopic S S' ∨ IsMove S S') T T') ∧
    (∀ (T T' : Diagram) (D : Code T.genus) (D' : Code T'.genus),
      IsDiffeomorphic T T' → IsCode T D → IsCode T' D' → D.bracket P Q R = D'.bracket P Q R) ∧
    (Code.stabilising.bracket P Q R ≠ 0 →
      ∃ N : ℕ → (Fin 3 → ℕ) → ℂ, (∀ g k, N g k ≠ 0) ∧
        (∀ (T T' : Diagram) (D : Code T.genus) (D' : Code T'.genus),
          IsDiffeomorphic T T' ∨ IsIsotopic T T' ∨ IsMove T T' → IsCode T D → IsCode T' D' →
            N T.genus T.k * D.bracket P Q R = N T'.genus T'.k * D'.bracket P Q R) ∧
        ∀ (T T' : Diagram) (X X' : Manifold.OrientedManifold.{0} (𝓡 4)),
          CompactSpace X.carrier → ConnectedSpace X.carrier →
          CompactSpace X'.carrier → ConnectedSpace X'.carrier →
          (∃ ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier,
            X.orientation.Preserves X'.orientation ψ) →
          IsDiagramOf T X → IsDiagramOf T' X' →
          T.k 0 = T.k 1 → T.k 1 = T.k 2 → T'.k 0 = T'.k 1 → T'.k 1 = T'.k 2 →
          ∀ (D : Code T.genus) (D' : Code T'.genus), IsCode T D → IsCode T' D' →
            N T.genus T.k * D.bracket P Q R = N T'.genus T'.k * D'.bracket P Q R) :=
  sorry

open scoped TensorProduct in
/-- **The trisection invariant of a quasitriangular Hopf algebra is that of Crane and Yetter**
(Chaidez–Cotler–Cui).  Let `H` be a semisimple Hopf algebra over `ℂ` with a universal R-matrix
`R`.  Then `H` is cosemisimple and involutory, its Drinfeld element is a ribbon element, and
with the braiding of `R` and this twist the category of finite-dimensional representations is
premodular, every dimension being that of the vector space; the Hopf triplet of `(H, R)` is
semisimple, and the bracket of the standard stabilising diagram is the cube of `ξ = (dim H) ^ 2`.

Let `X` be a closed connected oriented smooth 4-manifold.  It has balanced diagrams and `C¹`
triangulations.  For every diagram `T` of `X`, of genus `g`, and every value `c` of the invariant of
Crane and Yetter on such a triangulation, which always has one,

* `ξ ^ (-g) ⟨T⟩ = c * (dim H) ^ (1 - χ(X))`, whether `T` is balanced or not;
* the trisection invariant of `T` is this number, and has no other value.

Catalogue: qt-thm-w-hopf-triplet-trisection-invariant-of-a-quasitria

Convention: the pivotal structure is `S² = id`, so that of the ribbon element `u`, whose balancing element is `1`; the trisection invariant takes the positive root, and its formula (p.27: for diagrams with one number `k` for the three pairs of systems) is used for all diagrams.
First proved or stated (we believe): Chaidez, Cotler, Cui (2019), 4-Manifold Invariants From Hopf Algebras; Bärenz, Barrett (2016), Dichromatic state sum models for four-manifolds from pivotal functors [dichromatic and Crane–Yetter invariants compared]. -/
theorem invariantValue_quasitriangularTriplet_eq_craneYetter {H : Type} [Ring H]
    [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H] (R : H ⊗[ℂ] H)
    (hR : Hopf.IsUniversalRMatrix ℂ R) :
    HandleCalculus.IsCosemisimple ℂ H ∧ Hopf.IsInvolutory ℂ H ∧
    IsSemisimpleRing (Hopf.quasitriangularTriplet hR).algA ∧
    IsSemisimpleRing (Hopf.quasitriangularTriplet hR).algB ∧
    IsSemisimpleRing (Hopf.quasitriangularTriplet hR).algC ∧
    Code.stabilising.bracket (Hopf.quasitriangularTriplet hR).pairAB
      (Hopf.quasitriangularTriplet hR).pairBC (Hopf.quasitriangularTriplet hR).pairCA =
        ((Module.finrank ℂ H : ℂ) ^ 2) ^ 3 ∧
    ∃ hv : Hopf.IsRibbonElement ℂ R (Hopf.drinfeldElement ℂ R),
      letI : BraidedCategory (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hv).1.1
      let θ : 𝟭 (Hopf.FDRep ℂ H) ≅ 𝟭 (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hv).1.2
      TensorCat.IsPremodular ℂ θ ∧
      (∀ V : Hopf.FDRep ℂ H, TensorCat.ribbonScalarDim ℂ θ V = (Module.finrank ℂ V.V : ℂ)) ∧
      ∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
        ConnectedSpace X.carrier →
        (∃ T : Diagram, T.k 0 = T.k 1 ∧ T.k 1 = T.k 2 ∧ IsDiagramOf T X) ∧
        (∃ K : TriangulationB X.carrier, K.IsOfClass (𝓡 4) 1) ∧
        ∀ T : Diagram, IsDiagramOf T X →
          (∃ D : Code T.genus, IsCode T D) ∧
          ∀ K : TriangulationB X.carrier, K.IsOfClass (𝓡 4) 1 →
            (∃ c : ℂ, CraneYetter.IsInvariantValue ℂ θ X.carrier X.orientation K c) ∧
            ∀ c : ℂ, CraneYetter.IsInvariantValue ℂ θ X.carrier X.orientation K c →
              (∀ D : Code T.genus, IsCode T D →
                (((Module.finrank ℂ H : ℂ) ^ 2) ^ T.genus)⁻¹ *
                  D.bracket (Hopf.quasitriangularTriplet hR).pairAB
                    (Hopf.quasitriangularTriplet hR).pairBC
                    (Hopf.quasitriangularTriplet hR).pairCA =
                  c * (Module.finrank ℂ H : ℂ) ^
                    (1 - AlgebraicTopology.eulerCharacteristic X.carrier)) ∧
              ∀ z : ℂ, IsInvariantValue (Hopf.quasitriangularTriplet hR).pairAB
                  (Hopf.quasitriangularTriplet hR).pairBC (Hopf.quasitriangularTriplet hR).pairCA
                  T z ↔
                z = c * (Module.finrank ℂ H : ℂ) ^
                  (1 - AlgebraicTopology.eulerCharacteristic X.carrier) :=
  sorry

end Trisection
