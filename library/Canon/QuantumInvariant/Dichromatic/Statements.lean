/-
Statements about the dichromatic invariant and the Crane–Yetter state sum.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Bordism.Basic
import Canon.HandleCalculus.CraneYetterInvariant
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Manifold.Signature
import Canon.QuantumInvariant.Dichromatic
import Canon.QuantumInvariant.Dichromatic.DoubleTwist
import Canon.TensorCat.DrinfeldCenter.Embedding
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RepresentationTheory.FDRep

/-!
# The theorems of Bärenz and Barrett on dichromatic invariants

* `Dichromatic.existsUnique_isInvariant`: the dichromatic invariant of a pivotal functor is an
  invariant of closed oriented smooth 4-manifolds.
* `Dichromatic.isInvariant_id_iff_stateSum`: the Crane–Yetter invariant is the invariant of a
  full inclusion in a modular category, in a modular category that of the identity functor.
* `Dichromatic.isInvariant_iff_card_hom_fundamentalGroup`: the invariant of the inclusion of
  `Rep G` in `Z(Vec_G)` counts the homomorphisms from the fundamental group to `G`.
* `Dichromatic.exists_stateSum_ne_of_signature_eq_of_eulerCharacteristic_eq`: a non-modular
  Crane–Yetter invariant is finer than the signature and the Euler characteristic.
-/

universe w v v' u u'

namespace Dichromatic

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

/-- **Independence of the handle decomposition (Bärenz–Barrett).**  Let `k` be an algebraically
closed field of characteristic zero, `C` a spherical fusion category, `D` a ribbon fusion category
with twist `θ` that is the identity on every transparent simple object, and `F : C ⥤ D` a
`k`-linear pivotal functor.  Then `dim Ω_C`, `dim Ω_D` and `dim (FΩ_C)'` are not zero, and every
closed connected oriented smooth 4-manifold `W` has exactly one scalar that is the value of its
presentations by dotted framed links, and oriented diffeomorphic manifolds have the same one.

Catalogue: qt-thm-w-barenzbarrett-dichromatic-invariant-of-closed-4
First proved or stated (we believe): Petit (2008), The dichromatic invariants of smooth 4-manifolds [full ribbon inclusions, up to normalisation]; Bärenz, Barrett (2016), Dichromatic state sum models for four-manifolds from pivotal functors [general case]. -/
theorem existsUnique_isInvariant {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] (θ : 𝟭 D ≅ 𝟭 D) (hD : IsPremodular k θ)
    (hθ : ∀ Y : D, Simple Y → TensorCat.mugerCenter D Y → θ.hom.app Y = 𝟙 Y)
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    (hF : letI : PivotalCategoryB D := twistPivotal θ hD.2.1; IsPivotalFunctor F) :
    kirbyDim k C ≠ 0 ∧
      premodularDim k θ ≠ 0 ∧ transparentDim k θ F ≠ 0 ∧
      ∀ (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
        [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
        [ConnectedSpace W] (o : Manifold.Orientation (𝓡 4) W),
        (∃! z : k, IsInvariant k θ F W o z) ∧
          ∀ (W' : Type) [TopologicalSpace W'] [T2Space W'] [SecondCountableTopology W']
            [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W'] [IsManifold (𝓡 4) ∞ W'] [CompactSpace W']
            [ConnectedSpace W'] (o' : Manifold.Orientation (𝓡 4) W'),
            o.Diffeomorphic o' → ∀ z : k, IsInvariant k θ F W o z ↔ IsInvariant k θ F W' o' z :=
  sorry

/-- **The identity functor gives the Crane–Yetter invariant (Bärenz–Barrett).**  Let the field
`k` have characteristic zero and be algebraically closed, and let `C` be a fusion category over it
with a braiding and a twist that make it ribbon, taken with the spherical structure of that
twist.  Every closed connected oriented smooth 4-manifold `W` has one
scalar that is its Crane–Yetter invariant and no other, and:

* if `C` is modular, it is the one dichromatic invariant of the identity functor of `C`;
* it is the one dichromatic invariant of every full linear braided functor from `C` to a modular
  category `D` that preserves the twist;
* such a functor exists: the inclusion `X ↦ (X, c_{X,-})` of `C` into its Drinfeld centre is
  full, faithful, linear and braided, and the centre, with the linear structure of `C`, has duals
  and a twist that make it modular and the inclusion ribbon; so the number is also the one
  dichromatic invariant of this inclusion.

Catalogue: qt-thm-w-identity-functor-dichromatic-invariant-is-craney
First proved or stated (we believe): Crane, Kauffman, Yetter (1994), State-sum invariants of 4-manifolds [state-sum invariance, general modular case]; Roberts (1995), Skein theory and Turaev–Viro invariants [modular case, quantum sl_2]; Bärenz, Barrett (2016), Dichromatic state sum models for four-manifolds from pivotal functors [general case].
See more: barenz-barrett-dichromatic-state-sum p.42
Convention: for degenerate `C` the inclusion is into a modular category, as on p. 41: with `id` the claim fails as we read it (`exists_isInvariant_id_ne_stateSum`). The sum has the matched scale `N ^ (1 - χ)` of p. 41: unscaled it fails as we read it too (`S⁴`: `1` against `N`). `W` is connected: one 0-handle. -/
theorem isInvariant_id_iff_stateSum {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    [ConnectedSpace W] (o : Manifold.Orientation (𝓡 4) W) :
    letI : PivotalCategoryB C := twistPivotal θ hC.2.1
    ∃ z : k, (∀ z' : k, HandleCalculus.IsCraneYetterInvariant k θ W o z' ↔ z' = z) ∧
      (HasTrivialMugerCenter C → ∀ z' : k, IsInvariant k θ (𝟭 C) W o z' ↔ z' = z) ∧
      (∀ (D : Type u') [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
        [BraidedCategory D] [RightRigidCategory D] (θD : 𝟭 D ≅ 𝟭 D),
        IsModular k θD →
          ∀ (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Full],
            IsRibbonFunctor F θ θD → ∀ z' : k, IsInvariant k θD F W o z' ↔ z' = z) ∧
      ∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C))
        (_ : RightRigidCategory (DrinfeldCenter C))
        (θZ : 𝟭 (DrinfeldCenter C) ≅ 𝟭 (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C ∧ IsModular k θZ ∧
          (DrinfeldCenter.ofBraided C).Additive ∧ (DrinfeldCenter.ofBraided C).Linear k ∧
          (DrinfeldCenter.ofBraided C).Full ∧ (DrinfeldCenter.ofBraided C).Faithful ∧
          IsRibbonFunctor (DrinfeldCenter.ofBraided C) θ θZ ∧
          ∀ z' : k, IsInvariant k θZ (DrinfeldCenter.ofBraided C) W o z' ↔ z' = z :=
  sorry

/-- **The untwisted Dijkgraaf–Witten model (Bärenz–Barrett).**  Let `G` be a finite group,
`C = Rep G` with its standard pivotal structure, and `D = Z(Vec_G)` with the induced pivotal
structure and its twist, a modular category whose simple objects have positive integral
dimensions.  Then `dim Ω_C = |G|` and `dim Ω_D = |G| ^ 2`; there is a full ribbon inclusion of
`C`, with the symmetric braiding and trivial twist, as the full subcategory of the objects
supported in the degree `e`; and for every such functor `F` and every closed connected oriented smooth 4-manifold
`M`, the value of every presentation of `M` by a dotted framed link, and of some presentation, is
`|G| * Z_DW(M)`, with `Z_DW(M) = |Hom(π₁ M, G)| / |G|`.

Catalogue: qt-thm-w-dichromatic-invariant-of-a-finite-group-represen
First proved or stated (we believe): Bärenz, Barrett (2016), Dichromatic state sum models for four-manifolds from pivotal functors. -/
theorem isInvariant_iff_card_hom_fundamentalGroup (G : Type) [Group G] [Finite G] :
    ∃ hC : IsTwist (Iso.refl (𝟭 (FDRep ℂ G))),
      letI : PivotalCategoryB (FDRep ℂ G) := twistPivotal (Iso.refl _) hC
      IsModular ℂ (doubleTwist ℂ G) ∧
        (∀ Y : DrinfeldCenter (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)), Simple Y →
          ∃ n : ℕ, 0 < n ∧ ribbonScalarDim ℂ (doubleTwist ℂ G) Y = n) ∧
        kirbyDim ℂ (FDRep ℂ G) = Nat.card G ∧
        premodularDim ℂ (doubleTwist ℂ G) = (Nat.card G : ℂ) ^ 2 ∧
        (∃ (F : FDRep ℂ G ⥤ DrinfeldCenter (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)))
            (_ : F.Monoidal), IsUnitDegreeInclusion F) ∧
        ∀ (F : FDRep ℂ G ⥤ DrinfeldCenter (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)))
          [F.Monoidal], IsUnitDegreeInclusion F →
          ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
            [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [CompactSpace M]
            [ConnectedSpace M] (o : Manifold.Orientation (𝓡 4) M) (x : M) (z : ℂ),
            IsInvariant ℂ (doubleTwist ℂ G) F M o z ↔
              z = (Nat.card G : ℂ) *
                ((Nat.card (FundamentalGroup M x →* G) : ℂ) / (Nat.card G : ℂ)) :=
  sorry

/-- **The Crane–Yetter invariant of a non-modular category is stronger than signature and Euler
characteristic (Bärenz–Barrett).**  The Crane–Yetter invariant is the state sum of Crane, Kauffman
and Yetter in the normalisation of Bärenz and Barrett.  There are three claims.

* A ribbon fusion category over the complex numbers is non-modular, that is, its S-matrix is
  degenerate, if and only if it has a transparent simple object that is not the unit.
* For every ribbon fusion category over the complex numbers, modular or not, and every closed
  connected oriented smooth 4-manifold the invariant has one value, and this number is the
  dichromatic invariant of every full ribbon inclusion of the category in a modular category.  It
  is the dichromatic invariant of the identity functor on all these manifolds if and only if the
  category is modular.
* There are a ribbon fusion category `C` over the complex numbers with a transparent simple object
  that is not the unit, and two closed connected oriented smooth 4-manifolds with the same
  signature and the same Euler characteristic, on which the invariant of `C` has one value each,
  two different numbers.  These two numbers are the dichromatic invariants of every full ribbon
  inclusion of `C` in a modular category, and the state sums themselves, before normalising,
  differ too, so the claim does not depend on the power of the dimension in the normalisation.
  The dichromatic invariant of the identity functor of this `C` has one and the same value on
  both manifolds, so it is no multiple of the invariant of `C` by a function of the signature and
  the Euler characteristic.

Catalogue: qt-thm-w-craneyetter-invariants-of-non-modular-categories
First proved or stated (we believe): Rehren (1990), Braid group statistics and their superselection rules [modularity criterion, unitary case]; Beliakova, Blanchet (2001), Modular categories of types B, C and D [modularity criterion, general case]; Bärenz, Barrett (2016), Dichromatic state sum models for four-manifolds from pivotal functors [comparison and separation].
See more: barenz-barrett-dichromatic-state-sum p.31
See more: barenz-barrett-dichromatic-state-sum p.36
See more: barenz-barrett-dichromatic-state-sum p.41
Convention: the normalisation is p. 41's, the state sum times `N ^ (1 - χ)`, the dichromatic invariant of a full inclusion in a modular category; the identity functor of a non-modular category gives another invariant, for which the claim fails as we read it (p. 31: it depends only on σ and χ). For modular C both agree. -/
theorem exists_stateSum_ne_of_signature_eq_of_eulerCharacteristic_eq :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C), IsPremodular ℂ θ →
        (¬ IsModular ℂ θ ↔
          ∃ X : C, Simple X ∧ TensorCat.mugerCenter C X ∧ IsEmpty (X ≅ 𝟙_ C))) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ),
      letI : PivotalCategoryB C := twistPivotal θ hC.2.1
      (∀ (W : BordismB.ClosedOrientedManifold 4) [ConnectedSpace W.carrier],
        ∃ z : ℂ,
          (∀ z', HandleCalculus.IsCraneYetterInvariant ℂ θ W.carrier W.orientation z' ↔ z' = z) ∧
          ∀ (D : Type u) [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
            [BraidedCategory D] [RightRigidCategory D] (θD : 𝟭 D ≅ 𝟭 D),
            IsModular ℂ θD → ∀ (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] [F.Full],
              IsRibbonFunctor F θ θD →
                ∀ z', IsInvariant ℂ θD F W.carrier W.orientation z' ↔ z' = z) ∧
      ((∀ (W : BordismB.ClosedOrientedManifold 4) [ConnectedSpace W.carrier] (z : ℂ),
        IsInvariant ℂ θ (𝟭 C) W.carrier W.orientation z ↔
          HandleCalculus.IsCraneYetterInvariant ℂ θ W.carrier W.orientation z) ↔
            IsModular ℂ θ)) ∧
    (∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
      (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ),
      (∃ X : C, Simple X ∧ TensorCat.mugerCenter C X ∧ IsEmpty (X ≅ 𝟙_ C)) ∧
      ∃ (W₁ W₂ : BordismB.ClosedOrientedManifold 4) (z₁ z₂ : ℂ),
        ConnectedSpace W₁.carrier ∧ ConnectedSpace W₂.carrier ∧
        (∃ s : ℤ, Manifold.IsSignature 1 W₁.orientation s ∧
          Manifold.IsSignature 1 W₂.orientation s) ∧
        AlgebraicTopology.eulerCharacteristic W₁.carrier =
          AlgebraicTopology.eulerCharacteristic W₂.carrier ∧
        (∀ z, HandleCalculus.IsCraneYetterInvariant ℂ θ W₁.carrier W₁.orientation z ↔ z = z₁) ∧
        (∀ z, HandleCalculus.IsCraneYetterInvariant ℂ θ W₂.carrier W₂.orientation z ↔ z = z₂) ∧
        z₁ ≠ z₂ ∧
        (letI : PivotalCategoryB C := twistPivotal θ hC.2.1
        ∀ (D : Type 1) [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
          [BraidedCategory D] [RightRigidCategory D] (θD : 𝟭 D ≅ 𝟭 D),
          IsModular ℂ θD → ∀ (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] [F.Full],
            IsRibbonFunctor F θ θD →
              (∀ z, IsInvariant ℂ θD F W₁.carrier W₁.orientation z ↔ z = z₁) ∧
              ∀ z, IsInvariant ℂ θD F W₂.carrier W₂.orientation z ↔ z = z₂) ∧
        (letI : PivotalCategoryB C := twistPivotal θ hC.2.1
        ∃ z₀ : ℂ, (∀ z, IsInvariant ℂ θ (𝟭 C) W₁.carrier W₁.orientation z ↔ z = z₀) ∧
          ∀ z, IsInvariant ℂ θ (𝟭 C) W₂.carrier W₂.orientation z ↔ z = z₀) ∧
        ∀ (T₁ : TriangulationB W₁.carrier) (T₂ : TriangulationB W₂.carrier) (s₁ s₂ : ℂ),
          T₁.IsOfClass (𝓡 4) 1 → T₂.IsOfClass (𝓡 4) 1 →
            CraneYetter.IsStateSum ℂ θ W₁.carrier W₁.orientation T₁ s₁ →
              CraneYetter.IsStateSum ℂ θ W₂.carrier W₂.orientation T₂ s₂ → s₁ ≠ s₂) :=
  sorry

end Dichromatic
