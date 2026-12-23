import Canon.Other.Proofs.Lemmas.Category.Modular.ConformedTrivialCentre
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BrodaInvariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Invariant
import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.MuegerCentre
import Canon.Other.Proofs.Category.SphericalDimension
import Canon.Other.Proofs.Manifold.BordismSignature
import Canon.Other.Proofs.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Manifold.Triangulation
import Canon.Other.Proofs.Manifold.Triangulation.Signature
import Canon.Other.Proofs.QuantumInvariant.Broda
import Canon.Other.Proofs.QuantumInvariant.StateSum.CraneYetter

/-!
# Proof: the Crane–Yetter and Broda invariants of a category with trivial centre
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

universe w v u

/-- For a ribbon fusion category with trivial Müger centre the Crane–Yetter state sum is
`ξ ^ σ D ^ χ` and Broda's invariant is `ξ ^ σ`.

Route: as in the source, by Roberts' chain mail and the encirclement lemma.
Proposition 4.1, that `ω` slides: `Modular.linkValue_eq_of_isBandSlide`, and, with Kirby's theorem
`SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`, the
invariance of its value. Lemma 6.1, encirclement: `kirbyLoop_eq` and `kirbyLoop_unit`, and
on four strands `CraneYetter.kirbyLoop_bundleCaps`. The first clause:
`isThreeConformed_of_hasTrivialMuegerCentre` and its neighbours. Chain mail, the link of a
triangulation as a state sum: `CraneYetter.colouringSum_word`.
Departures: the chain-mail link is not compared with a handlebody of the manifold; surgery on it
is identified with glued spheres (`CraneYetter.craneYetterInvariant_eq_of_starPicture`) and its
linking signature with that of the triangulation by cocycles
(`CraneYetter.sigmaPos_sub_sigmaNeg_word`). Broda's value at every Kirby diagram:
`brodaFormula_eq_of_isKirbyDiagram`, the signature of a diagram being
`SpatialFramedLink.IsKirbyDiagram.hasSignature_iff`; that diagrams exist, which the source takes
from Kirby, is proved by ordering the handles of a Morse function (`exists_isKirbyDiagram`). -/
theorem craneYetterInvariant_eq_centralCharge_pow_mul_proved (k : Type w) [Field k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
    [RibbonCategory C] [IsFusionCategory k C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
    [Finite (SimpleClass C)] (hC : HasTrivialMuegerCentre C) (D : k)
    (hD : D ^ 2 = sphericalDim k C) :
    (IsThreeConformed k C ∧ IsFourConformed k C) ∧
      (sphericalDim k C ≠ 0 ∧ sphericalDim k C = gaussSum k C * gaussSumInv k C) ∧
      kirbyHopfValue k C = sphericalDim k C ∧
      (gaussSum k C / D) ^ 2 = gaussSum k C / gaussSumInv k C ∧
      (∀ [NeZero (sphericalDim k C)] (V : Type) [DecidableEq V] [Fintype V]
        (W : OrientedCombinatorialFourManifold V),
        craneYetterInvariant k C W = (gaussSum k C / D) ^ W.signature *
          D ^ eulerCharacteristic (geometricRealization W.toAbstractSimplicialComplex)) ∧
      (∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
        [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (o : ManifoldOrientation (𝓡 4) M), ∃ σ : ℤ, HasSignature o σ ∧
          ∀ x : k, IsBrodaValue k C D o x ↔ x = (gaussSum k C / D) ^ σ) ∧
      (∀ [NeZero (sphericalDim k C)] (V V' : Type) [DecidableEq V] [Fintype V] [DecidableEq V']
        [Fintype V']
        (W : OrientedCombinatorialFourManifold V) (W' : OrientedCombinatorialFourManifold V'),
        W.signature = W'.signature →
        eulerCharacteristic (geometricRealization W.toAbstractSimplicialComplex) =
          eulerCharacteristic (geometricRealization W'.toAbstractSimplicialComplex) →
        craneYetterInvariant k C W = craneYetterInvariant k C W') := by
  refine ⟨⟨isThreeConformed_of_hasTrivialMuegerCentre k C hC,
    isFourConformed_of_hasTrivialMuegerCentre k C hC⟩,
    ⟨sphericalDim_ne_zero_of_hasTrivialMuegerCentre k C hC,
      sphericalDim_eq_gaussSum_mul_gaussSumInv k C hC⟩, kirbyHopfValue_eq_sphericalDim k C hC,
    gaussSum_div_sq k C hC D hD, fun V _ _ W => CraneYetter.craneYetterInvariant_eq hC hD W,
    fun M _ _ _ _ _ _ o => exists_hasSignature_isBrodaValue_iff k C hC hD o, ?_⟩
  intro _ V V' _ _ _ _ W W' hs he
  rw [CraneYetter.craneYetterInvariant_eq hC hD W, CraneYetter.craneYetterInvariant_eq hC hD W',
    hs, he]

end Canon
