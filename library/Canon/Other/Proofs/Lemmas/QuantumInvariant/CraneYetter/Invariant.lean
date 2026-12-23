import Canon.Other.Proofs.Lemmas.Category.Modular.DimensionTrivialCentre
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockHomeomorphism
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.PicturedWord
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Components
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Formula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.StateSumValue

/-!
# The Crane–Yetter state sum of a category with trivial Müger centre

For trivial Müger centre the state sum of a combinatorial 4-manifold is the central charge to the
power of the signature times a root of the dimension to the power of the Euler characteristic.

## Main results

* `Canon.CraneYetter.craneYetterInvariant_eq`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.CraneYetter

open SlicedTangle

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]
  [NeZero (sphericalDim k C)]

/-- For trivial Müger centre the state sum is `ξ ^ σ D ^ χ`. -/
theorem craneYetterInvariant_eq (hC : HasTrivialMuegerCentre C) {D : k}
    (hD : D ^ 2 = sphericalDim k C) {V : Type} [DecidableEq V] [Fintype V]
    (W : OrientedCombinatorialFourManifold V) :
    craneYetterInvariant k C W = (gaussSum k C / D) ^ W.signature *
      D ^ eulerCharacteristic (geometricRealization W.toAbstractSimplicialComplex) := by
  obtain ⟨H, g, hB⟩ := exists_blockPictures
  choose B hend hshadow hP using hB
  obtain ⟨L, A, P, hrep, hA, hcarried⟩ := exists_picturedWord_of_blocks W hshadow hend hP
    (Fintype.equivFin (W.Simplex 2 ⊕ W.Simplex 3))
  exact craneYetterInvariant_eq_of_starPicture hC hD W _ hrep level_pos (by norm_num [level]) hA P
    hcarried

end Canon.CraneYetter

end
