import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Filling
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Vertical
import Canon.Other.Proofs.Lemmas.TQFT.Extended.EmbeddedManifold
import Canon.Other.Proofs.Lemmas.TQFT.Extended.RoundSphere

/-!
# Bordisms without orientation between closed Moore bordisms are slabs

For signs with one value a signed surface is just a surface, so every bordism without orientation
between the curves of two closed Moore bordisms is equivalent to a straight slab. So 2-cells
between closed Moore bordisms are the morphisms of the category of unoriented bordisms between
their curves.

## Main definitions

* `MooreBordism.unorientedClosedComparison`: the fully faithful functor.

## Main results

* `TwoBordism.exists_slabPiece_isEquivalent`;
* `TwoCell.toUnorientedBord_surjective`, `TwoCell.toUnorientedBord_mk_id`.
-/

open Set Filter Topology Function TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open Canon.Manifold SignedSubmanifold

variable {ε : Type} [InvolutiveNeg ε] [Unique ε]
  {M N : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty}

/-- For a single sign every bordism between the curves of two closed Moore bordisms is equivalent
to a straight slab of a 2-bordism between them. -/
theorem TwoBordism.exists_slabPiece_isEquivalent (W : UnorientedBordism M.curve N.curve) :
    ∃ (S : TwoBordism M N) (h : S.IsStraight 0 12), UnorientedBordism.IsEquivalent W
      (h.slabPiece.toUnorientedBordism (X := M.curve) (Y := N.curve)) := by
  obtain ⟨F, hF⟩ := W.exists_isStraightFilling
  obtain ⟨P, hP, -⟩ := exists_of_isEmbedding_of_unique (ε := ε) (d := 2) (by simp)
    hF.contMDiff_band (hF.isEmbedding.comp IsEmbedding.subtypeVal) hF.injective_differential_band
    hF.isInteriorPoint_band
  have hPF : ∀ q ∈ fillingBand, q ∈ P.carrier ↔ q ∈ range F := fun q ↦ hF.mem_iff_of_range_band hP
  obtain ⟨S, hst, -, hFS, hSF⟩ := hF.exists_twoBordism hPF
    (agreeOn_of_mem ((isOpen_belowHeight 1).inter isOpen_fillingBand) fun _ ↦ hF.mem_iff_low hPF)
    (agreeOn_of_mem (isOpen_fillingBand.inter (isOpen_aboveHeight 11)) fun _ ↦
      hF.mem_iff_high hPF)
  obtain ⟨φ, -, hin, hout⟩ := hF.exists_diffeomorph hst hFS hSF
  exact ⟨S, hst, φ, hin, hout⟩

namespace TwoCell

/-- For a single sign every morphism between the curves of closed Moore bordisms is the class of a
2-cell. -/
theorem toUnorientedBord_surjective :
    Surjective (TwoCell.toUnorientedBord (M := M) (N := N)) := by
  intro f
  obtain ⟨W, rfl⟩ := UnorientedBord.homMk_surjective f
  obtain ⟨S, h, he⟩ := TwoBordism.exists_slabPiece_isEquivalent W
  exact ⟨TwoCell.mk S,
    (TwoCell.toUnorientedBord_mk h).trans (UnorientedBord.homMk_sound he.symm)⟩

/-- The class without orientation of the identity is the identity. -/
theorem toUnorientedBord_mk_id
    (M : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty) :
    (TwoCell.mk (TwoBordism.id M)).toUnorientedBord = 𝟙 M.toUnorientedObj := by
  obtain ⟨x, hx⟩ := TwoCell.toUnorientedBord_surjective (𝟙 M.toUnorientedObj)
  have h := toUnorientedBord_vcomp (TwoCell.mk (TwoBordism.id M)) x
  rw [TwoCell.mk_id_vcomp, hx, Category.comp_id] at h
  exact h.symm

end TwoCell

variable (ε) in
/-- The class of 2-cells as a functor from the closed Moore bordisms with a single sign to the
category of bordisms without orientation. -/
def MooreBordism.unorientedClosedComparison :
    MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty ⥤ UnorientedBord 1 where
  obj M := M.toUnorientedObj
  map x := TwoCell.toUnorientedBord x
  map_id M := TwoCell.toUnorientedBord_mk_id M
  map_comp x y := TwoCell.toUnorientedBord_vcomp x y

instance : (MooreBordism.unorientedClosedComparison ε).Faithful where
  map_injective h := TwoCell.toUnorientedBord_injective h

instance : (MooreBordism.unorientedClosedComparison ε).Full where
  map_surjective := TwoCell.toUnorientedBord_surjective

end Canon
