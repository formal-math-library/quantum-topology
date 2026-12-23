import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitCells
import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Basic
import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Scalars
import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Surjectivity
import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Test

/-!
# Natural families of fully faithful endofunctors are equivalences

Let every braided tensor category in the presentable setting have a fully faithful braided
cocontinuous linear endofunctor, natural in braided cocontinuous linear functors up to
autoequivalences of the target. Read on square-zero extensions, these endofunctors are essentially
surjective.

* `BraidedDualizability.BrTensModel.Duals.isEquivalence_of_natural`
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel.Duals

universe u

attribute [local instance] brBraided hasBinaryBiproducts hasZeroObject
  Objects.monoidalPreadditive Objects.monoidalLinear

variable {k : Type u} [Field k]

/-- Natural fully faithful endofunctors are equivalences. -/
theorem isEquivalence_of_natural (φ : ∀ X : BrTensCat k, (br X).carrier ⥤ (br X).carrier)
    [hb : ∀ X, (φ X).Braided] (hc : ∀ X, Canon.IsCocontinuousLinear k (φ X))
    (hff : ∀ X (a b : (br X).carrier), Function.Bijective fun f : a ⟶ b => (φ X).map f)
    (hnat : ∀ {X Y : BrTensCat k} (G : (br X).carrier ⥤ (br Y).carrier) [G.Braided],
      Canon.IsCocontinuousLinear k G →
        ∃ (χ : (br Y).carrier ⥤ (br Y).carrier) (_ : χ.Braided) (_ : χ.IsEquivalence),
          ∀ a, Nonempty (χ.obj ((φ Y).obj (G.obj a)) ≅ G.obj ((φ X).obj a)))
    (X : BrTensCat k) : (φ X).IsEquivalence := by
  have (Z : BrTensCat k) : (φ Z).Faithful := ⟨fun h => (hff Z _ _).1 h⟩
  have (Z : BrTensCat k) : (φ Z).Full := ⟨(hff Z _ _).2⟩
  have hz : ∀ (Z : BrTensCat k) (m : Z.carrier),
      IsZero ((φ (sqz Z)).obj ((sqzOne Z).obj m)).zero' := fun Z m => by
    obtain ⟨χ, _, _, hχ⟩ := @hnat (sqz Z) Z (sqzAug Z) (SquareZero.degZeroBraided (C := Z.carrier))
      (isCocontinuousLinear_sqzAug Z)
    obtain ⟨e⟩ := hχ ((sqzOne Z).obj m)
    have := (hc Z).additive
    exact (χ.map_isZero ((φ Z).map_isZero (isZero_zero Z.carrier))).of_iso e.symm
  obtain ⟨j⟩ := @SquareZero.nonempty_map_inOne_unit k _ (φ (sqz (BrTensCat.vect k)))
    (inferInstanceAs (φ _).Full) (inferInstanceAs (φ _).Faithful) (hc _).linear
    (hz _ _)
  have := X.isPrTensor.locallyPresentable
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} (C := X.carrier)
  have : (SquareZero.inZero X.carrier ⋙ φ (sqz X) ⋙ SquareZero.degZero X.carrier).EssSurj :=
    @SquareZero.essSurj_degZero X.carrier _ _ _ _ _ _ _ _ _ (φ (sqz X)) (hb (sqz X)).toMonoidal
      (inferInstanceAs (φ _).Full) (inferInstanceAs (φ _).Faithful) (hc (sqz X)).preservesColimits
      (hz X) fun s => by
      obtain ⟨G, _, hG, ⟨e⟩⟩ := exists_sqzTest X s
      obtain ⟨χ, hχb, hχe, hχ⟩ := hnat G hG
      obtain ⟨i⟩ := hχ ((sqzOne (BrTensCat.vect k)).obj (𝟙_ (BrTensCat.vect k).carrier))
      exact ⟨χ, hχb.toMonoidal, hχe,
        ⟨χ.mapIso ((φ (sqz X)).mapIso e.symm) ≪≫ i ≪≫ G.mapIso j ≪≫ e⟩⟩
  obtain ⟨χ, _, _, hχ⟩ := @hnat (sqz X) X (sqzAug X) (SquareZero.degZeroBraided (C := X.carrier))
    (isCocontinuousLinear_sqzAug X)
  have : (φ X).EssSurj := ⟨fun z => by
    obtain ⟨i⟩ := hχ ((sqzZero X).obj
      ((SquareZero.inZero X.carrier ⋙ φ (sqz X) ⋙ SquareZero.degZero X.carrier).objPreimage
        (χ.obj z)))
    exact ⟨_, ⟨χ.preimageIso (i ≪≫
      (SquareZero.inZero X.carrier ⋙ φ (sqz X) ⋙ SquareZero.degZero X.carrier).objObjPreimageIso
        (χ.obj z))⟩⟩⟩
  exact { }

end BraidedDualizability.BrTensModel.Duals

end
