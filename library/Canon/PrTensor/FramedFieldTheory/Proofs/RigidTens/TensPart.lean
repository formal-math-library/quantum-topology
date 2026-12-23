/-
The rigid part of a presented Tens.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.DualsPairings
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.FramedDuals
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.LabelLifts
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PartAdjoints

/-!
# The part of a presented Tens with duals

In a space presented as Tens the framed pointed objects and their good 1-cells span a symmetric
monoidal space whose truncation has duals and whose values are rigid, with an object at every
cp-rigid tensor category.

* `BraidedDualizability.FFT.exists_tensPart`: the part of cp-rigid tensor categories.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat PrTensor
open HigherCat.NUpleSimplicialSpace (objMap)
open BraidedDualizability.FramedPointing

namespace BraidedDualizability.FFT

open FFTEngine

variable {k : Type u} [Field k]

/-- **The part of cp-rigid tensor categories**: a symmetric monoidal space over the presented
Tens, with duals below the top dimension and rigid values, with an object at the category. -/
theorem exists_tensPart (T : Diagram.{u + 1} 3) (P : TensPresentation k T)
    (e : (T.obj (0 : ℕ)).Obj)
    (X : TensCat k) (hX : IsCpRigid k X.carrier) :
    ∃ (D : Diagram.{u + 1} 3) (F : D ⟶ T) (x : (D.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidal (trunc D) ∧ HasDuals (trunc D) ∧ IsTensPartMap P F ∧
        IsEquivalentObj (T.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) x) (P.obj X) := by
  obtain ⟨L, C, j, kC, h, D, ι, hC, hj, hvert, ⟨hobj, hhom⟩, hmem, hι, hD, hF, hx⟩ :=
    exists_tensPartMap_framed P
      (((T.obj (0 : ℕ)).map (eqToHom objectShape_eq).op).app (op ⦋0⦌) e)
  obtain ⟨x, hxe⟩ := hx X hX
  have hc : IsCompleteSegalSpace ((T.obj (1 : ℕ)).slice 0 (zeroIndex 3)) :=
    (slice_zero_zeroIndex (T.obj (1 : ℕ))).symm ▸ isCompleteSegalSpace_zeroSlice P.complete
  obtain ⟨hD₂, hd⟩ := FramedPart.hasDuals_truncation_of_exactPairings (n := 1) hD
    (exists_exactPairing_framedPart _ j ι hC hD h hj hι hc hvert hmem)
    fun i hi hi' => by
      obtain rfl : i = 1 := by omega
      exact admitsAdjointCells_goodPart P L hobj hhom h hC hj hvert hι hD
  exact ⟨D, _, x, hD₂, hd, hF, hxe⟩

end BraidedDualizability.FFT

end
