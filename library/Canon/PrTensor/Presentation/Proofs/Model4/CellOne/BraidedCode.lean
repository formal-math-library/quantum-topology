import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.PrTensor.Presentation.Proofs.Model.TensorTransport
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding on the code of a braided tensor category

The braiding of a braided tensor category moves along decoding to the category of its code, so
that decoding and encoding are braided functors.

## Main definitions

* `BraidedDualizability.BrTensModel.BrCode`: the category of the code of a braided tensor category.
* `BraidedDualizability.BrTensModel.codeBraided`: its braiding.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

/-- The monoidal structure of decoding, by name. -/
@[instance_reducible]
def decodeMonoidal (S : Canon.TensorCat.{u, u, u + 1} k) : (TensorCat.decode S).Monoidal :=
  inferInstance

/-- The monoidal structure of encoding, by name. -/
@[instance_reducible]
def encodeMonoidal (S : Canon.TensorCat.{u, u, u + 1} k) : (TensorCat.encode S).Monoidal :=
  inferInstance

/-- The comparison of encoding and decoding with the identity is monoidal, by name. -/
theorem encodeDecodeIso_isMonoidal (S : Canon.TensorCat.{u, u, u + 1} k) :
    NatTrans.IsMonoidal (TensorCat.encodeDecodeIso S).hom :=
  inferInstance

variable (X : PrTensor.BrTensCat k)

/-- The category of the code of a braided tensor category. -/
abbrev BrCode : Type (u + 1) := (TensorCat.code (tens X.toTensCat)).Obj

/-- Decoding to a braided tensor category. -/
abbrev brDecode : BrCode X ⥤ X.carrier := TensorCat.decode (tens X.toTensCat)

/-- Encoding of a braided tensor category. -/
abbrev brEncode : X.carrier ⥤ BrCode X := TensorCat.encode (tens X.toTensCat)

/-- Decoding is monoidal for the tensor product of the category itself. -/
instance brDecodeMonoidal : (brDecode X).Monoidal :=
  decodeMonoidal _

/-- Encoding is monoidal for the tensor product of the category itself. -/
instance brEncodeMonoidal : (brEncode X).Monoidal :=
  encodeMonoidal _

/-- Decoding is an equivalence to the category itself. -/
instance brDecode_isEquivalence : (brDecode X).IsEquivalence :=
  (TensorCat.codeEquivalence (tens X.toTensCat)).isEquivalence_functor

/-- The braiding of a braided tensor category on the category of its code. -/
instance codeBraided : BraidedCategory (BrCode X) :=
  BraidedCategory.ofFullyFaithful (brDecode X)

/-- Decoding carries the braiding of the code to the braiding. -/
theorem decode_map_braiding (x y : BrCode X) :
    (brDecode X).map (β_ x y).hom =
      Functor.OplaxMonoidal.δ (brDecode X) x y ≫
        (β_ ((brDecode X).obj x) ((brDecode X).obj y)).hom ≫ μ (brDecode X) y x :=
  (brDecode X).map_preimage _

/-- Decoding is braided. -/
instance brDecodeBraided : (brDecode X).Braided where
  braided x y := by
    rw [decode_map_braiding, Functor.Monoidal.μ_δ_assoc]

/-- The comparison of encoding and decoding with the identity, for the category itself. -/
abbrev brEncodeDecodeIso : brEncode X ⋙ brDecode X ≅ 𝟭 X.carrier :=
  TensorCat.encodeDecodeIso (tens X.toTensCat)

instance : NatTrans.IsMonoidal (brEncodeDecodeIso X).hom :=
  encodeDecodeIso_isMonoidal _

/-- Encoding is braided. -/
instance brEncodeBraided : (brEncode X).Braided where
  braided x y := by
    apply (brDecode X).map_injective
    have hx : ∀ a b : X.carrier,
        μ (brEncode X ⋙ brDecode X) a b ≫ (brEncodeDecodeIso X).hom.app (a ⊗ b) =
          ((brEncodeDecodeIso X).hom.app a ⊗ₘ (brEncodeDecodeIso X).hom.app b) := fun a b ↦
      (NatTrans.IsMonoidal.tensor (τ := (brEncodeDecodeIso X).hom) a b).trans
        (Category.comp_id _)
    have hn := (brEncodeDecodeIso X).hom.naturality (β_ x y).hom
    simp only [Functor.map_comp]
    rw [← cancel_mono ((brEncodeDecodeIso X).hom.app (y ⊗ x)),
      ← cancel_epi (μ (brDecode X) ((brEncode X).obj x) ((brEncode X).obj y))]
    simp only [Category.assoc]
    rw [decode_map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    have hl : μ (brDecode X) _ _ ≫ (brDecode X).map (μ (brEncode X) x y) ≫
        (brEncodeDecodeIso X).hom.app (x ⊗ y) = _ := (Category.assoc _ _ _).symm.trans (hx x y)
    have hr : μ (brDecode X) _ _ ≫ (brDecode X).map (μ (brEncode X) y x) ≫
        (brEncodeDecodeIso X).hom.app (y ⊗ x) = _ := (Category.assoc _ _ _).symm.trans (hx y x)
    erw [hn, reassoc_of% hl, hr]
    exact (BraidedCategory.braiding_naturality _ _)

end BraidedDualizability.BrTensModel
