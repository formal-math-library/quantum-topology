import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CompositeSides
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CrossMapSquare
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.HCompositeRawCrossings

/-!
# The crossings of a horizontal composite on codes

The coded comparisons of the two composites of central algebras carry the coded centerings of a
horizontal composite and of its two factors into one another.

## Main results

* `BraidedDualizability.BrTensModel.hcompositeCodeLeft_crossing`,
  `BraidedDualizability.BrTensModel.hcompositeCodeMiddle_crossing`,
  `BraidedDualizability.BrTensModel.hcompositeCodeRight_crossing`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Functor.OplaxRightLinear (δᵣ)
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel
open TensModel.TensorCatBimodule (decodeActionMap)

universe u

attribute [local instance] PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal bimoduleCategory Canon.prodLeftAction
  Canon.prodRightAction PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  decodedLeftAct decodedRightAct decodedBimod

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M : PrTensor.CenteredBimod C₁ D₁}
  {N : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q : PrTensor.CenteredBimod CC DD}
  (h : PrTensor.CenteredBimod.HComposite M N cC cD Q)

/-- A crossing conjugated twice is one conjugated by the composites. -/
theorem conjugate_comp {P Q R : Type*} [Category P] [MonoidalCategory P] [Category Q]
    [MonoidalCategory Q] [Category R] [MonoidalLeftAction P R] [MonoidalRightAction Q R]
    {a b c : P} {a' b' c' : Q} {r : R} (f : a ⟶ b) (g : b ⟶ c) (X : c ⊙ₗ r ⟶ r ⊙ᵣ c')
    (g' : c' ⟶ b') (f' : b' ⟶ a') :
    f ⊵ₗ r ≫ (g ⊵ₗ r ≫ X ≫ r ⊴ᵣ g') ≫ r ⊴ᵣ f' = (f ≫ g) ⊵ₗ r ≫ X ≫ r ⊴ᵣ (g' ≫ f') := by
  simp

/-- The decoded pair of two comparisons of acting objects, through the projection of a
composite. -/
abbrev decodedPair {A B E : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg A B}
    {D : PrTensor.CentralAlg B E} {T : PrTensor.CentralAlg A E}
    (c : PrTensor.CentralAlg.Composite C D T) (x : AlgCode C × AlgCode D) {y : C.carrier}
    {z : D.carrier} (f : (algDecode C).obj x.1 ≅ y) (g : (algDecode D).obj x.2 ≅ z) :
    (algDecode T).obj ((compositeCode c).obj x) ≅ (compositeProj c).obj (y, z) :=
  (compositeCodeIso c).app x ≪≫ (compositeProj c).mapIso (Iso.prod f g)

/-- The image of a pair of crossings under the coded balanced functor, through the crossings to
which they decode. -/
theorem crossMap_hcompositeCode (m : BimodCode M) (n : BimodCode N)
    {c : AlgCode C₁ × AlgCode C₂} {d : AlgCode D₁ × AlgCode D₂}
    (s : c.1 ⊙ₗ m ⟶ m ⊙ᵣ d.1) (t : c.2 ⊙ₗ n ⟶ n ⊙ᵣ d.2)
    {y : C₁.carrier} {z : C₂.carrier} {y' : D₁.carrier} {z' : D₂.carrier}
    (i₁ : (algDecode C₁).obj c.1 ≅ y) (i₂ : (algDecode C₂).obj c.2 ≅ z)
    (j₁ : (algDecode D₁).obj d.1 ≅ y') (j₂ : (algDecode D₂).obj d.2 ≅ z')
    {s₀ : y ⊙ₗ (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m ⟶
      (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m ⊙ᵣ y'}
    {t₀ : z ⊙ₗ (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n ⟶
      (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n ⊙ᵣ z'}
    (hs : i₁.hom ⊵ₗ (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m ≫ s₀ =
      crossMap (decodeActionMap (bimod M.toBimodCatB)) s ≫
        (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m ⊴ᵣ j₁.hom)
    (ht : i₂.hom ⊵ₗ (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n ≫ t₀ =
      crossMap (decodeActionMap (bimod N.toBimodCatB)) t ≫
        (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n ⊴ᵣ j₂.hom) :
    crossMap (hcompositeCodeMap h) (c := c) (x := (m, n)) (d := d) (s ×ₘ t) =
      μₗ (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor ((compositeCode cC).obj c)
          ((hcompositePair h).obj
            ((TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m,
              (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n)) ≫
        (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor.map
          ((decodedPair cC c i₁ i₂).hom ⊵ₗ _ ≫
            crossMap (hcompositeMap h) (c := (y, z))
              (x := ((TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m,
                (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n))
              (d := (y', z')) (s₀ ×ₘ t₀) ≫ _ ⊴ᵣ (decodedPair cD d j₁ j₂).inv) ≫
          δᵣ (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor _
            ((compositeCode cD).obj d) := by
  refine (crossMap_postcomp _ _ _ _).trans (congrArg
    (fun t ↦ μₗ (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor _ _ ≫
      (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor.map t ≫ _) ?_)
  refine (crossMap_change _ _ _ (fun f r q ↦ Canon.BimoduleCategory.middle_naturality_left f r q)
    (fun p r _ _ g ↦ Canon.BimoduleCategory.middle_naturality_right p r g) _).trans ?_
  have e := crossMap_natural (hcompositeMap h) (Iso.prod i₁ i₂).hom (Iso.prod j₁ j₂).hom
    (s := crossMap ((decodeActionMap (bimod M.toBimodCatB)).prod
      (decodeActionMap (bimod N.toBimodCatB))) (c := c) (x := (m, n)) (d := d) (s ×ₘ t))
    (s' := s₀ ×ₘ t₀) (Prod.ext hs ht)
  refine (congrArg (fun t ↦ _ ≫ t ≫ _) ((crossMap_comp _ _ _).trans
    (crossMap_eq_conjugate (hcompositeMap h)
      (g := (compositeProj cD).mapIso (Iso.prod j₁ j₂)) e))).trans ?_
  exact conjugate_comp _ _ _ _ _

variable (m : BimodCode M) (n : BimodCode N)

/-- The comparison of the first category carries its centering in the horizontal composite to
that in the first factor. -/
theorem hcompositeCodeLeft_crossing (a : BrCode A₁) :
    (compositeCodeLeft cC).hom.app a ⊵ₗ (hcompositeCode h).obj (m, n) ≫
        crossMap (hcompositeCodeMap h) (c := ((codedLeft C₁).obj a, 𝟙_ (AlgCode C₂)))
          (x := (m, n)) (d := ((codedLeft D₁).obj a, 𝟙_ (AlgCode D₂)))
          ((centeredCrossing M ((brDecode A₁).obj a, 𝟙_ A₂.bop.carrier) m).hom ×ₘ
            ((λₗ n).hom ≫ (ρᵣ n).inv)) =
      (centeredCrossing Q ((brDecode A₁).obj a, 𝟙_ A₃.bop.carrier)
          ((hcompositeCode h).obj (m, n))).hom ≫
        (hcompositeCode h).obj (m, n) ⊴ᵣ (compositeCodeLeft cD).hom.app a := by
  have hm := decode_compositeCodeLeft cC a
  have hn := decode_compositeCodeLeft cD a
  rw [decodedLeft_hom_app, decodedLeft_hom_app] at hm hn
  refine (congrArg (_ ≫ ·) (crossMap_hcompositeCode h m n
    (c := ((codedLeft C₁).obj a, 𝟙_ (AlgCode C₂)))
    (d := ((codedLeft D₁).obj a, 𝟙_ (AlgCode D₂)))
    (centeredCrossing M ((brDecode A₁).obj a, 𝟙_ A₂.bop.carrier) m).hom
    ((λₗ n).hom ≫ (ρᵣ n).inv)
    (pushApp (algDecode C₁) (algEncode C₁) (algEncodeDecodeIso C₁) _)
    (Functor.Monoidal.εIso (algDecode C₂)).symm
    (pushApp (algDecode D₁) (algEncode D₁) (algEncodeDecodeIso D₁) _)
    (Functor.Monoidal.εIso (algDecode D₂)).symm
    (crossMap_decode _ _ (M.centering _) m) (crossMap_unit_η _ n))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _)
    (codedCrossing_encode _ _ (fun g ↦ centering_natural Q _ g) _)).symm
  refine linear_square (P := AlgCode CC) (Q := AlgCode DD)
    (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor ?_
  refine conjugate_square (P := CC.carrier) (Q := DD.carrier) ?_ ?_
    (hcomposite_left_crossing h _ _ _)
  exacts [hm, hn]

/-- The comparison of the last category carries its centering in the horizontal composite to
that in the second factor. -/
theorem hcompositeCodeRight_crossing (e : BrCode A₃) :
    (compositeCodeRight cC).hom.app e ⊵ₗ (hcompositeCode h).obj (m, n) ≫
        crossMap (hcompositeCodeMap h) (c := (𝟙_ (AlgCode C₁), (codedRight C₂).obj e))
          (x := (m, n)) (d := (𝟙_ (AlgCode D₁), (codedRight D₂).obj e))
          (((λₗ m).hom ≫ (ρᵣ m).inv) ×ₘ
            (centeredCrossing N (𝟙_ A₂.carrier, (brDecode A₃).obj e) n).hom) =
      (centeredCrossing Q (𝟙_ A₁.carrier, (brDecode A₃).obj e)
          ((hcompositeCode h).obj (m, n))).hom ≫
        (hcompositeCode h).obj (m, n) ⊴ᵣ (compositeCodeRight cD).hom.app e := by
  have hm := decode_compositeCodeRight cC e
  have hn := decode_compositeCodeRight cD e
  rw [decodedRight_hom_app, decodedRight_hom_app] at hm hn
  refine (congrArg (_ ≫ ·) (crossMap_hcompositeCode h m n
    (c := (𝟙_ (AlgCode C₁), (codedRight C₂).obj e))
    (d := (𝟙_ (AlgCode D₁), (codedRight D₂).obj e))
    ((λₗ m).hom ≫ (ρᵣ m).inv)
    (centeredCrossing N (𝟙_ A₂.carrier, (brDecode A₃).obj e) n).hom
    (Functor.Monoidal.εIso (algDecode C₁)).symm
    (pushApp (algDecode C₂) (algEncode C₂) (algEncodeDecodeIso C₂) _)
    (Functor.Monoidal.εIso (algDecode D₁)).symm
    (pushApp (algDecode D₂) (algEncode D₂) (algEncodeDecodeIso D₂) _)
    (crossMap_unit_η _ m) (crossMap_decode _ _ (N.centering _) n))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _)
    (codedCrossing_encode _ _ (fun g ↦ centering_natural Q _ g) _)).symm
  refine linear_square (P := AlgCode CC) (Q := AlgCode DD)
    (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor ?_
  refine conjugate_square (P := CC.carrier) (Q := DD.carrier) ?_ ?_
    (hcomposite_right_crossing h _ _ _)
  exacts [hm, hn]

/-- The comparison of the middle category carries its centering in the first factor to that in
the second. -/
theorem hcompositeCodeMiddle_crossing (b : BrCode A₂) :
    (compositeCodeMiddle cC).hom.app b ⊵ₗ (hcompositeCode h).obj (m, n) ≫
        crossMap (hcompositeCodeMap h) (c := (𝟙_ (AlgCode C₁), (codedLeft C₂).obj b))
          (x := (m, n)) (d := (𝟙_ (AlgCode D₁), (codedLeft D₂).obj b))
          (((λₗ m).hom ≫ (ρᵣ m).inv) ×ₘ
            (centeredCrossing N ((brDecode A₂).obj b, 𝟙_ A₃.bop.carrier) n).hom) =
      crossMap (hcompositeCodeMap h) (c := ((codedRight C₁).obj b, 𝟙_ (AlgCode C₂)))
          (x := (m, n)) (d := ((codedRight D₁).obj b, 𝟙_ (AlgCode D₂)))
          ((centeredCrossing M (𝟙_ A₁.carrier, (brDecode A₂).obj b) m).hom ×ₘ
            ((λₗ n).hom ≫ (ρᵣ n).inv)) ≫
        (hcompositeCode h).obj (m, n) ⊴ᵣ (compositeCodeMiddle cD).hom.app b := by
  have hm := decode_compositeCodeMiddle cC b
  have hn := decode_compositeCodeMiddle cD b
  rw [decodedLeft_hom_app, decodedRight_hom_app] at hm hn
  refine (congrArg (_ ≫ ·) (crossMap_hcompositeCode h m n
    (c := (𝟙_ (AlgCode C₁), (codedLeft C₂).obj b))
    (d := (𝟙_ (AlgCode D₁), (codedLeft D₂).obj b))
    ((λₗ m).hom ≫ (ρᵣ m).inv)
    (centeredCrossing N ((brDecode A₂).obj b, 𝟙_ A₃.bop.carrier) n).hom
    (Functor.Monoidal.εIso (algDecode C₁)).symm
    (pushApp (algDecode C₂) (algEncode C₂) (algEncodeDecodeIso C₂) _)
    (Functor.Monoidal.εIso (algDecode D₁)).symm
    (pushApp (algDecode D₂) (algEncode D₂) (algEncodeDecodeIso D₂) _)
    (crossMap_unit_η _ m) (crossMap_decode _ _ (N.centering _) n))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (crossMap_hcompositeCode h m n
    (c := ((codedRight C₁).obj b, 𝟙_ (AlgCode C₂)))
    (d := ((codedRight D₁).obj b, 𝟙_ (AlgCode D₂)))
    (centeredCrossing M (𝟙_ A₁.carrier, (brDecode A₂).obj b) m).hom
    ((λₗ n).hom ≫ (ρᵣ n).inv)
    (pushApp (algDecode C₁) (algEncode C₁) (algEncodeDecodeIso C₁) _)
    (Functor.Monoidal.εIso (algDecode C₂)).symm
    (pushApp (algDecode D₁) (algEncode D₁) (algEncodeDecodeIso D₁) _)
    (Functor.Monoidal.εIso (algDecode D₂)).symm
    (crossMap_decode _ _ (M.centering _) m) (crossMap_unit_η _ n))).symm
  refine linear_square (P := AlgCode CC) (Q := AlgCode DD)
    (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor ?_
  refine conjugate_square (P := CC.carrier) (Q := DD.carrier) ?_ ?_
    (hcomposite_middle_crossing h _ _ _)
  exacts [hm, hn]

end BraidedDualizability.BrTensModel

end
