import Canon.PrTensor.Presentation.Proofs.Model.CollageProductCell
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredFunctorCode
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.HCompositeCode
import Canon.PrTensor.HComposite

/-!
# Induced functors of horizontal composites as squares

The comparisons of a centered bimodule functor induced on horizontal composites form a square
between the balanced functors of the two composites. The square passes to codes, and
transformations commuting with the comparisons commute with the coded squares.

## Main definitions

* `BraidedDualizability.BrTensModel.hcompositeSquare`: the square of an induced functor.
* `BraidedDualizability.BrTensModel.hcompositeCodeSquare`: the square on codes.

## Main results

* `BraidedDualizability.BrTensModel.hcompositeCodeSquare_comm`: induced transformations.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe v w u

/-- An equation between comparisons, read for their inverses. -/
theorem inv_comparisons {K : Type w} [Category.{v} K] {a₀ a₁ a₂ a₃ b₁ b₂ : K} {L : a₀ ≅ a₁}
    {D : a₁ ≅ a₂} {x : a₂ ⟶ a₃} {y : a₀ ⟶ b₁} {P : b₁ ≅ b₂} {l : b₂ ≅ a₃}
    (h : L.hom ≫ D.hom ≫ x = y ≫ P.hom ≫ l.hom) : D.inv ≫ L.inv ≫ y = x ≫ l.inv ≫ P.inv := by
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, reassoc_of% h]
  simp

section Encode

variable {k : Type u} [Field k] {S T : Canon.TensorCat.{u, u, u + 1} k}
  {R R' : Canon.TensorCatBimodule S T}
  (H : BimHom k S.carrier T.carrier R.carrier R'.carrier)

open TensorCatBimodule (decode encode codeEquivalence encodeDecodeIso codeMap)

/-- Encoding carries a bimodule functor to its code, up to decoding after encoding. -/
abbrev encodeMapIso :
    (encode R).toFunctor ⋙ ((codeMap R R').obj H).obj.toFunctor ≅
      H.obj.toFunctor ⋙ (encode R').toFunctor :=
  (Functor.isoWhiskerRight (Functor.isoWhiskerRight (codeEquivalence R).counitIso H.obj.toFunctor)
    (encode R').toFunctor :)

/-- The comparison of encoding is a transformation of bimodule functors over the codes. -/
def encodeMapTransformation :=
  (conjugate (BimoduleFunctor.id k (TensorCat.code S).Obj (TensorCat.code T).Obj R.carrier)
    (((BimoduleFunctor.restrict (TensorCat.decode S) (TensorCat.decode T)
      ((TensorCat.isCocontinuousLinear_decode S).isRightExactLinear k)
      ((TensorCat.isCocontinuousLinear_decode T).isRightExactLinear k)).obj H.obj).comp
        (encode R'))).map (encodeDecodeIso R).hom

/-- The comparison of encoding commutes with the comparisons of left actions. -/
theorem encodeMapIso_left (p : (TensorCat.code S).Obj) (r : R.carrier) :
    μₗ ((codeMap R R').obj H).obj.toFunctor p ((encode R).toFunctor.obj r) ≫
        ((codeMap R R').obj H).obj.toFunctor.map (μₗ (encode R).toFunctor p r) ≫
          (encodeMapIso H).hom.app (p ⊙ₗ r) =
      p ⊴ₗ (encodeMapIso H).hom.app r ≫ μₗ (encode R').toFunctor p (H.obj.toFunctor.obj r) ≫
        (encode R').toFunctor.map (μₗ H.obj.toFunctor ((TensorCat.decode S).obj p) r) := by
  refine Eq.trans ?_ (Eq.trans ((encodeMapTransformation H).left_comm p r) ?_)
  · change (μₗ (encode R').toFunctor p _ ≫ (encode R').toFunctor.map
        (μₗ H.obj.toFunctor ((TensorCat.decode S).obj p) _ ≫
          H.obj.toFunctor.map (μₗ (decode R).toFunctor p _))) ≫
        (encode R').toFunctor.map (H.obj.toFunctor.map ((decode R).toFunctor.map _)) ≫ _ =
      ((μₗ (encode R').toFunctor p _ ≫ (encode R').toFunctor.map
        (μₗ H.obj.toFunctor ((TensorCat.decode S).obj p) _)) ≫
          (encode R').toFunctor.map (H.obj.toFunctor.map
            ((μₗ (decode R).toFunctor p _ ≫
              (decode R).toFunctor.map (μₗ (encode R).toFunctor p r)) ≫
                (decode R).toFunctor.map ((encode R).toFunctor.map (𝟙 (p ⊙ₗ r)))))) ≫
        (encode R').toFunctor.map (H.obj.toFunctor.map ((codeEquivalence R).counitIso.hom.app _))
    simp
    rfl
  · change _ ≫ ((μₗ (encode R').toFunctor p _ ≫ (encode R').toFunctor.map
        (μₗ H.obj.toFunctor ((TensorCat.decode S).obj p) r)) ≫
          (encode R').toFunctor.map (H.obj.toFunctor.map (𝟙 _ ≫ 𝟙 _))) = _
    simp
    rfl

/-- The comparison of encoding commutes with the comparisons of right actions. -/
theorem encodeMapIso_right (r : R.carrier) (q : (TensorCat.code T).Obj) :
    μᵣ ((codeMap R R').obj H).obj.toFunctor ((encode R).toFunctor.obj r) q ≫
        ((codeMap R R').obj H).obj.toFunctor.map (μᵣ (encode R).toFunctor r q) ≫
          (encodeMapIso H).hom.app (r ⊙ᵣ q) =
      (encodeMapIso H).hom.app r ⊵ᵣ q ≫ μᵣ (encode R').toFunctor (H.obj.toFunctor.obj r) q ≫
        (encode R').toFunctor.map (μᵣ H.obj.toFunctor r ((TensorCat.decode T).obj q)) := by
  refine Eq.trans ?_ (Eq.trans ((encodeMapTransformation H).right_comm r q) ?_)
  · change (μᵣ (encode R').toFunctor _ q ≫ (encode R').toFunctor.map
        (μᵣ H.obj.toFunctor _ ((TensorCat.decode T).obj q) ≫
          H.obj.toFunctor.map (μᵣ (decode R).toFunctor _ q))) ≫
        (encode R').toFunctor.map (H.obj.toFunctor.map ((decode R).toFunctor.map _)) ≫ _ =
      ((μᵣ (encode R').toFunctor _ q ≫ (encode R').toFunctor.map
        (μᵣ H.obj.toFunctor _ ((TensorCat.decode T).obj q))) ≫
          (encode R').toFunctor.map (H.obj.toFunctor.map
            ((μᵣ (decode R).toFunctor _ q ≫
              (decode R).toFunctor.map (μᵣ (encode R).toFunctor r q)) ≫
                (decode R).toFunctor.map ((encode R).toFunctor.map (𝟙 (r ⊙ᵣ q)))))) ≫
        (encode R').toFunctor.map (H.obj.toFunctor.map ((codeEquivalence R).counitIso.hom.app _))
    simp
    rfl
  · change _ ≫ ((μᵣ (encode R').toFunctor _ q ≫ (encode R').toFunctor.map
        (μᵣ H.obj.toFunctor r ((TensorCat.decode T).obj q))) ≫
          (encode R').toFunctor.map (H.obj.toFunctor.map (𝟙 _ ≫ 𝟙 _))) = _
    simp
    rfl

end Encode

attribute [local instance] PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal bimoduleCategory Canon.prodLeftAction
  Canon.prodRightAction decodedLeftAct decodedRightAct decodedBimod

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M M' : PrTensor.CenteredBimod C₁ D₁}
  {N N' : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q Q' : PrTensor.CenteredBimod CC DD}
  (c : PrTensor.CenteredBimod.HComposite M N cC cD Q)
  (c' : PrTensor.CenteredBimod.HComposite M' N' cC cD Q')

/-- The functor of pairs of two centered bimodule functors. -/
abbrev pairHomFunctor (F : M ⟶ M') (G : N ⟶ N') :
    M.carrier × N.carrier ⥤ M'.carrier × N'.carrier :=
  (toBimHom F.toHom).obj.toFunctor.prod (toBimHom G.toHom).obj.toFunctor

/-- The two composites of a centered bimodule functor and of a pair with the balanced functors
of two horizontal composites, compared. -/
abbrev HInducedIso (F : M ⟶ M') (G : N ⟶ N') (H : Q ⟶ Q') :=
  hcompositePair c ⋙ (toBimHom H.toHom).obj.toFunctor ≅ pairHomFunctor F G ⋙ hcompositePair c'

variable {c c'} {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'}

/-- A comparison commutes with the left actions. -/
def HInducedLeft (e : HInducedIso c c' F G H) : Prop :=
  ∀ (x : C₁.carrier × C₂.carrier) (m : M.carrier × N.carrier),
    H.toHom.toBimoduleFunctor.toFunctor.map (c.leftIso x.1 x.2 m.1 m.2).hom ≫
        δₗ H.toHom.toBimoduleFunctor.toFunctor ((compositeProj cC).obj x)
            ((hcompositePair c).obj m) ≫
          ((compositeProj cC).obj x ⊴ₗ e.hom.app m) =
      e.hom.app (x ⊙ₗ m) ≫
        (hcompositePair c').map (δₗ F.toHom.toBimoduleFunctor.toFunctor x.1 m.1 ×ₘ
            δₗ G.toHom.toBimoduleFunctor.toFunctor x.2 m.2) ≫
          (c'.leftIso x.1 x.2 (F.toHom.toBimoduleFunctor.toFunctor.obj m.1)
            (G.toHom.toBimoduleFunctor.toFunctor.obj m.2)).hom

/-- A comparison commutes with the right actions. -/
def HInducedRight (e : HInducedIso c c' F G H) : Prop :=
  ∀ (m : M.carrier × N.carrier) (y : D₁.carrier × D₂.carrier),
    H.toHom.toBimoduleFunctor.toFunctor.map (c.rightIso m.1 m.2 y.1 y.2).hom ≫
        δᵣ H.toHom.toBimoduleFunctor.toFunctor ((hcompositePair c).obj m)
            ((compositeProj cD).obj y) ≫
          (e.hom.app m ⊵ᵣ (compositeProj cD).obj y) =
      e.hom.app (m ⊙ᵣ y) ≫
        (hcompositePair c').map (δᵣ F.toHom.toBimoduleFunctor.toFunctor m.1 y.1 ×ₘ
            δᵣ G.toHom.toBimoduleFunctor.toFunctor m.2 y.2) ≫
          (c'.rightIso (F.toHom.toBimoduleFunctor.toFunctor.obj m.1)
            (G.toHom.toBimoduleFunctor.toFunctor.obj m.2) y.1 y.2).hom

variable (e : HInducedIso c c' F G H) (hl : HInducedLeft e) (hr : HInducedRight e)

/-- The comparison of an induced functor is a square between the balanced functors. -/
def hcompositeSquare :
    ActionMap.Square (hcompositeMap c) (hcompositeMap c') (pairHomFunctor F G)
      (fun x m ↦ (μₗ (toBimHom F.toHom).obj.toFunctor x.1 m.1,
        μₗ (toBimHom G.toHom).obj.toFunctor x.2 m.2))
      (fun m y ↦ (μᵣ (toBimHom F.toHom).obj.toFunctor m.1 y.1,
        μᵣ (toBimHom G.toHom).obj.toFunctor m.2 y.2))
      (toBimHom H.toHom).obj.toFunctor (μₗ (toBimHom H.toHom).obj.toFunctor)
      (μᵣ (toBimHom H.toHom).obj.toFunctor) where
  iso := e
  left x m := inv_comparisons
    (L := H.toHom.toBimoduleFunctor.toFunctor.mapIso (c.leftIso x.1 x.2 m.1 m.2))
    (D := (Functor.LeftLinear.μₗIso H.toHom.toBimoduleFunctor.toFunctor _ _).symm)
    (P := (hcompositePair c').mapIso (Iso.prod
      (Functor.LeftLinear.μₗIso F.toHom.toBimoduleFunctor.toFunctor x.1 m.1).symm
      (Functor.LeftLinear.μₗIso G.toHom.toBimoduleFunctor.toFunctor x.2 m.2).symm))
    (hl x m)
  right m y := inv_comparisons
    (L := H.toHom.toBimoduleFunctor.toFunctor.mapIso (c.rightIso m.1 m.2 y.1 y.2))
    (D := (Functor.RightLinear.μᵣIso H.toHom.toBimoduleFunctor.toFunctor _ _).symm)
    (P := (hcompositePair c').mapIso (Iso.prod
      (Functor.RightLinear.μᵣIso F.toHom.toBimoduleFunctor.toFunctor m.1 y.1).symm
      (Functor.RightLinear.μᵣIso G.toHom.toBimoduleFunctor.toFunctor m.2 y.2).symm))
    (hr m y)

/-- The square of an induced functor on codes. -/
def hcompositeCodeSquare :
    ActionMap.Square (hcompositeCodeMap c) (hcompositeCodeMap c')
      (((codedHom M M').obj F).obj.toFunctor.prod ((codedHom N N').obj G).obj.toFunctor)
      (fun x m ↦ (μₗ ((codedHom M M').obj F).obj.toFunctor x.1 m.1,
        μₗ ((codedHom N N').obj G).obj.toFunctor x.2 m.2))
      (fun m y ↦ (μᵣ ((codedHom M M').obj F).obj.toFunctor m.1 y.1,
        μᵣ ((codedHom N N').obj G).obj.toFunctor m.2 y.2))
      ((codedHom Q Q').obj H).obj.toFunctor (μₗ ((codedHom Q Q').obj H).obj.toFunctor)
      (μᵣ ((codedHom Q Q').obj H).obj.toFunctor) :=
  ((((TensorCatBimodule.decodeSquare (toBimHom F.toHom)).prod
        (TensorCatBimodule.decodeSquare (toBimHom G.toHom))).comp
      (hcompositeSquare e hl hr)).change (compositeCodeIso cC) (compositeCodeIso cD)
        (fun f r q ↦ Canon.BimoduleCategory.middle_naturality_left f r q)
        (fun p r _ _ g ↦ Canon.BimoduleCategory.middle_naturality_right p r g)
        (fun f r q ↦ Canon.BimoduleCategory.middle_naturality_left f r q)
        (fun p r _ _ g ↦ Canon.BimoduleCategory.middle_naturality_right p r g)
        (fun f r ↦ μₗ_naturality_left (toBimHom H.toHom).obj.toFunctor f r)
        (fun r _ _ g ↦
          μᵣ_naturality_right (toBimHom H.toHom).obj.toFunctor r g)).restrictTarget.postcomp
    (encodeMapIso (toBimHom H.toHom)) (encodeMapIso_left (toBimHom H.toHom))
    (encodeMapIso_right (toBimHom H.toHom))

variable {F' : M ⟶ M'} {G' : N ⟶ N'} {H' : Q ⟶ Q'} (e' : HInducedIso c c' F' G' H')
  (hl' : HInducedLeft e') (hr' : HInducedRight e') {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}

/-- Transformations commuting with two comparisons commute with the squares on codes. -/
theorem hcompositeCodeSquare_comm
    (h : ∀ m : M.carrier × N.carrier,
      (toBimHomTransformation (f := H.toHom) (g := H'.toHom) γ).hom.toNatTrans.app
          ((hcompositePair c).obj m) ≫ e'.hom.app m =
        e.hom.app m ≫ (hcompositePair c').map
          ((toBimHomTransformation (f := F.toHom) (g := F'.toHom) α).hom.toNatTrans.app m.1 ×ₘ
            (toBimHomTransformation (f := G.toHom) (g := G'.toHom) β).hom.toNatTrans.app m.2))
    (x : BimodCode M × BimodCode N) :
    ((codedHom Q Q').map γ).hom.toNatTrans.app ((hcompositeCode c).obj x) ≫
        (hcompositeCodeSquare e' hl' hr').iso.hom.app x =
      (hcompositeCodeSquare e hl hr).iso.hom.app x ≫ (hcompositeCode c').map
        (((codedHom M M').map α).hom.toNatTrans.app x.1 ×ₘ
          ((codedHom N N').map β).hom.toNatTrans.app x.2) := by
  let y := ((TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj x.1,
    (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj x.2)
  let a := (toBimHomTransformation (f := F.toHom) (g := F'.toHom) α).hom.toNatTrans
  let b := (toBimHomTransformation (f := G.toHom) (g := G'.toHom) β).hom.toNatTrans
  let z := (toBimHomTransformation (f := H.toHom) (g := H'.toHom) γ).hom.toNatTrans
  let i := (TensorCatBimodule.encodeDecodeIso (bimod Q.toBimodCatB)).hom.toNatTrans.app
    ((hcompositePair c).obj y)
  let j := (TensorCatBimodule.encodeDecodeIso (bimod M'.toBimodCatB)).inv.toNatTrans
  let j' := (TensorCatBimodule.encodeDecodeIso (bimod N'.toBimodCatB)).inv.toNatTrans
  let P := hcompositePair c'
  let E := (TensorCatBimodule.encode (bimod Q'.toBimodCatB)).toFunctor
  have n₁ := z.naturality i
  have n₂ : a.app y.1 ≫ j.app (F'.toHom.toBimoduleFunctor.toFunctor.obj y.1) =
      j.app (F.toHom.toBimoduleFunctor.toFunctor.obj y.1) ≫
        (TensorCatBimodule.decode (bimod M'.toBimodCatB)).toFunctor.map
          ((TensorCatBimodule.encode (bimod M'.toBimodCatB)).toFunctor.map (a.app y.1)) :=
    j.naturality (a.app y.1)
  have n₂' : b.app y.2 ≫ j'.app (G'.toHom.toBimoduleFunctor.toFunctor.obj y.2) =
      j'.app (G.toHom.toBimoduleFunctor.toFunctor.obj y.2) ≫
        (TensorCatBimodule.decode (bimod N'.toBimodCatB)).toFunctor.map
          ((TensorCatBimodule.encode (bimod N'.toBimodCatB)).toFunctor.map (b.app y.2)) :=
    j'.naturality (b.app y.2)
  change E.map (z.app _) ≫
      (𝟙 _ ≫ E.map ((toBimHom H'.toHom).obj.toFunctor.map i) ≫ 𝟙 _ ≫
        E.map (𝟙 _ ≫ e'.hom.app y ≫ 𝟙 _ ≫ P.map (j.app _ ×ₘ j'.app _) ≫ 𝟙 _) ≫ 𝟙 _) =
    (𝟙 _ ≫ E.map ((toBimHom H.toHom).obj.toFunctor.map i) ≫ 𝟙 _ ≫
        E.map (𝟙 _ ≫ e.hom.app y ≫ 𝟙 _ ≫ P.map (j.app _ ×ₘ j'.app _) ≫ 𝟙 _) ≫ 𝟙 _) ≫
      E.map (P.map ((TensorCatBimodule.decode (bimod M'.toBimodCatB)).toFunctor.map
          ((TensorCatBimodule.encode (bimod M'.toBimodCatB)).toFunctor.map (a.app y.1)) ×ₘ
        (TensorCatBimodule.decode (bimod N'.toBimodCatB)).toFunctor.map
          ((TensorCatBimodule.encode (bimod N'.toBimodCatB)).toFunctor.map (b.app y.2))))
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Functor.map_comp_assoc, ← n₁, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg E.map ?_
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h y)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm))))
  refine ((hcompositePair c').map_comp _ _).symm.trans
    (Eq.trans ?_ ((hcompositePair c').map_comp _ _))
  exact congrArg (hcompositePair c').map (Prod.ext n₂ n₂')

end BraidedDualizability.BrTensModel

end
