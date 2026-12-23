import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.OfIso
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeFactor
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BalancedEquivalence

/-!
# Balanced Deligne–Kelly products along equivalences

A balanced Deligne–Kelly product stays one when the category acting in the middle is replaced by
a monoidally equivalent one and when the two module categories are replaced by linearly
equivalent ones.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace BraidedDualizability.TensModel

open Canon

universe w v u u₁ u₂ u₃ u₄ u₅

/-- The restriction of an equivalence to full subcategories that correspond under it is an
equivalence. -/
theorem isEquivalence_lift {X : Type u₁} [Category.{u₂} X] {Y : Type u₃} [Category.{u₄} Y]
    (F : X ⥤ Y) [F.IsEquivalence] (P : ObjectProperty X) (Q : ObjectProperty Y)
    (h : ∀ x, P x → Q (F.obj x)) (h' : ∀ x y, Q y → (F.obj x ≅ y) → P x) :
    (Q.lift (P.ι ⋙ F) fun x ↦ h x.obj x.property).IsEquivalence := by
  let Φ := Q.lift (P.ι ⋙ F) fun x ↦ h x.obj x.property
  have : Φ.Faithful := ⟨fun {_ _} f g e ↦
    ObjectProperty.hom_ext _ (F.map_injective congr(($e).hom))⟩
  have : Φ.Full := ⟨fun {_ _} f ↦ ⟨ObjectProperty.homMk (F.preimage f.hom),
    ObjectProperty.hom_ext _ (F.map_preimage f.hom)⟩⟩
  have : Φ.EssSurj := ⟨fun y ↦
    ⟨⟨F.objPreimage y.obj, h' _ _ y.property (F.objObjPreimageIso y.obj)⟩,
      ⟨ObjectProperty.isoMk _ (F.objObjPreimageIso y.obj)⟩⟩⟩
  exact { }

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A balanced Deligne–Kelly product is one over every category that maps to the one acting in
the middle by a monoidal equivalence. -/
theorem isBalancedDeligneKellyProduct_restrict {D' : Type u₄} [Category.{v} D']
    [MonoidalCategory D'] (J : D' ⥤ D) [J.Monoidal] [J.IsEquivalence]
    {B : BalancedFunctor k D M N P} (hB : B.IsBalancedDeligneKellyProduct) :
    letI := restrictRightAction J M
    letI := restrictLeftAction J N
    (B.restrict J).IsBalancedDeligneKellyProduct := by
  let _ := restrictRightAction J M
  let _ := restrictLeftAction J N
  refine ⟨hB.isLocallyPresentable, hB.isCocontinuousBilinear, fun L _ _ _ _ ↦ ?_⟩
  have hL := hB.isEquivalence L
  have : (BalancedFunctor.restrictFunctor J :
      BalancedFunctor k D M N L ⥤ BalancedFunctor k D' M N L).IsEquivalence :=
    BalancedFunctor.isEquivalence_restrictFunctor J
  have hΦ : (ObjectProperty.lift (fun F : BalancedFunctor k D' M N L ↦
      IsCocontinuousBilinear k F.toFunctor)
      (ObjectProperty.ι (fun F : BalancedFunctor k D M N L ↦
        IsCocontinuousBilinear k F.toFunctor) ⋙ BalancedFunctor.restrictFunctor J)
      fun x ↦ x.property).IsEquivalence :=
    isEquivalence_lift (BalancedFunctor.restrictFunctor J :
        BalancedFunctor k D M N L ⥤ BalancedFunctor k D' M N L)
      (fun F ↦ IsCocontinuousBilinear k F.toFunctor) (fun F ↦ IsCocontinuousBilinear k F.toFunctor)
      (fun _ h ↦ h) fun x y hy e ↦
      IsCocontinuousBilinear.of_iso hy
        { hom := e.inv.toNatTrans
          inv := e.hom.toNatTrans
          hom_inv_id := congrArg BalancedTransformation.toNatTrans e.inv_hom_id
          inv_hom_id := congrArg BalancedTransformation.toNatTrans e.hom_inv_id }
  refine @Functor.isEquivalence_of_iso _ _ _ _
    (BalancedFunctor.cocontinuousPostcomp hB.isCocontinuousBilinear L ⋙
      ObjectProperty.lift (fun F : BalancedFunctor k D' M N L ↦
        IsCocontinuousBilinear k F.toFunctor)
      (ObjectProperty.ι (fun F : BalancedFunctor k D M N L ↦
        IsCocontinuousBilinear k F.toFunctor) ⋙ BalancedFunctor.restrictFunctor J)
      fun x ↦ x.property) _ (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm) ?_
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hL hΦ

/-- A cocontinuous linear functor followed by an equivalence is cocontinuous linear only if the
functor is. -/
theorem isCocontinuousLinear_of_equivalence_comp {X : Type u₄} [Category.{v} X] [Preadditive X]
    [Linear k X] {L : Type u₅} [Category.{v} L] [Preadditive L] [Linear k L] {F : X ⥤ N}
    [F.IsEquivalence] (hF : IsCocontinuousLinear k F) {H : N ⥤ L}
    (h : IsCocontinuousLinear k (F ⋙ H)) : IsCocontinuousLinear k H :=
  (hF.inv.comp h).of_iso ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.asEquivalence.counitIso H ≪≫ H.leftUnitor)

section Pullback

variable {M' : Type u₄} [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction D M']
  {N' : Type u₅} [Category.{v} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction D N']

/-- A balanced Deligne–Kelly product stays one after precomposition with two linear equivalences
of module categories, given with linear quasi-inverses. -/
theorem isBalancedDeligneKellyProduct_pullback (F : M' ⥤ M) [F.RightLinear D] [F.IsEquivalence]
    (Q : M ⥤ M') [Q.RightLinear D] (G : N' ⥤ N) [G.LeftLinear D] [G.IsEquivalence] (R : N ⥤ N')
    [R.LeftLinear D] (hF : IsCocontinuousLinear k F) (hQ : IsCocontinuousLinear k Q)
    (hG : IsCocontinuousLinear k G) (hR : IsCocontinuousLinear k R)
    (τ : F ⋙ Q ≅ 𝟭 M') (τ' : Q ⋙ F ≅ 𝟭 M) (σ : G ⋙ R ≅ 𝟭 N') (σ' : R ⋙ G ≅ 𝟭 N)
    (hτ : ∀ m (d : D),
      μᵣ Q (F.obj m) d ≫ Q.map (μᵣ F m d) ≫ τ.hom.app (m ⊙ᵣ d) = τ.hom.app m ⊵ᵣ d)
    (hτ' : ∀ m (d : D),
      μᵣ F (Q.obj m) d ≫ F.map (μᵣ Q m d) ≫ τ'.hom.app (m ⊙ᵣ d) = τ'.hom.app m ⊵ᵣ d)
    (hσ : ∀ (d : D) n,
      μₗ R d (G.obj n) ≫ R.map (μₗ G d n) ≫ σ.hom.app (d ⊙ₗ n) = d ⊴ₗ σ.hom.app n)
    (hσ' : ∀ (d : D) n,
      μₗ G d (R.obj n) ≫ G.map (μₗ R d n) ≫ σ'.hom.app (d ⊙ₗ n) = d ⊴ₗ σ'.hom.app n)
    {B : BalancedFunctor k D M N P} (hB : B.IsBalancedDeligneKellyProduct) :
    (B.pullback F G (hF.isRightExactLinear k)
      (hG.isRightExactLinear k)).IsBalancedDeligneKellyProduct := by
  have hc : IsCocontinuousBilinear k
      (B.pullback F G (hF.isRightExactLinear k) (hG.isRightExactLinear k)).toFunctor :=
    ⟨fun m ↦ hG.comp (hB.isCocontinuousBilinear.cocontinuousLinear_left (F.obj m)),
      fun n ↦ hF.comp (hB.isCocontinuousBilinear.cocontinuousLinear_right (G.obj n))⟩
  refine ⟨hB.isLocallyPresentable, hc, fun L _ _ _ _ ↦ ?_⟩
  have hL := hB.isEquivalence L
  let Φ : BalancedFunctor k D M N L ⥤ BalancedFunctor k D M' N' L :=
    BalancedFunctor.pullbackFunctor F G (hF.isRightExactLinear k) (hG.isRightExactLinear k)
  have : Φ.IsEquivalence := by
    obtain ⟨i⟩ := BalancedFunctor.nonempty_pullbackFunctor_iso (L := L) F Q G R
      (hF.isRightExactLinear k) (hQ.isRightExactLinear k) (hG.isRightExactLinear k)
      (hR.isRightExactLinear k) τ σ hτ hσ
    obtain ⟨i'⟩ := BalancedFunctor.nonempty_pullbackFunctor_iso (L := L) Q F R G
      (hQ.isRightExactLinear k) (hF.isRightExactLinear k) (hR.isRightExactLinear k)
      (hG.isRightExactLinear k) τ' σ' hτ' hσ'
    exact (CategoryTheory.Equivalence.mk _ _ i'.symm i).isEquivalence_functor
  let S : ObjectProperty (BalancedFunctor k D M N L) := fun H ↦
    IsCocontinuousBilinear k H.toFunctor
  let S' : ObjectProperty (BalancedFunctor k D M' N' L) := fun H ↦
    IsCocontinuousBilinear k H.toFunctor
  have hmap : ∀ H, S H → S' (Φ.obj H) := fun H hH ↦
    ⟨fun m ↦ hG.comp (hH.cocontinuousLinear_left (F.obj m)),
      fun n ↦ hF.comp (hH.cocontinuousLinear_right (G.obj n))⟩
  have hΨ : (S'.lift (S.ι ⋙ Φ) fun x ↦ hmap x.obj x.property).IsEquivalence :=
    isEquivalence_lift Φ S S' hmap fun H y hy e ↦ by
      have h : IsCocontinuousBilinear k (Φ.obj H).toFunctor := IsCocontinuousBilinear.of_iso hy
        { hom := e.inv.toNatTrans
          inv := e.hom.toNatTrans
          hom_inv_id := congrArg BalancedTransformation.toNatTrans e.inv_hom_id
          inv_hom_id := congrArg BalancedTransformation.toNatTrans e.hom_inv_id }
      refine ⟨fun m ↦ ?_, fun n ↦ ?_⟩
      · exact (isCocontinuousLinear_of_equivalence_comp hG
          (h.cocontinuousLinear_left (F.objPreimage m))).of_iso
            (H.toFunctor.mapIso (F.objObjPreimageIso m))
      · exact (isCocontinuousLinear_of_equivalence_comp hF
          (H := H.toFunctor.flip.obj (G.obj (G.objPreimage n)))
          (h.cocontinuousLinear_right (G.objPreimage n))).of_iso
            (H.toFunctor.flip.mapIso (G.objObjPreimageIso n))
  refine @Functor.isEquivalence_of_iso _ _ _ _
    (BalancedFunctor.cocontinuousPostcomp hB.isCocontinuousBilinear L ⋙
      S'.lift (S.ι ⋙ Φ) fun x ↦ hmap x.obj x.property) _
    (NatIso.ofComponents (fun H ↦ ObjectProperty.isoMk _
      { hom := { toNatTrans := 𝟙 _, comm := fun m d n ↦ ?_ }
        inv := { toNatTrans := 𝟙 _, comm := fun m d n ↦ ?_ }
        hom_inv_id := BalancedFunctor.hom_ext (Category.comp_id _)
        inv_hom_id := BalancedFunctor.hom_ext (Category.comp_id _) })
      fun {H H'} f ↦ ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hL hΨ)
  · exact (Category.comp_id _).trans (((congrArg (_ ≫ ·) (H.obj.map_comp _ _).symm).trans
      (H.obj.map_comp _ _).symm).trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (((congrArg (_ ≫ ·) (H.obj.map_comp _ _).symm).trans
      (H.obj.map_comp _ _).symm).symm.trans (Category.id_comp _).symm)

end Pullback

end BraidedDualizability.TensModel
