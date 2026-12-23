import Canon.Other.Proofs.Lemmas.Category.Action.Prod
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.ActionMapSquare
import Canon.PrTensor.Presentation.Proofs.Model.CodeComposition
import Canon.PrTensor.Presentation.Proofs.Model.ProductTransport
import Canon.PrTensor.Presentation.Proofs.Model.Relations

/-!
# Deligne–Kelly products on codes

Products of presentable tensor categories, of their bimodule categories and of cocontinuous
bimodule functors are moved to codes: the box of a product becomes a functor of pairs of codes that
is still a Deligne–Kelly product and still respects the componentwise structures.

## Main definitions

* `BraidedDualizability.TensModel.TensorCatProduct.codedBox`: products of coded tensor categories;
* `BraidedDualizability.TensModel.BimoduleProduct.codedActionMap`: products of coded bimodules,
  with their comparisons of actions;
* `BraidedDualizability.TensModel.FunctorProduct.codedSquare`: products of coded bimodule functors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod
open Canon

namespace BraidedDualizability.TensModel

universe u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Restricted

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {P : Type u₃} [Category.{v₃} P] [MonoidalCategory P]
  {Q : Type u₄} [Category.{v₄} Q] [MonoidalCategory Q]

variable {X R : Type*} [Category X] [Category R]
  [MonoidalLeftAction C X] [MonoidalRightAction D X]
  [MonoidalLeftAction P R] [MonoidalRightAction Q R]

/-- A functor linear for actions restricted along monoidal functors is compatible along them. -/
def actionMapOfRestricted (J : C ⥤ P) [J.Monoidal] (K : D ⥤ Q) [K.Monoidal] (G : X ⥤ R)
    {β : ∀ (c : C) (x : X) (d : D), (c ⊙ₗ x) ⊙ᵣ d ≅ c ⊙ₗ (x ⊙ᵣ d)}
    {γ : ∀ (p : P) (r : R) (q : Q), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)}
    (hG : letI := restrictLeftAction J R; G.LeftLinear C)
    (hG' : letI := restrictRightAction K R; G.RightLinear D)
    (hm : letI := restrictLeftAction J R; letI := restrictRightAction K R
      ∀ c x d, μₗ G c x ⊵ᵣ d ≫ μᵣ G (c ⊙ₗ x) d ≫ G.map (β c x d).hom =
        (γ (J.obj c) (G.obj x) (K.obj d)).hom ≫ c ⊴ₗ μᵣ G x d ≫ μₗ G c (x ⊙ᵣ d)) :
    ActionMap J K β γ G :=
  letI := restrictLeftAction J R
  letI := restrictRightAction K R
  { left := fun c x ↦ Functor.LeftLinear.μₗIso G c x
    left_naturality := fun {c c'} f {x x'} g ↦ by
      rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def, G.map_comp,
        Category.assoc]
      change J.map f ⊵ₗ G.obj x ≫ c' ⊴ₗ G.map g ≫ μₗ G c' x' = μₗ G c x ≫ _
      rw [μₗ_naturality_right, ← Category.assoc]
      exact (congrArg (· ≫ _) (μₗ_naturality_left G f x)).trans (Category.assoc _ _ _)
    left_assoc := fun c c' x ↦ by
      change μ J c c' ⊵ₗ G.obj x ≫ μₗ G (c ⊗ c') x ≫ G.map (αₗ c c' x).hom =
        (αₗ (J.obj c) (J.obj c') (G.obj x)).hom ≫ c ⊴ₗ μₗ G c' x ≫ μₗ G c (c' ⊙ₗ x)
      rw [μₗ_associativity]
      change μ J c c' ⊵ₗ G.obj x ≫ (δ J c c' ⊵ₗ G.obj x ≫ _) ≫ _ = _
      rw [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.μ_δ]
      simp
    left_unit := fun x ↦ by
      change ε J ⊵ₗ G.obj x ≫ μₗ G (𝟙_ C) x ≫ G.map (λₗ x).hom = _
      rw [← μₗ_unitality]
      change ε J ⊵ₗ G.obj x ≫ η J ⊵ₗ G.obj x ≫ _ = _
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.ε_η]
      simp
    right := fun x d ↦ Functor.RightLinear.μᵣIso G x d
    right_naturality := fun {x x'} g {d d'} f ↦ by
      rw [MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def, G.map_comp,
        Category.assoc]
      change G.map g ⊵ᵣ d ≫ G.obj x' ⊴ᵣ f ≫ μᵣ G x' d' = μᵣ G x d ≫ _
      rw [μᵣ_naturality_right, μᵣ_naturality_left_assoc]
    right_assoc := fun x d d' ↦ by
      change G.obj x ⊴ᵣ μ K d d' ≫ μᵣ G x (d ⊗ d') ≫ G.map (αᵣ x d d').hom =
        (αᵣ (G.obj x) (K.obj d) (K.obj d')).hom ≫ μᵣ G x d ⊵ᵣ d' ≫ μᵣ G (x ⊙ᵣ d) d'
      rw [μᵣ_associativity]
      change G.obj x ⊴ᵣ μ K d d' ≫ (G.obj x ⊴ᵣ δ K d d' ≫ _) ≫ _ = _
      rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp_assoc,
        Functor.Monoidal.μ_δ]
      simp
    right_unit := fun x ↦ by
      change G.obj x ⊴ᵣ ε K ≫ μᵣ G x (𝟙_ D) ≫ G.map (ρᵣ x).hom = _
      rw [← μᵣ_unitality]
      change G.obj x ⊴ᵣ ε K ≫ G.obj x ⊴ᵣ η K ≫ _ = _
      rw [← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.ε_η]
      simp
    middle := hm }

end Restricted

attribute [local instance] prodLeftAction prodRightAction

variable {k : Type u} [Field k]

namespace TensorCatProduct

variable {C C' P : Canon.TensorCat.{u, u, u + 1} k} (e : TensorCatProduct C C' P)

/-- The product of tensor categories on codes, a monoidal functor. -/
abbrev codedBox : (TensorCat.code C).Obj × (TensorCat.code C').Obj ⥤ (TensorCat.code P).Obj :=
  ((TensorCat.decode C).prod (TensorCat.decode C') ⋙ e.box) ⋙ (TensorCat.encode P)

/-- The coded product decodes to the product. -/
def codedBoxIso : codedBox e ⋙ TensorCat.decode P ≅
    (TensorCat.decode C).prod (TensorCat.decode C') ⋙ e.box :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (TensorCat.encodeDecodeIso P) ≪≫
    Functor.rightUnitor _

instance : NatTrans.IsMonoidal (codedBoxIso e).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((TensorCat.decode C).prod (TensorCat.decode C') ⋙ e.box)
      (TensorCat.encodeDecodeIso P).hom ≫ (Functor.rightUnitor _).hom))

/-- The coded product is a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_codedBox : IsDeligneKellyProduct k (Functor.curry.obj (codedBox e)) :=
  isDeligneKellyProduct_transport e.isDeligneKellyProduct (TensorCat.codeEquivalence C)
    (TensorCat.codeEquivalence C') (TensorCat.codeEquivalence P)
    (TensorCat.isCocontinuousLinear_codeEquivalence C)
    (TensorCat.isCocontinuousLinear_codeEquivalence C')
    (TensorCat.isCocontinuousLinear_codeEquivalence P) (codedBoxIso e)

end TensorCatProduct

namespace TensorCatBimodule

variable {S T : Canon.TensorCat.{u, u, u + 1} k} (M : Canon.TensorCatBimodule S T)

/-- Decoding is compatible with the actions along decoding. -/
def decodeActionMap :
    ActionMap (TensorCat.decode S) (TensorCat.decode T)
      (fun (c : (TensorCat.code S).Obj) (x : (code M).Obj) (d : (TensorCat.code T).Obj) ↦
        BimoduleCategory.middle k c x d)
      (fun p m q ↦ BimoduleCategory.middle k p m q) (decode M).toFunctor :=
  actionMapOfRestricted (TensorCat.decode S) (TensorCat.decode T) (decode M).toFunctor
    (decode M).leftLinear (decode M).rightLinear (decode M).μ_middle

variable {M} {N : Canon.TensorCatBimodule S T}
  (F : BimHom k S.carrier T.carrier M.carrier N.carrier)

/-- A bimodule functor and its coded functor form a square with decoding. -/
def decodeSquare :
    ActionMap.Square (decodeActionMap M) (decodeActionMap N) ((codeMap M N).obj F).obj.toFunctor
      (μₗ ((codeMap M N).obj F).obj.toFunctor) (μᵣ ((codeMap M N).obj F).obj.toFunctor)
      F.obj.toFunctor (μₗ F.obj.toFunctor) (μᵣ F.obj.toFunctor) where
  iso := Functor.isoWhiskerLeft ((decode M).toFunctor ⋙ F.obj.toFunctor)
    (codeEquivalence N).counitIso.symm
  left c x := by
    let i := (encodeDecodeIso N).inv
    let f := μₗ F.obj.toFunctor ((TensorCat.decode S).obj c) ((decode M).toFunctor.obj x) ≫
      F.obj.toFunctor.map (μₗ (decode M).toFunctor c x)
    have n := i.toNatTrans.naturality f
    have l := i.left_comm c (F.obj.toFunctor.obj ((decode M).toFunctor.obj x))
    change μₗ F.obj.toFunctor ((TensorCat.decode S).obj c) _ ≫
        F.obj.toFunctor.map (μₗ (decode M).toFunctor c x) ≫ i.toNatTrans.app _ =
      (TensorCat.decode S).obj c ⊴ₗ
          i.toNatTrans.app (F.obj.toFunctor.obj ((decode M).toFunctor.obj x)) ≫
        μₗ (decode N).toFunctor c _ ≫
          (decode N).toFunctor.map (μₗ (encode N).toFunctor c _ ≫ (encode N).toFunctor.map f)
    refine (Category.assoc _ _ _).symm.trans (n.trans ?_)
    refine (congrArg (· ≫ _) ((Category.id_comp _).symm.trans l)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((decode N).toFunctor.map_comp _ _).symm)))
  right x d := by
    let i := (encodeDecodeIso N).inv
    let f := μᵣ F.obj.toFunctor ((decode M).toFunctor.obj x) ((TensorCat.decode T).obj d) ≫
      F.obj.toFunctor.map (μᵣ (decode M).toFunctor x d)
    have n := i.toNatTrans.naturality f
    have r := i.right_comm (F.obj.toFunctor.obj ((decode M).toFunctor.obj x)) d
    change μᵣ F.obj.toFunctor _ ((TensorCat.decode T).obj d) ≫
        F.obj.toFunctor.map (μᵣ (decode M).toFunctor x d) ≫ i.toNatTrans.app _ =
      i.toNatTrans.app (F.obj.toFunctor.obj ((decode M).toFunctor.obj x)) ⊵ᵣ
          (TensorCat.decode T).obj d ≫
        μᵣ (decode N).toFunctor _ d ≫
          (decode N).toFunctor.map (μᵣ (encode N).toFunctor _ d ≫ (encode N).toFunctor.map f)
    refine (Category.assoc _ _ _).symm.trans (n.trans ?_)
    refine (congrArg (· ≫ _) ((Category.id_comp _).symm.trans r)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((decode N).toFunctor.map_comp _ _).symm)))

end TensorCatBimodule

namespace BimoduleProduct

open TensorCatBimodule (code decode encode codeEquivalence decodeActionMap
  isCocontinuousLinear_codeEquivalence)

variable {C C' P D D' Q : Canon.TensorCat.{u, u, u + 1} k}
  {eC : TensorCatProduct C C' P} {eD : TensorCatProduct D D' Q}
  {M : Canon.TensorCatBimodule C D}
  {M' : Canon.TensorCatBimodule C' D'}
  {R : Canon.TensorCatBimodule P Q}
  (e : BimoduleProduct eC eD M M' R)

/-- The product of bimodule categories, compatible with the componentwise actions. -/
def actionMap : ActionMap eC.box eD.box
    (fun c (m : M.carrier × M'.carrier) d ↦ Iso.prod (BimoduleCategory.middle k c.1 m.1 d.1)
      (BimoduleCategory.middle k c.2 m.2 d.2))
    (fun p r q ↦ BimoduleCategory.middle k p r q) e.box where
  left := e.leftIso
  left_naturality := e.leftIso_naturality
  left_assoc := e.leftIso_assoc
  left_unit := e.leftIso_unit
  right := e.rightIso
  right_naturality := e.rightIso_naturality
  right_assoc := e.rightIso_assoc
  right_unit := e.rightIso_unit
  middle := e.middle

/-- The product of bimodule categories on codes. -/
abbrev codedBox : (code M).Obj × (code M').Obj ⥤ (code R).Obj :=
  ((decode M).toFunctor.prod (decode M').toFunctor ⋙ e.box) ⋙ (encode R).toFunctor

/-- The coded product of bimodule categories is compatible with the componentwise actions. -/
def codedActionMap : ActionMap (TensorCatProduct.codedBox eC) (TensorCatProduct.codedBox eD)
    (fun c (m : (code M).Obj × (code M').Obj) d ↦ Iso.prod (BimoduleCategory.middle k c.1 m.1 d.1)
      (BimoduleCategory.middle k c.2 m.2 d.2))
    (fun (p : (TensorCat.code P).Obj) (r : (code R).Obj) (q : (TensorCat.code Q).Obj) ↦
      BimoduleCategory.middle k p r q)
    e.codedBox :=
  ((((decodeActionMap M).prod (decodeActionMap M')).comp e.actionMap).change
      (TensorCatProduct.codedBoxIso eC)
      (TensorCatProduct.codedBoxIso eD) (fun f r q ↦ BimoduleCategory.middle_naturality_left f r q)
      (fun p r _ _ g ↦ BimoduleCategory.middle_naturality_right p r g)).restrictTarget.postcomp
    (encode R).toFunctor (encode R).μ_middle

/-- The coded product of bimodule categories is a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_codedBox : IsDeligneKellyProduct k (Functor.curry.obj e.codedBox) :=
  isDeligneKellyProduct_transport e.isDeligneKellyProduct (codeEquivalence M)
    (codeEquivalence M') (codeEquivalence R)
    (isCocontinuousLinear_codeEquivalence M)
    (isCocontinuousLinear_codeEquivalence M')
    (isCocontinuousLinear_codeEquivalence R)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (codeEquivalence R).counitIso ≪≫
      Functor.rightUnitor _)

end BimoduleProduct

namespace FunctorProduct

open TensorCatBimodule (code decode encode codeEquivalence encodeDecodeIso codeMap decodeSquare)

variable {C C' P D D' Q : Canon.TensorCat.{u, u, u + 1} k}
  {eC : TensorCatProduct C C' P} {eD : TensorCatProduct D D' Q}
  {M N : Canon.TensorCatBimodule C D}
  {M' N' : Canon.TensorCatBimodule C' D'}
  {R S : Canon.TensorCatBimodule P Q}
  {eM : BimoduleProduct eC eD M M' R}
  {eN : BimoduleProduct eC eD N N' S}
  {F : BimHom k C.carrier D.carrier M.carrier N.carrier}
  {F' : BimHom k C'.carrier D'.carrier M'.carrier N'.carrier}
  {H : BimHom k P.carrier Q.carrier R.carrier S.carrier}
  (h : FunctorProduct eM eN F.obj F'.obj H.obj)

/-- A product of bimodule functors, as a square. -/
def square :
    ActionMap.Square eM.actionMap eN.actionMap (F.obj.toFunctor.prod F'.obj.toFunctor)
      (fun c m ↦ (μₗ F.obj.toFunctor c.1 m.1, μₗ F'.obj.toFunctor c.2 m.2))
      (fun m d ↦ (μᵣ F.obj.toFunctor m.1 d.1, μᵣ F'.obj.toFunctor m.2 d.2))
      H.obj.toFunctor (μₗ H.obj.toFunctor) (μᵣ H.obj.toFunctor) where
  iso := h.iso
  left := h.leftAction
  right := h.rightAction

/-- A product of bimodule functors on codes, as a square. -/
def codedSquare :
    ActionMap.Square eM.codedActionMap eN.codedActionMap
      (((codeMap M N).obj F).obj.toFunctor.prod ((codeMap M' N').obj F').obj.toFunctor)
      (fun c m ↦ (μₗ ((codeMap M N).obj F).obj.toFunctor c.1 m.1,
        μₗ ((codeMap M' N').obj F').obj.toFunctor c.2 m.2))
      (fun m d ↦ (μᵣ ((codeMap M N).obj F).obj.toFunctor m.1 d.1,
        μᵣ ((codeMap M' N').obj F').obj.toFunctor m.2 d.2))
      ((codeMap R S).obj H).obj.toFunctor (μₗ ((codeMap R S).obj H).obj.toFunctor)
      (μᵣ ((codeMap R S).obj H).obj.toFunctor) :=
  ((((decodeSquare F).prod (decodeSquare F')).comp h.square).change
      (TensorCatProduct.codedBoxIso eC) (TensorCatProduct.codedBoxIso eD)
        (fun f r q ↦ BimoduleCategory.middle_naturality_left f r q)
        (fun p r _ _ g ↦ BimoduleCategory.middle_naturality_right p r g)
        (fun f r q ↦ BimoduleCategory.middle_naturality_left f r q)
        (fun p r _ _ g ↦ BimoduleCategory.middle_naturality_right p r g)
        (fun f r ↦ μₗ_naturality_left H.obj.toFunctor f r)
        (fun r _ _ g ↦ μᵣ_naturality_right H.obj.toFunctor r g)).restrictTarget.postcomp
    (Functor.isoWhiskerRight (Functor.isoWhiskerRight (codeEquivalence R).counitIso H.obj.toFunctor)
      (encode S).toFunctor :)
    (fun p r ↦ by
      have l := (encodeDecodeIso R).hom.left_comm p r
      let a := μₗ (decode R).toFunctor p ((encode R).toFunctor.obj r)
      let b := (decode R).toFunctor.map (μₗ (encode R).toFunctor p r)
      let i := (encodeDecodeIso R).hom.toNatTrans
      change (μₗ (encode S).toFunctor p _ ≫ (encode S).toFunctor.map
          (μₗ H.obj.toFunctor ((TensorCat.decode P).obj p) _ ≫ H.obj.toFunctor.map a)) ≫
          (encode S).toFunctor.map (H.obj.toFunctor.map b) ≫
            (encode S).toFunctor.map (H.obj.toFunctor.map (i.app _)) =
        p ⊴ₗ (encode S).toFunctor.map (H.obj.toFunctor.map (i.app r)) ≫
          μₗ (encode S).toFunctor p _ ≫
            (encode S).toFunctor.map (μₗ H.obj.toFunctor ((TensorCat.decode P).obj p) r)
      rw [μₗ_naturality_right_assoc, Category.assoc]
      simp only [← Functor.map_comp, Category.assoc]
      refine congrArg (_ ≫ ·) ((congrArg _ ?_).trans ((encode S).toFunctor.map_comp _ _))
      refine Eq.trans ?_
        (μₗ_naturality_right H.obj.toFunctor ((TensorCat.decode P).obj p) (i.app r)).symm
      exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (H.obj.toFunctor.map_comp _ _).symm).trans
        ((H.obj.toFunctor.map_comp _ _).symm.trans (congrArg H.obj.toFunctor.map
          ((Category.assoc _ _ _).symm.trans (l.trans (Category.comp_id _)))))))
    (fun r q ↦ by
      have l := (encodeDecodeIso R).hom.right_comm r q
      let a := μᵣ (decode R).toFunctor ((encode R).toFunctor.obj r) q
      let b := (decode R).toFunctor.map (μᵣ (encode R).toFunctor r q)
      let i := (encodeDecodeIso R).hom.toNatTrans
      change (μᵣ (encode S).toFunctor _ q ≫ (encode S).toFunctor.map
          (μᵣ H.obj.toFunctor _ ((TensorCat.decode Q).obj q) ≫ H.obj.toFunctor.map a)) ≫
          (encode S).toFunctor.map (H.obj.toFunctor.map b) ≫
            (encode S).toFunctor.map (H.obj.toFunctor.map (i.app _)) =
        (encode S).toFunctor.map (H.obj.toFunctor.map (i.app r)) ⊵ᵣ q ≫
          μᵣ (encode S).toFunctor _ q ≫
            (encode S).toFunctor.map (μᵣ H.obj.toFunctor r ((TensorCat.decode Q).obj q))
      rw [μᵣ_naturality_left_assoc, Category.assoc]
      simp only [← Functor.map_comp, Category.assoc]
      refine congrArg (_ ≫ ·) ((congrArg _ ?_).trans ((encode S).toFunctor.map_comp _ _))
      refine Eq.trans ?_
        (μᵣ_naturality_left H.obj.toFunctor (i.app r) ((TensorCat.decode Q).obj q)).symm
      exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (H.obj.toFunctor.map_comp _ _).symm).trans
        ((H.obj.toFunctor.map_comp _ _).symm.trans (congrArg H.obj.toFunctor.map
          ((Category.assoc _ _ _).symm.trans (l.trans (Category.comp_id _)))))))

variable {G : BimHom k C.carrier D.carrier M.carrier N.carrier}
  {G' : BimHom k C'.carrier D'.carrier M'.carrier N'.carrier}
  {K : BimHom k P.carrier Q.carrier R.carrier S.carrier}
  {h} {h' : FunctorProduct eM eN G.obj G'.obj K.obj} {η : F ⟶ G} {η' : F' ⟶ G'} {ζ : H ⟶ K}

variable (h h') in
/-- A product of bimodule transformations commutes with the coded squares. -/
theorem codedSquare_comm (hζ : h.IsExternalTransformation h' η.hom η'.hom ζ.hom)
    (x : (code M).Obj × (code M').Obj) :
    ((codeMap R S).map ζ).hom.toNatTrans.app (eM.codedBox.obj x) ≫ h'.codedSquare.iso.hom.app x =
      h.codedSquare.iso.hom.app x ≫ eN.codedBox.map
        ((((codeMap M N).map η).hom.toNatTrans.app x.1,
            ((codeMap M' N').map η').hom.toNatTrans.app x.2) :
          (((codeMap M N).obj F).obj.toFunctor.obj x.1,
            ((codeMap M' N').obj F').obj.toFunctor.obj x.2) ⟶
          (((codeMap M N).obj G).obj.toFunctor.obj x.1,
            ((codeMap M' N').obj G').obj.toFunctor.obj x.2)) := by
  let y := ((decode M).toFunctor.obj x.1, (decode M').toFunctor.obj x.2)
  let i := (encodeDecodeIso R).hom.toNatTrans.app (eM.box.obj y)
  let j := (encodeDecodeIso N).inv.toNatTrans
  let j' := (encodeDecodeIso N').inv.toNatTrans
  have n₁ := ζ.hom.toNatTrans.naturality i
  have n₂ : η.hom.toNatTrans.app y.1 ≫ j.app (G.obj.toFunctor.obj y.1) =
      j.app (F.obj.toFunctor.obj y.1) ≫ (decode N).toFunctor.map
        ((encode N).toFunctor.map (η.hom.toNatTrans.app y.1)) :=
    j.naturality (η.hom.toNatTrans.app y.1)
  have n₂' : η'.hom.toNatTrans.app y.2 ≫ j'.app (G'.obj.toFunctor.obj y.2) =
      j'.app (F'.obj.toFunctor.obj y.2) ≫ (decode N').toFunctor.map
        ((encode N').toFunctor.map (η'.hom.toNatTrans.app y.2)) :=
    j'.naturality (η'.hom.toNatTrans.app y.2)
  change (encode S).toFunctor.map (ζ.hom.toNatTrans.app _) ≫
      (𝟙 _ ≫ (encode S).toFunctor.map (K.obj.toFunctor.map i) ≫ 𝟙 _ ≫
        (encode S).toFunctor.map (𝟙 _ ≫ h'.iso.hom.app y ≫ 𝟙 _ ≫
          eN.box.map (j.app (G.obj.toFunctor.obj y.1) ×ₘ j'.app (G'.obj.toFunctor.obj y.2)) ≫ 𝟙 _) ≫
            𝟙 _) =
    (𝟙 _ ≫ (encode S).toFunctor.map (H.obj.toFunctor.map i) ≫ 𝟙 _ ≫
        (encode S).toFunctor.map (𝟙 _ ≫ h.iso.hom.app y ≫ 𝟙 _ ≫
          eN.box.map (j.app (F.obj.toFunctor.obj y.1) ×ₘ j'.app (F'.obj.toFunctor.obj y.2)) ≫ 𝟙 _) ≫
            𝟙 _) ≫
      (encode S).toFunctor.map (eN.box.map
        ((decode N).toFunctor.map ((encode N).toFunctor.map (η.hom.toNatTrans.app y.1)) ×ₘ
          (decode N').toFunctor.map ((encode N').toFunctor.map (η'.hom.toNatTrans.app y.2))))
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Functor.map_comp_assoc, ← n₁, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (encode S).toFunctor.map ?_
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hζ y)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)))
  refine (eN.box.map_comp _ _).symm.trans (Eq.trans ?_ (eN.box.map_comp _ _))
  exact congrArg eN.box.map (Prod.ext n₂ n₂')

end FunctorProduct

end BraidedDualizability.TensModel

end
