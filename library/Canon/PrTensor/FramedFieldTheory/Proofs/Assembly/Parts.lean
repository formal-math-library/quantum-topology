/-
The field theories of cp-rigid tensor categories from their parts.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure
import Canon.Lemmas.PrTensor.RigidBrTensClosure
import Canon.PrTensor.FramedFieldTheory.Statements
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.TwoCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.ExtendedTheories
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.SendsTo
import Canon.PrTensor.FramedFieldTheory.Proofs.Extension.Extends
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowSquares

/-!
# The field theories of cp-rigid tensor categories from their parts

A part of a presented space for a class of labels is a symmetric monoidal object over it whose
cells are, level by level, equivalent to labels of the class. Parts with duals below the
top dimension give the field theories of the corollary, and parts with all duals their extension.

## Main definitions and results

* `BraidedDualizability.FFT.IsTensPartMap`, `BraidedDualizability.FFT.IsBrTensPartMap`: a map all
  of whose cells go to cells equivalent to labels of the class.
* `BraidedDualizability.FFT.exists_theory_tens`, `BraidedDualizability.FFT.exists_theory_brTens`,
  `BraidedDualizability.FFT.exists_extension_brFus`
* `BraidedDualizability.FFT.exists_framedFieldTheory_of_parts`
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherBord PrTensor
open HigherCat.NUpleSimplicialSpace (objMap)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.FFT

open FFTEngine

variable {k : Type u} [Field k]

/-- The objects and arrows of `D` go to cells equivalent to labels of cp-rigid cells. -/
structure IsTensPartMap {T D : Diagram.{v} 3} (P : TensPresentation k T) (F : D ⟶ T) : Prop where
  /-- Objects go to cp-rigid tensor categories. -/
  obj (b : (D.obj (1 : ℕ)).Obj) : ∃ C : TensCat k, IsCpRigid k C.carrier ∧
    IsEquivalentObj _ (objMap (F.app (1 : ℕ)) b) (P.obj C)
  /-- Arrows go to bimodule categories with enough compact projectives. -/
  one (b : ((arrowsFunctor 2).obj (D.obj (1 : ℕ))).Obj) :
    ∃ (C D' : TensCat k) (M : BimodCatB C D'), IsCpRigid k C.carrier ∧ IsCpRigid k D'.carrier ∧
      HasEnoughCompactProjectives k M.carrier ∧
        IsEquivalentObj _ (objMap ((arrowsFunctor 2).map (F.app (1 : ℕ))) b)
          (objMap (homSpaceArrow (T.obj (1 : ℕ)) _ _) (P.one M))

/-- The cells of `D` below the top dimension go to cells equivalent to labels of cells of `S`. -/
structure IsBrTensPartMap {A D : Diagram.{v} 4} (P : BrTensPresentation (⊤ : SubBrTens k) A)
    (S : SubBrTens k) (F : D ⟶ A) : Prop where
  /-- Objects go to objects of `S`. -/
  obj (b : (D.obj (1 : ℕ)).Obj) : ∃ X : (⊤ : SubBrTens k).Obj, S.obj X.1 ∧
    IsEquivalentObj _ (objMap (F.app (1 : ℕ)) b) (P.obj X)
  /-- Arrows go to 1-morphisms of `S`. -/
  one (b : ((arrowsFunctor 3).obj (D.obj (1 : ℕ))).Obj) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C : (⊤ : SubBrTens k).One X Y), S.one C.1 ∧
      IsEquivalentObj _ (objMap ((arrowsFunctor 3).map (F.app (1 : ℕ))) b)
        (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one C))
  /-- Arrows of arrows go to 2-morphisms of `S`. -/
  two (b : ((arrowsFunctor 3 ⋙ arrowsFunctor 2).obj (D.obj (1 : ℕ))).Obj) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (M : (⊤ : SubBrTens k).Two C C'), S.two M.1 ∧
      IsEquivalentObj _ (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2).map (F.app (1 : ℕ))) b)
        (objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (P.two M))
  /-- Arrows of arrows of arrows go to 3-morphisms of `S`. -/
  three (b : ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj
      (D.obj (1 : ℕ))).Obj) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (M N : (⊤ : SubBrTens k).Two C C') (f : (⊤ : SubBrTens k).Three M N), S.three f.1 ∧
      IsEquivalentObj _ (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
          (F.app (1 : ℕ))) b) (objMap
          (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) (P.three f))

/-- An object in the component of one equivalent to a third is equivalent to it. -/
theorem isEquivalentObj_of_π₀_mk_eq {n : ℕ} {X : NUpleSimplicialSpace.{v} n}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) (h' : IsEquivalentObj X y z) : IsEquivalentObj X x z :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal hX x z).2
    (h.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX y z).1 h'))

/-- A coherent map with values, up to paths, in the image of a part takes its values in the class
of the part. -/
theorem hasValuesIn_of_isBrTensPartMap {B A D : Diagram.{v} 4}
    {P : BrTensPresentation (⊤ : SubBrTens k) A} {S : SubBrTens k}
    (hA : IsSymmetricMonoidalComplete A) {F : D ⟶ A} (hF : IsBrTensPartMap P S F)
    (Z : (symmMonoidalFun B A).Obj)
    (hZ : ∀ d y, ∃ b, SSet.π₀.mk (valueAt d y Z) =
      SSet.π₀.mk (((F.app d.1).app d.2).app (op ⦋0⦌) b)) :
    BrTensPresentation.HasValuesIn P S Z := by
  have c₁ := BrTensModel.isCompleteNFoldSegal_arrows (hA.2 (1 : ℕ)) ⦋1⦌
  have c₂ := BrTensModel.isCompleteNFoldSegal_arrows c₁ ⦋1⦌
  have c₃ := BrTensModel.isCompleteNFoldSegal_arrows c₂ ⦋1⦌
  refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hZ ((1 : ℕ), op (zeroIndex 4)) c
    obtain ⟨X, hX, he⟩ := hF.obj b
    exact ⟨X, hX, sendsTo_id Z
      (hb.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 he))⟩
  · obtain ⟨b, hb⟩ := hZ ((1 : ℕ), op (oneIndex 3)) c
    obtain ⟨X, Y, C, hC, he⟩ := hF.one b
    exact ⟨X, Y, C, hC, sendsTo_one Z
      (hb.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal c₁ _ _).1 he))⟩
  · obtain ⟨b, hb⟩ := hZ ((1 : ℕ), op (twoIndex 2)) c
    obtain ⟨X, Y, C, C', M, hM, he⟩ := hF.two b
    exact ⟨X, Y, C, C', M, hM, sendsTo_two Z
      (hb.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal c₂ _ _).1 he))⟩
  · obtain ⟨b, hb⟩ := hZ ((1 : ℕ), op (threeIndex 1)) c
    obtain ⟨X, Y, C, C', M, N, f, hf, he⟩ := hF.three b
    exact ⟨X, Y, C, C', M, N, f, hf, sendsTo_three Z
      (hb.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal c₃ _ _).1 he))⟩

/-- A part of a presented Tens with duals below dimension two gives theories with rigid values. -/
theorem exists_theory_tens {T : Diagram.{u + 1} 3} (hT : IsSymmetricMonoidalComplete T)
    {P : TensPresentation k T} {C : TensCat k} {D : Diagram.{u + 1} 3}
    (hD : IsSymmetricMonoidal (trunc D)) (hd : HasDuals (trunc D)) (F : D ⟶ T)
    (hF : IsTensPartMap P F) (x : (D.obj (1 : ℕ)).Obj)
    (hx : IsEquivalentObj (T.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) x) (P.obj C)) :
    ∃ Z : (symmMonoidalFun (framedBord.{u} 2) T).Obj, P.HasRigidValues Z ∧
      IsEquivalentObj (T.obj (1 : ℕ))
        ((symmMonoidalFun.evalObj (A := framedBord.{u} 2) T
          (ULift.up (PBordFrGamma.point 2))).app (op ⦋0⦌) Z) (P.obj C) := by
  obtain ⟨Z, hpt, hv⟩ := exists_extended_theory_over (n := 1) hT hD hd F x
  refine ⟨Z, ⟨fun c => ?_, fun c => ?_⟩, isEquivalentObj_of_π₀_mk_eq (hT.2 _) hpt hx⟩
  · obtain ⟨b, hb⟩ := hv ((((1 : ℕ) : SegalGamma), op (zeroIndex 3))) c
    obtain ⟨C', hC', e⟩ := hF.obj b
    exact ⟨C', hC', sendsTo_id Z
      (hb.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hT.2 (1 : ℕ)) _ _).1 e))⟩
  · obtain ⟨b, hb⟩ := hv ((((1 : ℕ) : SegalGamma), op (oneIndex 2))) c
    obtain ⟨C', D', M, h₁, h₂, h₃, e⟩ := hF.one b
    exact ⟨C', D', M, h₁, h₂, h₃, sendsTo_one Z
      (hb.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal
        (BrTensModel.isCompleteNFoldSegal_arrows (hT.2 (1 : ℕ)) ⦋1⦌) _ _).1 e))⟩

/-- A part of a presented BrTens with duals below dimension three gives theories with values in
the class. -/
theorem exists_theory_brTens {A : Diagram.{u + 1} 4} (hA : IsSymmetricMonoidalComplete A)
    {P : BrTensPresentation (⊤ : SubBrTens k) A} {S : SubBrTens k} {X : BrTensCat k}
    {D : Diagram.{u + 1} 4} (hD : IsSymmetricMonoidal (trunc D)) (hd : HasDuals (trunc D))
    (F : D ⟶ A) (hF : IsBrTensPartMap P S F) (x : (D.obj (1 : ℕ)).Obj)
    (hx : IsEquivalentObj (A.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) x) (P.obj ⟨X, trivial⟩)) :
    ∃ Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj, BrTensPresentation.HasValuesIn P S Z ∧
      IsEquivalentObj (A.obj (1 : ℕ))
        ((symmMonoidalFun.evalObj (A := framedBord.{u} 3) A
          (ULift.up (PBordFrGamma.point 3))).app (op ⦋0⦌) Z) (P.obj ⟨X, trivial⟩) := by
  obtain ⟨Z, hpt, hv⟩ := exists_extended_theory_over (n := 2) hA hD hd F x
  exact ⟨Z, hasValuesIn_of_isBrTensPartMap hA hF Z hv,
    isEquivalentObj_of_π₀_mk_eq (hA.2 _) hpt hx⟩

/-- A part of a presented BrTens with all duals gives the extensions of the 3-dimensional
theories with the same value at the point. -/
theorem exists_extension_brFus {A : Diagram.{u + 1} 4} (hA : IsSymmetricMonoidalComplete A)
    {P : BrTensPresentation (⊤ : SubBrTens k) A} {S : SubBrTens k} {X : BrTensCat k}
    {D : Diagram.{u + 1} 4} (hD : IsSymmetricMonoidal D) (hd : HasDuals D)
    (F : D ⟶ A) (hF : IsBrTensPartMap P S F) (x : (D.obj (1 : ℕ)).Obj)
    (hx : IsEquivalentObj (A.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) x) (P.obj ⟨X, trivial⟩))
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj)
    (hZ : IsEquivalentObj (A.obj (1 : ℕ))
        ((symmMonoidalFun.evalObj (A := framedBord.{u} 3) A
          (ULift.up (PBordFrGamma.point 3))).app (op ⦋0⦌) Z) (P.obj ⟨X, trivial⟩)) :
    ∃ Z' : (symmMonoidalFun (liftGamma.{u + 1} (PBordFrGamma 4 4)) A).Obj,
      BrTensPresentation.HasValuesIn P S Z' ∧
        IsEquivalentObj (A.obj (1 : ℕ))
          ((symmMonoidalFun.evalObj (A := liftGamma.{u + 1} (PBordFrGamma 4 4)) A
            (ULift.up (PBordFrGamma.point 4))).app (op ⦋0⦌) Z') (P.obj ⟨X, trivial⟩) ∧
        PBordFrGamma.IsRestriction Z' Z := by
  obtain ⟨Z', hp, hv⟩ := exists_theory_over hA hD hd F x
  have hpt := isEquivalentObj_of_π₀_mk_eq (hA.2 _) hp hx
  have iff := fun a b ↦ isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) a b
  exact ⟨Z', hasValuesIn_of_isBrTensPartMap hA hF Z' hv, hpt,
    isRestriction_of_evalPoint (by norm_num) hA Z' Z
      ((iff _ _).2 (((iff _ _).1 hpt).trans ((iff _ _).1 hZ).symm))⟩

variable (k) in
/-- The corollary from strict models, the three parts and a property of each strict model, which
plays the part of all theories into it being categorified. -/
theorem exists_framedFieldTheory_of_parts
    (strictTens : ∃ (T : Diagram.{u + 1} 3) (P : TensPresentation k T)
      (e : (T.obj (0 : ℕ)).Obj), IsSymmetricMonoidalComplete T ∧ P.IsStrictAtUnit e)
    (strictBrTens : ∃ (A : Diagram.{u + 1} 4) (P : BrTensPresentation (⊤ : SubBrTens k) A)
      (e : (A.obj (0 : ℕ)).Obj),
        IsSymmetricMonoidalComplete A ∧ BrTensPresentation.IsStrictAtUnitTwo P e)
    (Categorified₂ : ∀ {T : Diagram.{u + 1} 3} {P : TensPresentation k T} {e : (T.obj (0 : ℕ)).Obj},
      P.IsStrictAtUnit e → Prop)
    (Categorified₃ : ∀ {A : Diagram.{u + 1} 4} {P : BrTensPresentation (⊤ : SubBrTens k) A}
      {e : (A.obj (0 : ℕ)).Obj}, BrTensPresentation.IsStrictAtUnitTwo P e → Prop)
    (categorifiedTens : ∀ (T : Diagram.{u + 1} 3) (P : TensPresentation k T)
      (e : (T.obj (0 : ℕ)).Obj), IsSymmetricMonoidalComplete T → ∀ hP : P.IsStrictAtUnit e,
        Categorified₂ hP)
    (categorifiedBrTens : ∀ (A : Diagram.{u + 1} 4)
      (P : BrTensPresentation (⊤ : SubBrTens k) A) (e : (A.obj (0 : ℕ)).Obj),
      IsSymmetricMonoidalComplete A → ∀ hP : BrTensPresentation.IsStrictAtUnitTwo P e,
        Categorified₃ hP)
    (tensPart : ∀ (T : Diagram.{u + 1} 3) (P : TensPresentation k T) (e : (T.obj (0 : ℕ)).Obj),
      IsSymmetricMonoidalComplete T → P.IsStrictAtUnit e →
        ∀ C : TensCat k, IsCpRigid k C.carrier →
          ∃ (D : Diagram.{u + 1} 3) (F : D ⟶ T) (x : (D.obj (1 : ℕ)).Obj),
            IsSymmetricMonoidal (trunc D) ∧ HasDuals (trunc D) ∧ IsTensPartMap P F ∧
              IsEquivalentObj (T.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) x) (P.obj C))
    (rigidPart : ∀ (A : Diagram.{u + 1} 4) (P : BrTensPresentation (⊤ : SubBrTens k) A)
      (e : (A.obj (0 : ℕ)).Obj), IsSymmetricMonoidalComplete A →
      BrTensPresentation.IsStrictAtUnitTwo P e → ∀ S : SubBrTens k, S.IsRigidBrTens →
        ∀ X : BrTensCat k, IsCpRigid k X.carrier →
          ∃ (D : Diagram.{u + 1} 4) (F : D ⟶ A) (x : (D.obj (1 : ℕ)).Obj),
            IsSymmetricMonoidal (trunc D) ∧ HasDuals (trunc D) ∧ IsBrTensPartMap P S F ∧
              IsEquivalentObj (A.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) x) (P.obj ⟨X, trivial⟩))
    (brFusPart : ∀ (A : Diagram.{u + 1} 4) (P : BrTensPresentation (⊤ : SubBrTens k) A)
      (e : (A.obj (0 : ℕ)).Obj), IsSymmetricMonoidalComplete A →
      BrTensPresentation.IsStrictAtUnitTwo P e → CharZero k →
        ∀ S' : SubBrTens k, S'.IsBrFus → ∀ X : BrTensCat k, S'.obj X →
          ∃ (D : Diagram.{u + 1} 4) (F : D ⟶ A) (x : (D.obj (1 : ℕ)).Obj),
            IsSymmetricMonoidal D ∧ HasDuals D ∧ IsBrTensPartMap P S' F ∧
              IsEquivalentObj (A.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) x) (P.obj ⟨X, trivial⟩)) :
    let U : NUpleSimplicialSpace.{0} 4 ⥤ NUpleSimplicialSpace.{u + 1} 4 :=
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}
    let B : ∀ n : ℕ, SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1) := fun n =>
      (PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
        NUpleSimplicialSpace.extensionFunctor n
    let B₄ : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4 := PBordFrGamma 4 4 ⋙ U
    ((∃ (T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3) (P : TensPresentation k T)
          (e : (T.obj (0 : ℕ)).Obj), IsSymmetricMonoidalComplete T ∧ P.IsStrictAtUnit e) ∧
        ∀ (T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3) (P : TensPresentation k T)
          (e : (T.obj (0 : ℕ)).Obj), IsSymmetricMonoidalComplete T →
          ∀ hP : P.IsStrictAtUnit e, (∀ C : TensCat k, IsCpRigid k C.carrier →
            ∃ Z : (symmMonoidalFun (B 2) T).Obj, P.HasRigidValues Z ∧
              IsEquivalentObj (T.obj (1 : ℕ))
                ((symmMonoidalFun.evalObj T (ULift.up (PBordFrGamma.point 2))).app (op ⦋0⦌) Z)
                (P.obj C)) ∧
          Categorified₂ hP) ∧
      (∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4)
          (P : BrTensPresentation (⊤ : SubBrTens k) A) (e : (A.obj (0 : ℕ)).Obj),
          IsSymmetricMonoidalComplete A ∧ BrTensPresentation.IsStrictAtUnitTwo P e) ∧
      (∃ S : SubBrTens k, S.IsRigidBrTens) ∧
      ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4)
        (P : BrTensPresentation (⊤ : SubBrTens k) A) (e : (A.obj (0 : ℕ)).Obj),
        IsSymmetricMonoidalComplete A → ∀ hP : BrTensPresentation.IsStrictAtUnitTwo P e,
        Categorified₃ hP ∧
        (∀ S : SubBrTens k, S.IsRigidBrTens →
          ∀ X : BrTensCat k, IsCpRigid k X.carrier →
            ∃ Z : (symmMonoidalFun (B 3) A).Obj, BrTensPresentation.HasValuesIn P S Z ∧
              IsEquivalentObj (A.obj (1 : ℕ))
                ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 3))).app (op ⦋0⦌) Z)
                (P.obj ⟨X, trivial⟩)) ∧
        (CharZero k →
          (∃ S' : SubBrTens k, S'.IsBrFus) ∧
          ∀ S' : SubBrTens k, S'.IsBrFus → ∀ S : SubBrTens k, S.IsRigidBrTens →
          ∀ X : BrTensCat k, S'.obj X →
            (∃ Z : (symmMonoidalFun (B 3) A).Obj, BrTensPresentation.HasValuesIn P S Z ∧
              IsEquivalentObj (A.obj (1 : ℕ))
                ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 3))).app (op ⦋0⦌) Z)
                (P.obj ⟨X, trivial⟩)) ∧
            ∀ Z : (symmMonoidalFun (B 3) A).Obj, BrTensPresentation.HasValuesIn P S Z →
              IsEquivalentObj (A.obj (1 : ℕ))
                ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 3))).app (op ⦋0⦌) Z)
                (P.obj ⟨X, trivial⟩) →
              ∃ Z' : (symmMonoidalFun B₄ A).Obj, BrTensPresentation.HasValuesIn P S' Z' ∧
                IsEquivalentObj (A.obj (1 : ℕ))
                  ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 4))).app (op ⦋0⦌) Z')
                  (P.obj ⟨X, trivial⟩) ∧
                PBordFrGamma.IsRestriction Z' Z) := by
  intro U B B₄
  refine ⟨⟨strictTens, fun T P e hT hP =>
      ⟨fun C hC => ?_, categorifiedTens T P e hT hP⟩⟩, strictBrTens,
    ⟨_, PrTensorLemmas.isRigidBrTens_rigidBrTens k⟩, fun A P e hA hP => ?_⟩
  · obtain ⟨D, F, x, hD, hd, hF, hx⟩ := tensPart T P e hT hP C hC
    obtain ⟨Z, hZ, hpt⟩ := exists_theory_tens hT hD hd F hF x hx
    exact ⟨Z, hZ, hpt⟩
  have h3 : ∀ S : SubBrTens k, S.IsRigidBrTens → ∀ X : BrTensCat k, IsCpRigid k X.carrier →
      ∃ Z : (symmMonoidalFun (B 3) A).Obj, BrTensPresentation.HasValuesIn P S Z ∧
        IsEquivalentObj (A.obj (1 : ℕ))
          ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point 3))).app (op ⦋0⦌) Z)
          (P.obj ⟨X, trivial⟩) := fun S hS X hX => by
    obtain ⟨D, F, x, hD, hd, hF, hx⟩ := rigidPart A P e hA hP S hS X hX
    obtain ⟨Z, hZ, hpt⟩ := exists_theory_brTens hA hD hd F hF x hx
    exact ⟨Z, hZ, hpt⟩
  refine ⟨categorifiedBrTens A P e hA hP, h3, fun h0 => ⟨(have := h0; Closure.exists_isBrFus k),
    fun S' hS' S hS X hX => ⟨h3 S hS X ((hS.1 X).1 (obj_of_isBrFus hS hS' hX)),
      fun Z _ hZ => ?_⟩⟩⟩
  obtain ⟨D, F, x, hD, hd, hF, hx⟩ := brFusPart A P e hA hP h0 S' hS' X hX
  exact exists_extension_brFus hA hD hd F hF x hx Z hZ

end BraidedDualizability.FFT
