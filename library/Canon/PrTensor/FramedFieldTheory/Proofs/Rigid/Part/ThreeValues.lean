/-
Values of 3-cells over good arrows between pointed arrows.
-/
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.DualsPart
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedEnds
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Closed
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.ThreeCellValues

/-!
# Values of 3-cells over `RigidBrTens`

Let a space over a space of arrows of a presented space have a pointing of each of its objects
such that all its arrows are good for these. Then each of its cells between such arrows lies,
among all 3-cells, in the component of a 3-morphism of `RigidBrTens`: every functor between
2-morphisms of it is one.

* `BraidedDualizability.RigidField.exists_three_of_pointed_map`: the values.
* `BraidedDualizability.RigidField.exists_three_of_repointed`: those of a space over a change of
  objects with such pointings over each space of arrows between new objects.
* `BraidedDualizability.RigidField.exists_three_rigidPart`: those of a part over the pointed
  space, up to equivalence.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismGeneral.Algebras
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} [∀ x y, (C₀.hom x y).EssSurj]
  {x y : (A.obj (1 : ℕ)).Obj} {q : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj x}
  {r : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj y}

omit [∀ x y, (C₀.hom x y).EssSurj] in
/-- Every functor between 2-morphisms of `RigidBrTens` is one of its 3-morphisms. -/
theorem three_of_isRigidBrTens (hR : R.IsRigidBrTens) {X Y : (⊤ : SubBrTens k).Obj}
    {C D : (⊤ : SubBrTens k).One X Y} {M N : (⊤ : SubBrTens k).Two C D}
    (hX : R.obj X.1) (hY : R.obj Y.1) (hC : R.one C.1) (hD : R.one D.1) (hM : R.two M.1)
    (hN : R.two N.1) (f : (⊤ : SubBrTens k).Three M N) : R.three f.1 := by
  obtain ⟨X, _⟩ := X
  obtain ⟨Y, _⟩ := Y
  obtain ⟨C, _⟩ := C
  obtain ⟨D, _⟩ := D
  obtain ⟨M, _⟩ := M
  obtain ⟨N, _⟩ := N
  exact hR.2.2.2 (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (C := ⟨C, hC⟩) (D := ⟨D, hD⟩)
    (M := ⟨M, hM⟩) (N := ⟨N, hN⟩) f.1

/-- A property of the arrows of a map holds of the faces of its images. -/
theorem faceClass_homSpaceMap {n : ℕ} {Y Z : NUpleSimplicialSpace.{v} (n + 1)} (F : Y ⟶ Z)
    (a b : Y.Obj) {P : (hoCat.mk (objMap F a) ⟶ hoCat.mk (objMap F b)) → Prop}
    {K : (Fin n → SimplexCategory)ᵒᵖ} (ζ : ((Y.homSpace a b).obj K) _⦋0⦌)
    (φ : K ⟶ op (zeroIndex n)) (h : ∀ d, P (hoCat.homMk (objMap (homSpaceMap F a b) d))) :
    P (FFT.faceClass Z φ (((homSpaceMap F a b).app K).app (op ⦋0⦌) ζ)) := by
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((homSpaceMap F a b).naturality φ) (op ⦋0⦌)) ζ
  exact Eq.mp (congrArg (fun t => P (hoCat.homMk t)) e) (h _)

variable {W : NUpleSimplicialSpace.{v} 3} (F : W ⟶ (A.obj (1 : ℕ)).homSpace x y)
  (pointing : ∀ a : W.Obj, r ⟶ q ≫ (C₀.hom x y).obj (hoCat.mk (objMap F a)))

/-- **Values of cells over good arrows between pointed arrows.** -/
theorem exists_three_of_pointed_map (hR : R.IsRigidBrTens) (hC : Closed P C₀ R)
    (hq : IsPoint P C₀ R q) (hW : IsNFoldSegal W)
    (hgood : ∀ (a b : W.Obj) (d : (W.homSpace a b).Obj), IsGood P C₀ R (pointing a) (pointing b)
      (q ◁ (C₀.hom x y).map (hoCat.homMk (objMap (homSpaceMap F a b) d))))
    (ω : ((W.curry _⦋1⦌).obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (M N : (⊤ : SubBrTens k).Two C C') (f : (⊤ : SubBrTens k).Three M N), R.three f.1 ∧
      SSet.π₀.mk (objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
          (P.three f)) =
        SSet.π₀.mk (((homSpaceArrow (A.obj (1 : ℕ)) x y).app
          (op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))))).app (op ⦋0⦌)
          ((F.app (op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))))).app
            (op ⦋0⦌) ω)) := by
  obtain ⟨a, b, ζ, hζ⟩ := exists_homSpace_lift_of_isNFoldSegal hW _ ω
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))
  obtain ⟨X, Y, C, C', M, N, f, hX, hY, hC₁, hC₂, hM, hN, e⟩ := hC.exists_value_three hq
    (σ := pointing a) (σ' := pointing b) (((homSpaceMap F a b).app K).app (op ⦋0⦌) ζ) fun j =>
      faceClass_homSpaceMap F a b
        (P := fun c => IsGood P C₀ R (pointing a) (pointing b) (q ◁ (C₀.hom x y).map c)) ζ
        (FFT.endHom 1 j).op (hgood a b)
  refine ⟨X, Y, C, C', M, N, f, three_of_isRigidBrTens hR hX hY hC₁ hC₂ hM hN f, e.trans ?_⟩
  refine congrArg SSet.π₀.mk ?_
  show ((homSpaceArrow (A.obj (1 : ℕ)) x y).app _).app (op ⦋0⦌)
      (((homSpaceArrow ((A.obj (1 : ℕ)).homSpace x y) _ _).app K).app (op ⦋0⦌)
        (((homSpaceMap F a b).app K).app (op ⦋0⦌) ζ)) = _
  refine congrArg _ ?_
  rw [← hζ]
  exact congrArg (fun t => (t.app K).app (op ⦋0⦌) ζ) (homSpaceMapOfEq_comp_fst F rfl rfl)

section Repointed

variable {Q : SegalGamma ⥤ SSet.{v}} (γ : Q ⟶ A ⋙ objectSpace (2 + 1))
  {D : NUpleSimplicialSpace.{v} 4} (G : D ⟶ (repointed (n := 2 + 1) A γ).obj (1 : ℕ))
  (Φ : ∀ q : Fin 2 → (Q.obj (1 : ℕ)) _⦋0⦌,
    (A.obj (1 : ℕ)).homSpace (markedEnd γ (1 : ℕ) (q 0)) (markedEnd γ (1 : ℕ) (q 1)) ⟶
      ((repointed (n := 2 + 1) A γ).obj (1 : ℕ)).curry (n := 3) _⦋1⦌)

/-- The cells of `D` over the arrows between two new objects. -/
abbrev arrowFibre (q : Fin 2 → (Q.obj (1 : ℕ)) _⦋0⦌) : NUpleSimplicialSpace.{v} 3 :=
  hoPullbackFunctor (Φ q) ((curryMap G).app (op ⦋1⦌))

/-- The arrow under a cell of `D` over it. -/
abbrev arrowFibreFst (q : Fin 2 → (Q.obj (1 : ℕ)) _⦋0⦌) :
    arrowFibre γ G Φ q ⟶
      (A.obj (1 : ℕ)).homSpace (markedEnd γ (1 : ℕ) (q 0)) (markedEnd γ (1 : ℕ) (q 1)) :=
  hoPullbackFunctor.fst (Φ q) ((curryMap G).app (op ⦋1⦌))

/-- **Values of 3-cells over a change of objects.** -/
theorem exists_three_of_repointed (hR : R.IsRigidBrTens) (hC : Closed P C₀ R)
    (hB : IsNFoldSegal ((repointed (n := 2 + 1) A γ).obj (1 : ℕ))) (hD : IsNFoldSegal D)
    (hΦ : ∀ q K, (Φ q).app K = repointedArrow γ (1 : ℕ) q K)
    (hgood : ∀ q : Fin 2 → (Q.obj (1 : ℕ)) _⦋0⦌,
      ∃ (p : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj (markedEnd γ (1 : ℕ) (q 0)))
        (p' : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj (markedEnd γ (1 : ℕ) (q 1)))
        (pointing : ∀ a : (arrowFibre γ G Φ q).Obj, p' ⟶ p ≫ (C₀.hom _ _).obj (hoCat.mk
          (objMap (arrowFibreFst γ G Φ q) a))),
        IsPoint P C₀ R p ∧ ∀ a b (d : ((arrowFibre γ G Φ q).homSpace a b).Obj),
          IsGood P C₀ R (pointing a) (pointing b) (p ◁ (C₀.hom _ _).map (hoCat.homMk
            (objMap (homSpaceMap (arrowFibreFst γ G Φ q) a b) d))))
    (z : (D.obj (op ((consFunctor 3).obj (⦋1⦌, cubeTail)))) _⦋0⦌) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (M N : (⊤ : SubBrTens k).Two C C') (f : (⊤ : SubBrTens k).Three M N), R.three f.1 ∧
      SSet.π₀.mk (objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
          (P.three f)) =
        SSet.π₀.mk (((G ≫ (repointedι (n := 2 + 1) A γ).app (1 : ℕ)).app
          (op ((consFunctor 3).obj (⦋1⦌, cubeTail)))).app (op ⦋0⦌) z) := by
  let w := (G.app (op ((consFunctor 3).obj (⦋1⦌, cubeTail)))).app (op ⦋0⦌) z
  let q := fun v : Fin 2 => (hoPullback.snd _ _ ≫ vertexPower.π (op ⦋1⦌) (Q.obj (1 : ℕ)) v).app
    (op ⦋0⦌) (show (hoPullback (vertexLegAt A (1 : ℕ) (op ⦋1⦌) (op cubeTail))
      ((vertexPower.obj (op ⦋1⦌)).map (markAt A γ (1 : ℕ) (op cubeTail)))) _⦋0⦌ from w)
  obtain ⟨r₀, hr⟩ := exists_repointedArrow_eq γ (1 : ℕ) q (op cubeTail) w fun _ => rfl
  obtain ⟨p, p', pointing, hp, hgood⟩ := hgood q
  have : SSet.KanComplex ((((repointed (n := 2 + 1) A γ).obj (1 : ℕ)).curry (n := 3) _⦋1⦌).obj
      (op cubeTail)) :=
    hB.1.kanComplex_obj 0 _
  obtain ⟨ω, hω⟩ := exists_hoPullback_point ((Φ q).app (op cubeTail))
    (((curryMap G).app (op ⦋1⦌)).app (op cubeTail)) (a := r₀) (b := z) (by
      rw [hΦ]
      exact congrArg SSet.π₀.mk hr)
  obtain ⟨X, Y, C, C', M, N, f, hf, e⟩ := exists_three_of_pointed_map
    (arrowFibreFst γ G Φ q) pointing hR hC hp
    (isNFoldSegal_hoPullbackFunctor _ _ (P.complete.1.homSpace _ _) (hB.curry_obj ⦋1⦌)
      (hD.curry_obj ⦋1⦌)) hgood ω
  refine ⟨X, Y, C, C', M, N, f, hf, e.trans (congrArg SSet.π₀.mk ?_)⟩
  refine (congrArg _ hω).trans ?_
  refine (repointedι_repointedArrow γ (1 : ℕ) q (op cubeTail) r₀).symm.trans ?_
  exact congrArg _ hr

end Repointed


section Part

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {S : SubBrTens k}

/-- **The 3-cells of a part over `RigidBrTens`.** -/
theorem exists_three_rigidPart (hS : S.IsRigidBrTens)
    (hB : IsSymmetricMonoidal (pointed P hP S)) {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (hD : IsSymmetricMonoidal D) (F : D ⟶ pointed P hP S)
    (Φ : ∀ q : Fin 2 → ((pointSpace P hP S).obj (1 : ℕ)) _⦋0⦌,
      (A.obj (1 : ℕ)).homSpace (markedEnd (pointSpaceTarget P hP S) (1 : ℕ) (q 0))
          (markedEnd (pointSpaceTarget P hP S) (1 : ℕ) (q 1)) ⟶
        ((pointed P hP S).obj (1 : ℕ)).curry _⦋1⦌)
    (hΦ : ∀ q K, (Φ q).app K = repointedArrow (pointSpaceTarget P hP S) (1 : ℕ) q K)
    (hgood : ∀ q : Fin 2 → ((pointSpace P hP S).obj (1 : ℕ)) _⦋0⦌,
      ∃ (p : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
          markedObj P.complete (markedEnd (pointSpaceTarget P hP S) (1 : ℕ) (q 0)))
        (p' : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
          markedObj P.complete (markedEnd (pointSpaceTarget P hP S) (1 : ℕ) (q 1)))
        (pointing : ∀ a : (arrowFibre (pointSpaceTarget P hP S)
            (F.app (1 : ℕ)) Φ q).Obj,
          p' ⟶ p ≫ (markedHom P.complete _ _).obj (hoCat.mk (objMap (arrowFibreFst
            (pointSpaceTarget P hP S) (F.app (1 : ℕ)) Φ q) a))),
        IsPoint P (markedComparison P.complete) S p ∧
          ∀ a b (d : ((arrowFibre (pointSpaceTarget P hP S)
              (F.app (1 : ℕ)) Φ q).homSpace a b).Obj),
            IsGood P (markedComparison P.complete) S (pointing a) (pointing b)
              (p ◁ (markedHom P.complete _ _).map (hoCat.homMk (objMap (homSpaceMap
                (arrowFibreFst (pointSpaceTarget P hP S)
                  (F.app (1 : ℕ)) Φ q) a b) d))))
    (b : ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (D.obj (1 : ℕ))).Obj) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (M N : (⊤ : SubBrTens k).Two C C') (f : (⊤ : SubBrTens k).Three M N), S.three f.1 ∧
      IsEquivalentObj _ (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
          ((F ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP S)).app (1 : ℕ))) b) (objMap
        (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) (P.three f)) := by
  have c₃ := BrTensModel.isCompleteNFoldSegal_arrows (BrTensModel.isCompleteNFoldSegal_arrows
    (BrTensModel.isCompleteNFoldSegal_arrows P.complete ⦋1⦌) ⦋1⦌) ⦋1⦌
  have hC₀ : ∀ x y, ((markedComparison P.complete).hom x y).EssSurj :=
    fun x y => essSurj_markedHom P.complete x y
  obtain ⟨X, Y, C, C', M, N, f, hf, h⟩ :=
    exists_three_of_repointed (C₀ := markedComparison P.complete) (pointSpaceTarget P hP S)
      (F.app (1 : ℕ)) Φ hS (closed_of_isRigidBrTens hC₀ hS)
      (hB.1 _) (hD.1 _) hΦ hgood b
  exact ⟨X, Y, C, C', M, N, f, hf,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal c₃ _ _).2 h.symm⟩

end Part

end BraidedDualizability.RigidField

end
