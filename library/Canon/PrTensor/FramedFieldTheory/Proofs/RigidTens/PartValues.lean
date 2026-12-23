/-
The part on good cells is a part of a presented Tens.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Assembly.Parts
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.Part

/-!
# The values of the part on good cells

When framed points are points of cp-rigid labels and good morphisms those of labels with enough
compact projectives, the part on good 1-cells is a part of the presented Tens in the sense of
`BraidedDualizability.FFT.IsTensPartMap`.

* `BraidedDualizability.FramedPointing.Pointings.isTensPartMap_part`
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.HoPoint PrTensor
  CobordismLow.DualLink
open HigherCat.NUpleSimplicialSpace (objMap)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

namespace BraidedDualizability.FramedPointing

open TensBridge SegalDiagram
open Pointings (cellShape)

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}

/-- The index of objects is that of the first direction at `⦋0⦌`. -/
theorem objectShape_eq :
    (sliceFunctor 0 (zeroIndex 3)).obj ⦋0⦌ = zeroIndex 3 := by
  rw [sliceFunctor_zero_zeroIndex]
  exact funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- The index of arrows is that of the first direction at `⦋1⦌`. -/
theorem arrowShape_eq :
    cellShape 2 = (consFunctor 2).obj (⦋1⦌, zeroIndex 2) := by
  rw [cellShape, sliceFunctor_zero_zeroIndex]
  rfl

/-- An object, in the first direction. -/
abbrev lineObj {X : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (b : (X.obj (1 : ℕ)).Obj) :
    ((line X (1 : ℕ)) _⦋0⦌) _⦋0⦌ :=
  ((X.obj (1 : ℕ)).map (eqToHom objectShape_eq).op).app (op ⦋0⦌) b

/-- An arrow, in the first direction. -/
abbrev lineArrow {X : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (b : ((arrowsFunctor 2).obj (X.obj (1 : ℕ))).Obj) :
    ((line X (1 : ℕ)) _⦋1⦌) _⦋0⦌ :=
  ((X.obj (1 : ℕ)).map (eqToHom arrowShape_eq).op).app (op ⦋0⦌) b

/-- The functor of an identity does not change arrows. -/
theorem arrow_gammaPr_id (hT : IsSymmetricMonoidal T) {m : ℕ}
    {S S' : gammaLevel (hoPointsDiagram hT) m} (f : S ⟶ S') :
    arrow ((gammaPr (hoPointsDiagram hT) (𝟙 _ : @Quiver.Hom SegalGamma _ m m)).map f) =
      arrow f := by
  have key : ∀ (G : gammaLevel (hoPointsDiagram hT) m ⥤ gammaLevel (hoPointsDiagram hT) m),
      G = 𝟭 _ → arrow (G.map f) = arrow f := fun G h => by subst h; rfl
  exact key _ (congrArg Cat.Hom.toFunctor ((hoPointsDiagram hT).map_id _))

variable {k : Type u} [Field k] {hT : IsSymmetricMonoidal T}
  {L : @LabelData k _ (gammaLevel (hoPointsDiagram hT) 1) _
    (segalDiagram_hoPointsDiagram hT).monoidalCategory}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {π : C ⟶ T}
  {E : gammaLevel (hoPointsDiagram hT) 0} [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)]

namespace Pointings

/-- **Values of the part.** -/
theorem isTensPartMap_part (ϖ : Pointings hT L π E) (P : TensPresentation k T)
    (framedValues : letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
      ∀ (b : (T.obj (1 : ℕ)).Obj) (p : 𝟙_ (gammaLevel (hoPointsDiagram hT) 1) ⟶ ⟨lineObj b⟩),
        L.IsFramed p →
        ∃ C : TensCat k, IsCpRigid k C.carrier ∧ IsEquivalentObj _ b (P.obj C))
    (goodValues : letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
      ∀ (b : ((arrowsFunctor 2).obj (T.obj (1 : ℕ))).Obj) (S S' : gammaLevel (hoPointsDiagram hT) 1)
        (p : 𝟙_ (gammaLevel (hoPointsDiagram hT) 1) ⟶ S)
        (q : 𝟙_ (gammaLevel (hoPointsDiagram hT) 1) ⟶ S') (f : S ⟶ S'),
        arrow f = HoArrow.ofEdge (lineArrow b) → L.IsGood p q f →
        ∃ (C D' : TensCat k) (M : BimodCatB C D'), IsCpRigid k C.carrier ∧
          IsCpRigid k D'.carrier ∧ HasEnoughCompactProjectives k M.carrier ∧
          IsEquivalentObj _ b (objMap (homSpaceArrow (T.obj (1 : ℕ)) _ _) (P.one M)))
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (ι : D ⟶ C)
    (hι : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) → z ∈ ϖ.goodPart m K) :
    FFT.IsTensPartMap P (ι ≫ π) := by
  let := (segalDiagram_hoPointsDiagram hT).monoidalCategory
  refine ⟨fun b => ?_, fun b => ?_⟩
  · obtain ⟨a⟩ := ϖ.framed (lineObj (objMap (ι.app (1 : ℕ)) b)) (𝟙 _)
    have e : (gammaPr (hoPointsDiagram hT) (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ))).obj
        (below hT π (lineObj (objMap (ι.app (1 : ℕ)) b))) =
          ⟨lineObj (objMap ((ι ≫ π).app (1 : ℕ)) b)⟩ := by
      refine (Functor.congr_obj
        (congrArg Cat.Hom.toFunctor ((hoPointsDiagram hT).map_id _)) _).trans
          (congrArg HoPoint.mk ?_)
      exact congrArg (fun f => f.app (op ⦋0⦌) (objMap (ι.app (1 : ℕ)) b))
        ((π.app (1 : ℕ)).naturality (eqToHom objectShape_eq).op)
    exact framedValues _ _ ⟨a.map (eqToIso e)⟩
  · let z := ((ι.app (1 : ℕ)).app (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))).app (op ⦋0⦌) b
    have hz : ϖ.IsGoodCell (m := 1) (lineArrow z) := hι _ _ z ⟨b, rfl⟩ _
    have hnat := congrArg (fun f => f.app (op ⦋0⦌) z)
      ((π.app (1 : ℕ)).naturality (eqToHom arrowShape_eq).op)
    have hedge : arrow (cellHom (hT := hT) π (lineArrow z)) = HoArrow.ofEdge
        (lineArrow (objMap ((arrowsFunctor 2).map ((ι ≫ π).app (1 : ℕ))) b)) :=
      (arrow_edgeHom _ _ _).trans (congrArg HoArrow.ofEdge hnat)
    exact goodValues (objMap ((arrowsFunctor 2).map ((ι ≫ π).app (1 : ℕ))) b) _ _ _ _ _
      ((arrow_gammaPr_id hT _).trans hedge) (hz (𝟙 _))

end Pointings

end BraidedDualizability.FramedPointing

end
