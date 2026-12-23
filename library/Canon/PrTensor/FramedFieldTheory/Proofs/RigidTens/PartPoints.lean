/-
The part on good cells has a point at every cp-rigid tensor category.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.CellValues

/-!
# Objects of the part on good cells

As degenerate cells are good, every object is in the part on good 1-cells. If framed points lift
to objects, every cp-rigid tensor category is the value of an object of the part.

* `BraidedDualizability.FramedPointing.Pointings.mem_goodPart_obj`
* `BraidedDualizability.FramedPointing.Pointings.exists_isTensPartMap`: a part over a presented
  Tens with all cp-rigid tensor categories among its objects.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.HoPoint PrTensor
  CobordismLow.DualLink
open HigherCat.NUpleSimplicialSpace (objMap)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

namespace BraidedDualizability.FramedPointing

open TensBridge SegalDiagram

variable {k : Type u} [Field k] {T : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}

namespace Pointings

section Degenerate

variable {hT : IsSymmetricMonoidal T}
  {L : @LabelData k _ (gammaLevel (hoPointsDiagram hT) 1) _
    (segalDiagram_hoPointsDiagram hT).monoidalCategory}
  {π : C ⟶ T} {E : gammaLevel (hoPointsDiagram hT) 0}
  [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)] (ϖ : Pointings hT L π E) {m : ℕ}

/-- Every object is in the part on good cells. -/
theorem mem_goodPart_obj (z : ((C.obj m).obj (op (zeroIndex 3))) _⦋0⦌) :
    z ∈ ϖ.goodPart m (op (zeroIndex 3)) := fun v => by
  obtain rfl : v = (sliceFunctor 0 (zeroIndex 3)).map (SimplexCategory.σ (0 : Fin 1)) ≫
      eqToHom objectShape_eq := hom_zeroIndex_ext _ _
  rw [op_comp, Functor.map_comp]
  exact ϖ.isGoodCell_σ _

end Degenerate

variable (P : TensPresentation k T)
  (L : @LabelData k _ (gammaLevel (hoPointsDiagram P.monoidal.1) 1) _
    (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory)
  {π : C ⟶ T} {E : gammaLevel (hoPointsDiagram P.monoidal.1) 0}
  [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)] (ϖ : Pointings P.monoidal.1 L π E)

/-- **The part of a presented Tens.** When framed points lift to objects, the part on good cells
has an object at every cp-rigid tensor category. -/
theorem exists_isTensPartMap
    (hobj : letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
      ∀ X, L.obj X = TensBridge.label P X)
    (framedValues : letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
      ∀ (b : (T.obj (1 : ℕ)).Obj)
        (p : 𝟙_ (gammaLevel (hoPointsDiagram P.monoidal.1) 1) ⟶ ⟨lineObj b⟩), L.IsFramed p →
        ∃ C : TensCat k, IsCpRigid k C.carrier ∧ IsEquivalentObj _ b (P.obj C))
    (goodValues : letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
      ∀ (b : ((arrowsFunctor 2).obj (T.obj (1 : ℕ))).Obj)
        (S S' : gammaLevel (hoPointsDiagram P.monoidal.1) 1)
        (p : 𝟙_ (gammaLevel (hoPointsDiagram P.monoidal.1) 1) ⟶ S)
        (q : 𝟙_ (gammaLevel (hoPointsDiagram P.monoidal.1) 1) ⟶ S') (f : S ⟶ S'),
        arrow f = HoArrow.ofEdge (lineArrow b) → L.IsGood p q f →
        ∃ (C D' : TensCat k) (M : BimodCatB C D'), IsCpRigid k C.carrier ∧
          IsCpRigid k D'.carrier ∧ HasEnoughCompactProjectives k M.carrier ∧
          IsEquivalentObj _ b (objMap (homSpaceArrow (T.obj (1 : ℕ)) _ _) (P.one M)))
    (lifts : letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
      ∀ X : TensCat k, IsCpRigid k X.carrier →
        ∃ a : ((line C (1 : ℕ)) _⦋0⦌) _⦋0⦌, Nonempty (below P.monoidal.1 π a ≅ L.obj X))
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (ι : D ⟶ C)
    (hι : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ z ∈ ϖ.goodPart m K) :
    FFT.IsTensPartMap P (ι ≫ π) ∧ ∀ X : TensCat k, IsCpRigid k X.carrier →
      ∃ x : (D.obj (1 : ℕ)).Obj,
        IsEquivalentObj (T.obj (1 : ℕ)) (objMap ((ι ≫ π).app (1 : ℕ)) x) (P.obj X) := by
  refine ⟨ϖ.isTensPartMap_part P framedValues goodValues ι fun m K z hz => (hι m K z).1 hz,
    fun X hX => ?_⟩
  obtain ⟨a, ⟨i⟩⟩ := lifts X hX
  let b : (C.obj (1 : ℕ)).Obj :=
    ((C.obj (1 : ℕ)).map (eqToHom objectShape_eq.symm).op).app (op ⦋0⦌) a
  obtain ⟨x, hx⟩ := (hι _ _ b).2 (ϖ.mem_goodPart_obj b)
  refine ⟨x, RigidTensField.isEquivalentObj_of_iso_label P
    (eqToIso (congrArg HoPoint.mk ?_) ≪≫ i ≪≫ eqToIso (hobj X))⟩
  have hb : lineObj b = a := by
    refine (congrArg (fun g => g.app (op ⦋0⦌) a) ((C.obj (1 : ℕ)).map_comp
      (eqToHom objectShape_eq.symm).op (eqToHom objectShape_eq).op).symm).trans ?_
    rw [← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  refine Eq.trans ?_ (congrArg (((lineMap π (1 : ℕ)).app (op ⦋0⦌)).app (op ⦋0⦌)) hb)
  refine (congrArg (fun y => lineObj ((π.app (1 : ℕ)).app _ |>.app (op ⦋0⦌) y)) hx).trans ?_
  exact (congrArg (fun f => f.app (op ⦋0⦌) b)
    ((π.app (1 : ℕ)).naturality (eqToHom objectShape_eq).op)).symm

end Pointings

end BraidedDualizability.FramedPointing

end
