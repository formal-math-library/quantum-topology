/-
Frames of the points of objects over a pointed presented space.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.ObjectPoints
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Objects
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PointProducts
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PartObjects

/-!
# Frames of objects

A frame of the vertex of an object gives an isomorphism from the label of its object to the image
of the object, and it carries the labelled point to the point. Conversely every such isomorphism
comes from a frame, and frames move along paths of vertices.

* `BraidedDualizability.RigidField.objectFrameIso`, `comp_objectFrameIso`: the isomorphism of
  a frame.
* `BraidedDualizability.RigidField.exists_frame_of_objectPoint_eq`: every one comes from a frame.
* `BraidedDualizability.RigidField.exists_framed_vertex`: labelled points are framed.
* `BraidedDualizability.RigidField.exists_frame_of_π₀_eq`: frames move along paths.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  PrTensor
open CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.FramedPointing (line hoPointsMap)
open scoped Bicategory

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {e : (A.obj (0 : ℕ)).Obj}
  (hP : BrTensPresentation.IsStrictAtUnitTwo P e) {R : SubBrTens k}

/-- An object of the sub-4-category as a labelled object. -/
abbrev labelIndex (X : R.Obj) : (oneLabels P).Bicat (markedComparison P.complete) :=
  ⟨⟨X.1, trivial⟩⟩

/-- The labelled point, on points. -/
abbrev labelPoint (X : R.Obj) :
    Objects.objLabel P ⟨BrTensCat.vect k, trivial⟩ ⟶ Objects.objLabel P ⟨X.1, trivial⟩ :=
  Objects.arrLabel P ((oneLabels P).label (markedComparison P.complete)
    (pointLabel P (markedComparison P.complete) (labelIndex P X)))

/-- The unit as the label of the vector spaces. -/
def unitLabel : (segalDiagram_hoPointsDiagram P.monoidal.1).unitObj ≅
    Objects.objLabel P ⟨BrTensCat.vect k, trivial⟩ :=
  FramedPointing.Pointings.unitOne (unitPoint P e) ≪≫ eqToIso (zeroImage_unitPoint P 1) ≪≫
    eqToIso (congrArg (fun x => (hoPointsFunctor P.monoidal 1).obj (hoCat.mk x)) hP.1.symm)

variable {P hP} {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (hD : IsSymmetricMonoidal D)
  (ι : D ⟶ pointed P hP R) (b : ((line D (1 : ℕ)) _⦋0⦌) _⦋0⦌)

/-- The point of an object at `⟨1⟩`, out of the unit. -/
abbrev pointOf : (segalDiagram_hoPointsDiagram P.monoidal.1).unitObj ⟶
    (gammaFunctor (hoPointsMap hD P.monoidal.1 (ι ≫
        repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)))
      1).obj ⟨b⟩ :=
  (FramedPointing.Pointings.unitOne (unitPoint P e)).hom ≫ objectPoint hD ι b

variable {X : R.Obj}

/-- The isomorphism of an equivalence from a labelled object to the target of the vertex. -/
def objectFrameIso
    (v : Bicategory.Equivalence (labelObj P (markedComparison P.complete) (labelIndex P X))
    (⟨pointEnd (objectVertex ι b)⟩ : levelHomotopyBicat P.complete.1.1)) :
    Objects.objLabel P ⟨X.1, trivial⟩ ≅
      (gammaFunctor (hoPointsMap hD P.monoidal.1 (ι ≫
          repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)))
        1).obj ⟨b⟩ :=
  (hoPointsFunctor P.monoidal 1).mapIso
      (markedClassIso (P.monoidal.2 (1 : ℕ)) rfl (markedObj_objectEnd ι b) v) ≪≫
    (objectPath hD ι b).symm

omit hD in
/-- The class of a labelled 1-morphism followed by another is the composite of the classes. -/
theorem markedClass_label_comp {i i' : (oneLabels P).Bicat (markedComparison P.complete)}
    {y : levelHomotopyBicat P.complete.1.1} {c : (A.obj (1 : ℕ)).Obj} (l : i ⟶ i')
    (v : labelObj P (markedComparison P.complete) i' ⟶ y)
    (hy : markedObj (P.monoidal.2 (1 : ℕ)) c = y) :
    markedClass (P.monoidal.2 (1 : ℕ)) rfl hy (labelHom P (markedComparison P.complete) l ≫ v) =
      hoCat.homMk (P.one ((oneLabels P).label (markedComparison P.complete) l)) ≫
        markedClass (P.monoidal.2 (1 : ℕ)) rfl hy v :=
  (markedClass_comp (P.monoidal.2 (1 : ℕ)) rfl rfl hy _ _).trans
    (congrArg (· ≫ _) (markedClass_eq_homMk (P.monoidal.2 (1 : ℕ)) rfl rfl rfl (Iso.refl _)))

/-- The point of an object through a morphism of labels. -/
theorem pointOf_eq {j : Objects.objLabel P ⟨X.1, trivial⟩ ⟶
      (gammaFunctor (hoPointsMap hD P.monoidal.1 (ι ≫
          repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)))
        1).obj ⟨b⟩} :
    pointOf hD ι b = (unitLabel P hP).hom ≫ labelPoint P X ≫ j ↔
      (hoPointsFunctor P.monoidal 1).map (markedClass (P.monoidal.2 (1 : ℕ)) rfl
          (markedObj_objectEnd ι b) (unitArr P hP (objectVertex ι b))) =
        labelPoint P X ≫ j ≫ (objectPath hD ι b).hom := by
  have key := (congrArg (hoPointsFunctor P.monoidal 1).map
    (eqToHom_comp_markedClass (P.monoidal.2 (1 : ℕ)) hP.1 (hx := rfl)
      (hy := markedObj_objectEnd ι b) rfl
      (f := pointArr (P.monoidal.2 (1 : ℕ)).1.1 (objectVertex ι b))
      (f' := unitArr P hP (objectVertex ι b)) rfl).symm).trans
        (CategoryTheory.Functor.map_comp _ _ _)
  refine Iff.trans ?_ (Eq.congr_left key).symm
  simp only [pointOf, objectPoint, unitLabel, eqToHom_map, Iso.trans_hom, eqToIso.hom,
    Category.assoc, cancel_epi, eqToHom_trans_assoc]
  rw [← cancel_mono (objectPath hD ι b).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [eqToHom_comp_iff, eqToHom_trans_assoc]
  exact Iff.rfl

/-- **A frame carries the labelled point to the point.** -/
theorem comp_objectFrameIso
    (v : Bicategory.Equivalence (labelObj P (markedComparison P.complete) (labelIndex P X))
      (⟨pointEnd (objectVertex ι b)⟩ : levelHomotopyBicat P.complete.1.1))
    (h : labelHom P (markedComparison P.complete)
      (pointLabel P (markedComparison P.complete) (labelIndex P X)) ≫ v.hom ≅
        unitArr P hP (objectVertex ι b)) :
    pointOf hD ι b = (unitLabel P hP).hom ≫ labelPoint P X ≫ (objectFrameIso hD ι b v).hom := by
  refine (pointOf_eq hD ι b).2 ?_
  refine (congrArg (hoPointsFunctor P.monoidal 1).map
    ((markedClass_congr (P.monoidal.2 (1 : ℕ)) rfl _ h.symm).trans
      (markedClass_label_comp _ v.hom _))).trans ?_
  simp only [objectFrameIso, markedClassIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact CategoryTheory.Functor.map_comp _ _ _

/-- Every isomorphism carrying the labelled point to the point is that of a frame. -/
theorem exists_frame_of_objectPoint_eq
    (i : Objects.objLabel P ⟨X.1, trivial⟩ ≅
      (gammaFunctor (hoPointsMap hD P.monoidal.1 (ι ≫
          repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)))
        1).obj ⟨b⟩)
    (hi : pointOf hD ι b = (unitLabel P hP).hom ≫ labelPoint P X ≫ i.hom) :
    ∃ v : Bicategory.Equivalence (labelObj P (markedComparison P.complete) (labelIndex P X))
        (⟨pointEnd (objectVertex ι b)⟩ : levelHomotopyBicat P.complete.1.1),
      Nonempty (labelHom P (markedComparison P.complete)
        (pointLabel P (markedComparison P.complete) (labelIndex P X)) ≫ v.hom ≅
          unitArr P hP (objectVertex ι b)) ∧ objectFrameIso hD ι b v = i := by
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  obtain ⟨v, hv⟩ := exists_equivalence_markedClass (P.monoidal.2 (1 : ℕ)) rfl
    (markedObj_objectEnd ι b)
    ((hoPointsFunctor P.monoidal 1).preimageIso (i ≪≫ objectPath hD ι b))
  have hv' : (hoPointsFunctor P.monoidal 1).mapIso
      (markedClassIso (P.monoidal.2 (1 : ℕ)) rfl (markedObj_objectEnd ι b) v) =
        i ≪≫ objectPath hD ι b := by
    rw [hv]
    ext
    simp
  refine ⟨v, nonempty_iso_of_markedClass_eq (P.monoidal.2 (1 : ℕ)) rfl (markedObj_objectEnd ι b)
    ((hoPointsFunctor P.monoidal 1).map_injective ?_), ?_⟩
  · refine Eq.trans ?_ ((pointOf_eq hD ι b).1 hi).symm
    refine ((congrArg (hoPointsFunctor P.monoidal 1).map
      (markedClass_label_comp _ v.hom _)).trans
        ((CategoryTheory.Functor.map_comp _ _ _).trans ?_))
    exact congrArg (_ ≫ ·) (congrArg Iso.hom hv')
  · refine (congrArg (· ≪≫ _) hv').trans ?_
    ext
    simp

omit hD in
/-- The labelled point of an object is framed by a vertex of the point fibre. -/
theorem exists_framed_vertex (P : BrTensPresentation (⊤ : SubBrTens k) A)
    (hP : BrTensPresentation.IsStrictAtUnitTwo P e) (X : R.Obj) :
    ∃ (z : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌) (v : Bicategory.Equivalence
        (labelObj P (markedComparison P.complete) (labelIndex P X))
        (⟨pointEnd z⟩ : levelHomotopyBicat P.complete.1.1)),
      Nonempty (labelHom P (markedComparison P.complete)
        (pointLabel P (markedComparison P.complete) (labelIndex P X)) ≫ v.hom ≅
          unitArr P hP z) := by
  let C₀ := markedComparison P.complete
  let p := labelHom P C₀ (pointLabel P C₀ (labelIndex P X))
  let f : (⟨baseVertex A e (1 : ℕ)⟩ : levelHomotopyBicat P.complete.1.1) ⟶
      labelObj P C₀ (labelIndex P X) :=
    ⟨p.edge, p.start_eq.trans (baseVertex_one P hP).symm, p.end_eq⟩
  obtain ⟨z, w, ⟨w', ⟨η⟩, ⟨c⟩⟩, hi, -⟩ := exists_pointArr_comp_iso P.complete.1.1 f
  obtain ⟨j⟩ := nonempty_iso_unitArr_comp (P := P) (congrArg MarkedBicat.mk (baseVertex_one P hP))
    (f' := p) (g' := unitArr P hP z) rfl rfl hi
  exact ⟨z, Bicategory.Equivalence.mkOfAdjointifyCounit (f := w') (g := w) c.symm η.symm,
    ⟨Bicategory.whiskerRightIso j w' ≪≫ α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ η.symm ≪≫ ρ_ _⟩⟩

omit hD in
/-- Frames move along paths of vertices. -/
theorem exists_frame_of_π₀_eq {z z' : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌}
    (hz : SSet.π₀.mk z = SSet.π₀.mk z')
    (v : Bicategory.Equivalence (labelObj P (markedComparison P.complete) (labelIndex P X))
      (⟨pointEnd z⟩ : levelHomotopyBicat P.complete.1.1))
    (h : labelHom P (markedComparison P.complete)
      (pointLabel P (markedComparison P.complete) (labelIndex P X)) ≫ v.hom ≅ unitArr P hP z) :
    ∃ v' : Bicategory.Equivalence (labelObj P (markedComparison P.complete) (labelIndex P X))
        (⟨pointEnd z'⟩ : levelHomotopyBicat P.complete.1.1),
      Nonempty (labelHom P (markedComparison P.complete)
        (pointLabel P (markedComparison P.complete) (labelIndex P X)) ≫ v'.hom ≅
          unitArr P hP z') := by
  obtain ⟨w, hw, ⟨i⟩⟩ := exists_invertible_comp_unitArr P hP hz.symm
  obtain ⟨g, ⟨η⟩, ⟨c⟩⟩ :=
    IsInvertible.comp (f := v.hom) ⟨v.inv, ⟨v.unit⟩, ⟨v.counit⟩⟩ hw
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η c,
    ⟨(α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso h w ≪≫ i⟩⟩

end BraidedDualizability.RigidField

end
