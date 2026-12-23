/-
Points are tested at the Segal maps.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.LabelEquiv
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Points
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Products
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.GoodLevels
import Canon.PrTensor.Presentation.Proofs.Duals.RestrictedLabels

/-!
# Points are tested at the Segal maps

The point of the vector spaces is the identity of the unit, so an invertible 1-morphism out of the
unit is a point, and so is every image of a vertex of the point fibre at `⟨0⟩`. As products of
points are points, a vertex at `⟨m⟩` is a point when its images under the Segal maps are.

* `BraidedDualizability.RigidField.isPoint_of_isInvertible`: invertible 1-morphisms are points.
* `BraidedDualizability.RigidField.baseImage`: images of 1-morphisms out of the unit.
* `BraidedDualizability.RigidField.isPointAt_of_segal`: the test.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart
open Canon.Bridge.PrTensorCells
open TensorCat (foldMorphism)

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

attribute [local instance] brBraided

section Unit

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k}

/-- The point of the vector spaces labels the identity. -/
theorem nonempty_pointLabel_vect_iso :
    Nonempty (labelHom P C₀ (pointLabel P C₀ (vectObj P C₀)) ≅
      𝟙 (labelObj P C₀ (vectObj P C₀))) := by
  obtain ⟨e, he⟩ := Objects.exists_vect_iso (X := BrTensCat.vect k)
    (Objects.scalars (BrTensCat.vect k)) (𝟭 _)
    (Objects.isCocontinuousLinear_scalars _) (Objects.isCocontinuousLinear_id _)
  have := he
  let ι : CentralStructureIso (Objects.restrictSource
      (Canon.CentralAlgebra.id (br (BrTensCat.vect k))) (Objects.scalars _)
      (Objects.isCocontinuousLinear_scalars _)).central
      (Canon.CentralAlgebra.id (br (BrTensCat.vect k))).central :=
    { leftIso := Functor.isoWhiskerRight e _ ≪≫ Functor.leftUnitor _
      leftIso_isMonoidal := by dsimp; infer_instance
      rightIso := Iso.refl _
      rightIso_isMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 _)) }
  have h : BrTensModel.Duals.hom P (Objects.point (BrTensCat.vect k)) =
      BrTensModel.Duals.hom P (Canon.CentralAlgebra.id (br (BrTensCat.vect k))) :=
    (BrTensModel.Duals.hom_eq_iff P _ _).2 (CentralStructureIso.areEquivalent_left ι.symm
      ((BrTensModel.Duals.hom_eq_iff P _ _).1 rfl))
  have hid : (⟨algBack (Canon.CentralAlgebra.id (br (BrTensCat.vect k))), trivial⟩ :
      (⊤ : SubBrTens k).One ⟨BrTensCat.vect k, trivial⟩ ⟨BrTensCat.vect k, trivial⟩) =
      (oneLabels P).label C₀ (𝟙 (vectObj P C₀)) :=
    Subtype.ext (Objects.algBack_id _)
  have h' := h.trans (congrArg (Objects.arrLabel P) hid)
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  obtain ⟨i⟩ := Reading.nonempty_iso_of_homMk_eq P.complete
    (a := P.one ((oneLabels P).label C₀ (pointLabel P C₀ (vectObj P C₀))))
    (a' := P.one ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))))
    ((hoPointsFunctor P.monoidal 1).map_injective h')
  exact ⟨(C₀.hom _ _).mapIso i ≪≫ ((oneLabels P).transportData C₀).mapId _⟩

/-- An invertible 1-morphism out of the unit is a point. -/
theorem isPoint_of_isInvertible {x : B} {p : labelObj P C₀ (vectObj P C₀) ⟶ x}
    (hp : IsInvertible p) : IsPoint P C₀ R p := by
  obtain ⟨i⟩ := nonempty_pointLabel_vect_iso (P := P) (C₀ := C₀)
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hp
  exact ⟨{ obj := vectObj P C₀
           mem := R.obj_vect
           equiv := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
           iso := whiskerRightIso i p ≪≫ λ_ p }⟩

end Unit

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {e : (A.obj (0 : ℕ)).Obj}
  (hP : BrTensPresentation.IsStrictAtUnitTwo P e)

/-- The object over the unit. -/
abbrev baseObj (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) :
    gammaBicat P.symmetricMonoidal m :=
  ⟨baseVertex A e m⟩

/-- The object over the unit goes to the object over the unit. -/
theorem obj_baseObj {m m' : SegalGamma} (φ : m ⟶ m') :
    (gammaMarkMap P.symmetricMonoidal φ).obj (baseObj P e m) = baseObj P e m' :=
  congrArg MarkedBicat.mk (mapPoint_baseVertex A e φ)

include hP in
/-- The object over the unit at `⟨1⟩` is the label of the vector spaces. -/
theorem obj_baseObj_one {m : SegalGamma} (φ : m ⟶ (1 : ℕ)) :
    (gammaMarkMap P.symmetricMonoidal φ).obj (baseObj P e m) = unitObject P :=
  (obj_baseObj P φ).trans (congrArg MarkedBicat.mk (baseVertex_one P hP))

include hP in
/-- The insertions carry the unit to the object over the unit. -/
theorem obj_insertion (i : Fin 2) :
    (gammaMarkMap P.symmetricMonoidal (SegalGamma.insertion i)).obj (unitObject P) =
      baseObj P e (2 : ℕ) :=
  (congrArg _ (congrArg MarkedBicat.mk (baseVertex_one P hP)).symm).trans (obj_baseObj P _)

/-- The images at `⟨1⟩` of the 1-morphisms out of the object over the unit. -/
abbrev baseImage {m : SegalGamma} (φ : m ⟶ (1 : ℕ)) {a : gammaBicat P.symmetricMonoidal m}
    {a' : gammaBicat P.symmetricMonoidal (1 : ℕ)}
    (h : (gammaMarkMap P.symmetricMonoidal φ).obj a = a') :
    (baseObj P e m ⟶ a) ⥤ (unitObject P ⟶ a') :=
  imageHom (gammaMarkMap P.symmetricMonoidal φ) (obj_baseObj_one P hP φ) h

variable {P hP}

/-- The target of an image of a vertex of the point fibre. -/
theorem obj_pointEnd {m : SegalGamma} (φ : m ⟶ (1 : ℕ))
    (z : ((pointFibre A e).obj m) _⦋0⦌) :
    (gammaMarkMap P.symmetricMonoidal φ).obj ⟨pointEnd z⟩ =
      ⟨pointEnd (((pointFibre A e).map φ).app (op ⦋0⦌) z)⟩ :=
  congrArg MarkedBicat.mk (pointEnd_map φ z).symm

/-- The image of the edge of a vertex is the edge of its image. -/
theorem baseImage_pointArr {m : SegalGamma} (φ : m ⟶ (1 : ℕ))
    (z : ((pointFibre A e).obj m) _⦋0⦌) :
    (baseImage P hP φ (obj_pointEnd (P := P) φ z)).obj (pointArr (P.symmetricMonoidal.1 m).1 z) =
      unitArr P hP (((pointFibre A e).map φ).app (op ⦋0⦌) z) :=
  FFT.markedArr_ext (mapPoint_pointEdge φ z)

variable {R : SubBrTens k}

/-- Being a point does not depend on the name of the target. -/
theorem isPoint_baseImage_iff {m : SegalGamma} (φ : m ⟶ (1 : ℕ))
    {a : gammaBicat P.symmetricMonoidal m} {a' a'' : gammaBicat P.symmetricMonoidal (1 : ℕ)}
    (h : (gammaMarkMap P.symmetricMonoidal φ).obj a = a')
    (h' : (gammaMarkMap P.symmetricMonoidal φ).obj a = a'') (f : baseObj P e m ⟶ a) :
    IsPoint P (markedComparison P.complete) R ((baseImage P hP φ h).obj f) ↔
      IsPoint P (markedComparison P.complete) R ((baseImage P hP φ h').obj f) := by
  obtain rfl := h.symm.trans h'
  rfl

/-- The two names of the fold. -/
theorem gammaFold_eq_foldMorphism : gammaFold = foldMorphism :=
  SegalGamma.hom_ext fun j => by fin_cases j <;> rfl

variable (hP)

/-- An image of a vertex at `⟨0⟩` is a point. -/
theorem isPoint_unitArr_zero (z : ((pointFibre A e).obj (0 : ℕ)) _⦋0⦌) :
    IsPoint P (markedComparison P.complete) R
      (unitArr P hP (((pointFibre A e).map gammaFromZero).app (op ⦋0⦌) z)) := by
  rw [← baseImage_pointArr gammaFromZero z]
  refine isPoint_of_isInvertible (isInvertible_imageHom _ _ _ ?_)
  obtain ⟨f, hf⟩ := exists_invertible_zero P.symmetricMonoidal (baseObj P e (0 : ℕ)) ⟨pointEnd z⟩
  exact hf.of_iso (exists_unique_cell_zero P.symmetricMonoidal f _).1.some

/-- **A vertex whose Segal images are points is a point.** -/
theorem isPointAt_of_segal (m : ℕ) (z : ((pointFibre A e).obj m) _⦋0⦌)
    (h : ∀ β, IsPointAt P hP R
      (((pointFibre A e).map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌) z)) :
    IsPointAt P hP R z := by
  have comp : ∀ {l : ℕ} (ψ : @Quiver.Hom SegalGamma _ m l)
      (φ : @Quiver.Hom SegalGamma _ l (1 : ℕ)), ((pointFibre A e).map φ).app (op ⦋0⦌)
        (((pointFibre A e).map ψ).app (op ⦋0⦌) z) =
          ((pointFibre A e).map (ψ ≫ φ)).app (op ⦋0⦌) z := fun ψ φ => by
    rw [Functor.map_comp, NatTrans.comp_app_apply]
  refine TensBridge.LabelData.forall_of_projections ?_ (fun β => ?_) fun {a b c} s ha hb => ?_
  · rw [← comp]
    exact isPoint_unitArr_zero hP _
  · have := h β (𝟙 _)
    rwa [comp, Category.comp_id] at this
  · let z' := ((pointFibre A e).map s.map).app (op ⦋0⦌) z
    rw [← s.fst_eq, ← comp, ← baseImage_pointArr] at ha
    rw [← s.snd_eq, ← comp, ← baseImage_pointArr] at hb
    rw [← s.fold_eq, gammaFold_eq_foldMorphism, ← comp, ← baseImage_pointArr]
    exact (isPoint_baseImage_iff _ rfl _ _).1 (isPoint_fold (ho := obj_insertion P hP)
      ((isPoint_baseImage_iff _ _ rfl _).1 ha) ((isPoint_baseImage_iff _ _ rfl _).1 hb))

end BraidedDualizability.RigidField

end
