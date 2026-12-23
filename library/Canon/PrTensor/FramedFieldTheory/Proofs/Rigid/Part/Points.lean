/-
The space of valid points of a presented space.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.MarkedComparison
import Canon.PrTensor.FramedFieldTheory
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Chain
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ComponentsFunctor
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointFibre
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedObjects
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Basic

/-!
# The space of points

In a presented space strict at the unit a vertex of the point fibre at `⟨1⟩` is a 1-morphism out
of the label of the vector spaces. A vertex at `⟨m⟩` is a point when all its images at `⟨1⟩` are
points over the sub-4-category. This depends only on its component, so the points span a space
over the objects, natural in `⟨m⟩`.

* `BraidedDualizability.RigidField.IsPointAt`, `IsPointAt.congr`.
* `BraidedDualizability.RigidField.pointSpace`, `pointSpaceTarget`: the space of points.
* `isWeakEquivalence_pointSpace`: it is special when products of points are points.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Limits Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart CobordismLow.DualLink

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A}

/-- A point composed with an equivalence is a point. -/
theorem IsPoint.comp_of_iso {B : Type*} [Bicategory B] {C₀ : Comparison P.complete B}
    {R : SubBrTens k} {x y : B} {p : labelObj P C₀ (vectObj P C₀) ⟶ x} (h : IsPoint P C₀ R p)
    {w : x ⟶ y} (hw : IsInvertible w) {q : labelObj P C₀ (vectObj P C₀) ⟶ y} (i : p ≫ w ≅ q) :
    IsPoint P C₀ R q := by
  obtain ⟨b⟩ := h
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := IsInvertible.comp
    (f := b.equiv.hom) ⟨b.equiv.inv, ⟨b.equiv.unit⟩, ⟨b.equiv.counit⟩⟩ hw
  exact ⟨{ obj := b.obj
           mem := b.mem
           equiv := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
           iso := (α_ _ _ _).symm ≪≫ whiskerRightIso b.iso w ≪≫ i }⟩

variable (P) {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)

include hP in
/-- The image of the unit is the mark of the label of the vector spaces. -/
theorem baseVertex_one : baseVertex A e (1 : ℕ) = levelObject (P.obj ⟨BrTensCat.vect k, trivial⟩) :=
  congrArg levelObject hP.1.symm

/-- The 1-morphism out of the unit of a vertex of the point fibre at `⟨1⟩`. -/
abbrev unitArr (z : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌) :
    labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
      (⟨pointEnd z⟩ : levelHomotopyBicat P.complete.1.1) where
  edge := pointEdge z
  start_eq := (markOf_startOf_pointEdge z).trans (baseVertex_one P hP)
  end_eq := markOf_endOf_pointEdge z

theorem exists_invertible_comp_unitArr {z z' : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌}
    (hz : SSet.π₀.mk z = SSet.π₀.mk z') :
    ∃ w : (⟨pointEnd z'⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd z⟩, IsInvertible w ∧
      Nonempty (unitArr P hP z' ≫ w ≅ unitArr P hP z) := by
  have key : ∀ (a : levelHomotopyBicat P.complete.1.1) (h₀ : ⟨baseVertex A e (1 : ℕ)⟩ = a)
      {b c : levelHomotopyBicat P.complete.1.1} (f : ⟨baseVertex A e (1 : ℕ)⟩ ⟶ b)
      (g : ⟨baseVertex A e (1 : ℕ)⟩ ⟶ c) (w : b ⟶ c) (f' : a ⟶ b) (g' : a ⟶ c),
      f'.edge = f.edge → g'.edge = g.edge → Nonempty (g ≅ f ≫ w) →
        Nonempty (f' ≫ w ≅ g') := by
    rintro _ rfl b c f g w f' g' ef eg ⟨i⟩
    obtain rfl := FFT.markedArr_ext ef
    obtain rfl := FFT.markedArr_ext eg
    exact ⟨i.symm⟩
  obtain ⟨w, hw, hi⟩ := exists_invertible_comp_pointArr P.complete.1.1 hz
  exact ⟨w, hw, key (labelObj P (markedComparison P.complete)
    (vectObj P (markedComparison P.complete))) (congrArg MarkedBicat.mk (baseVertex_one P hP))
    (pointArr _ z') (pointArr _ z) w _ _ rfl rfl hi⟩

variable (R : SubBrTens k)

/-- All images at `⟨1⟩` of the vertex are points over the sub-4-category. -/
def IsPointAt {m : SegalGamma} (z : ((pointFibre A e).obj m) _⦋0⦌) : Prop :=
  ∀ φ : m ⟶ (1 : ℕ), IsPoint P (markedComparison P.complete) R
    (unitArr P hP (((pointFibre A e).map φ).app (op ⦋0⦌) z))

variable {P hP R}

/-- Being a point depends on the component only. -/
theorem IsPointAt.congr {m : SegalGamma} {z z' : ((pointFibre A e).obj m) _⦋0⦌}
    (hz : SSet.π₀.mk z = SSet.π₀.mk z') (h : IsPointAt P hP R z) : IsPointAt P hP R z' :=
  fun φ => by
    obtain ⟨w, hw, ⟨i⟩⟩ := exists_invertible_comp_unitArr P hP
      (((SSet.mapπ₀_mk ((pointFibre A e).map φ) z').symm.trans
        (congrArg (SSet.mapπ₀ _) hz.symm)).trans (SSet.mapπ₀_mk _ z))
    exact (h φ).comp_of_iso hw i

/-- Images of points are points. -/
theorem IsPointAt.map {m m' : SegalGamma} {z : ((pointFibre A e).obj m) _⦋0⦌}
    (h : IsPointAt P hP R z) (g : m ⟶ m') :
    IsPointAt P hP R (((pointFibre A e).map g).app (op ⦋0⦌) z) := fun φ => by
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp]
  exact h (g ≫ φ)

variable (P hP R)

/-- The points among the vertices of the point fibre. -/
def pointSet (m : SegalGamma) : Set (((pointFibre A e).obj m) _⦋0⦌) :=
  {z | IsPointAt P hP R z}

theorem map_mem_pointSet {m m' : SegalGamma} (g : m ⟶ m') (z : ((pointFibre A e).obj m) _⦋0⦌)
    (h : z ∈ pointSet P hP R m) :
    ((pointFibre A e).map g).app (op ⦋0⦌) z ∈ pointSet P hP R m' :=
  IsPointAt.map h g

theorem mem_pointSet_of_π₀_eq (m : SegalGamma) (x y : ((pointFibre A e).obj m) _⦋0⦌)
    (hxy : SSet.π₀.mk x = SSet.π₀.mk y) (h : x ∈ pointSet P hP R m) : y ∈ pointSet P hP R m :=
  IsPointAt.congr hxy h

/-- The space of points. -/
def pointSpace : SegalGamma ⥤ SSet.{u + 1} :=
  componentsFunctor (pointFibre A e) (pointSet P hP R) (map_mem_pointSet P hP R)

/-- Its inclusion in the point fibre. -/
def pointSpaceι : pointSpace P hP R ⟶ pointFibre A e :=
  componentsFunctorι (pointFibre A e) (pointSet P hP R) (map_mem_pointSet P hP R)

/-- The marks as objects. -/
def markObjects : vertexSpaces A ⟶ A ⋙ objectSpace 3 :=
  Functor.whiskerLeft A ((evaluation _ _).map (simplexIndexIso 2 ⦋0⦌).inv.op)

/-- The target of a point. -/
def pointSpaceTarget : pointSpace P hP R ⟶ A ⋙ objectSpace (2 + 1) :=
  pointSpaceι P hP R ≫ pointTarget A e ≫ markObjects

theorem mem_range_pointSpaceι {m : SegalGamma} {z : ((pointFibre A e).obj m) _⦋0⦌} :
    z ∈ Set.range (((pointSpaceι P hP R).app m).app (op ⦋0⦌)) ↔ IsPointAt P hP R z :=
  mem_range_componentsFunctorι (map_mem_pointSet P hP R)

/-- A vertex of the space of points from a point. -/
abbrev pointVertex {m : SegalGamma} (z : ((pointFibre A e).obj m) _⦋0⦌)
    (h : IsPointAt P hP R z) : ((pointSpace P hP R).obj m) _⦋0⦌ :=
  componentsVertex (map_mem_pointSet P hP R) z h

theorem kanComplex_pointSpace (hA : IsSymmetricMonoidal A) (m : SegalGamma) :
    SSet.KanComplex ((pointSpace P hP R).obj m) :=
  have := kanComplex_pointFibre (e := e) (hA.1 m).1
  kanComplex_componentsFunctor (map_mem_pointSet P hP R) (mem_pointSet_of_π₀_eq P hP R) m

/-- The space of points is special when products of points are points. -/
theorem isWeakEquivalence_pointSpace (hA : IsSymmetricMonoidal A)
    (hprod : ∀ (m : ℕ) z, (∀ β, IsPointAt P hP R
      (((pointFibre A e).map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌) z)) →
        IsPointAt P hP R z) (m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (pointSpace P hP R).map (SegalGamma.segalMorphism m β)) :=
  isWeakEquivalence_componentsFunctor (map_mem_pointSet P hP R) (mem_pointSet_of_π₀_eq P hP R)
    (fun m => kanComplex_pointFibre (hA.1 m).1) hprod (isWeakEquivalence_pointFibre A e hA) m

end BraidedDualizability.RigidField

end
