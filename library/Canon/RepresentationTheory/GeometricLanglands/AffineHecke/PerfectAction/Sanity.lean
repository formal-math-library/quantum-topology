import Canon.DerivedGeometry.FibreProductMap
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence
import Canon.Lemmas.FurtherTheory.QCModule.Sides
import Canon.Lemmas.InfinityCat.Operators.ColourVertices
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Models.FurtherTheorems.PerfectStacks.TwoPoints
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.PerfectAction

/-!
# Tests for actions of perfect complexes on the Steinberg variety

* `regular`: the perfect complexes act on themselves by the tensor product.
* `nonempty_lineBundle_iso`, `nonempty_comp_iso`, `leftIso_unit`, `rightIso_unit`,
  `centralIso_unit`: `O(λ, μ)` acts by a composite, the two functors commute, and the unit acts by
  the identity.
* `isEmpty_diagonal`: over the diagonal there is no action for different functors.
* `adjointMap_comp_adjointToPoint`, `zero_comp_adjointToPoint`, `nonempty_stackification`: the maps
  of stacks and their existence.
-/

namespace ComplementaryLemmas.PerfectAction
universe v w u
noncomputable section
open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
open InfinityCat InfinityCat.Operators FurtherTheorems.PerfectStacks SimplicialModuleTuple SSet
open FurtherTheory Simplicial Opposite

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type u} [CommRing k] {H A T : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A]
  [HopfAlgebra k A] [CommRing T] [HopfAlgebra k T]

/-- The map `𝔟/B → 𝔤/G` lies over the map `pt/B → pt/G`. -/
theorem adjointMap_comp_adjointToPoint (i : H →ₐc[k] A) :
    (adjointMap i).comp (adjointToPoint k H) =
      (adjointToPoint k A).comp (classifyingFunctor i) := rfl

variable (k H) in
/-- The map `𝔤/G → pt/G` is the identity on the origin. -/
theorem zero_comp_adjointToPoint :
    (adjointQuotientZero k H).comp (adjointToPoint k H) = BasedFunctor.id _ := rfl

/-- Stackification exists. -/
theorem nonempty_stackification (k : Type u) [CommRing k] : Nonempty (Stackification k) := by
  obtain ⟨L, η, h⟩ := exists_stackification k
  exact ⟨⟨ObjectProperty.lift _ L fun U => (h U).1, η, h⟩⟩

variable (S : Stackification k) (i : H →ₐc[k] A) (p : T →ₐc[k] A) {Y : Prestack k}
  (y : Y ⟶ S.steinberg i)

/-- **Example**: the perfect complexes act on themselves by the tensor product. The main theorem of
the source identifies its actions with such ones. -/
def regular : PerfectSteinbergAction S i p y (DPerf Y)
    (DPerf.pullback (y ≫ fibreProduct.fst _ _ ≫ S.toTorus p) ⋙ tensoringRight _)
    (DPerf.pullback (y ≫ fibreProduct.snd _ _ ≫ S.toTorus p) ⋙ tensoringRight _)
    (DPerf.pullback (y ≫ fibreProduct.fst _ _ ≫ S.springer i ≫ S.toGroup H) ⋙
      tensoringRight _) where
  action := tensoringRight _
  leftIso := Iso.refl _
  isMonoidal_leftIso := inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))
  rightIso := Iso.refl _
  isMonoidal_rightIso := inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))
  centralIso := Iso.refl _
  isMonoidal_centralIso := inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))

section Properties

variable {S i p y} {D : Type w} [Category.{v} D] {Jl Jr : DPerf (S.classifying T) ⥤ D ⥤ D}
  [Jl.Monoidal] [Jr.Monoidal] {Z : DPerf (S.classifying H) ⥤ D ⥤ D} [Z.Monoidal]
  (a : PerfectSteinbergAction S i p y D Jl Jr Z)

/-- `O(λ, μ)` acts by the composite of the two functors. -/
theorem nonempty_lineBundle_iso (L M : DPerf (S.classifying T)) : Nonempty (a.action.obj
    ((DPerf.pullback (y ≫ fibreProduct.snd _ _ ≫ S.toTorus p)).obj M ⊗
      (DPerf.pullback (y ≫ fibreProduct.fst _ _ ≫ S.toTorus p)).obj L) ≅ Jr.obj M ⋙ Jl.obj L) :=
  letI := a.monoidal
  ⟨(Functor.Monoidal.μIso a.action _ _).symm ≪≫ (a.rightIso.app M ⊗ᵢ a.leftIso.app L)⟩

include a in
/-- The two functors of an action commute. -/
theorem nonempty_comp_iso (L M : DPerf (S.classifying T)) :
    Nonempty (Jl.obj L ⋙ Jr.obj M ≅ Jr.obj M ⋙ Jl.obj L) :=
  letI := a.monoidal
  ⟨(a.leftIso.app L ⊗ᵢ a.rightIso.app M).symm ≪≫ Functor.Monoidal.μIso a.action _ _ ≪≫
    a.action.mapIso (β_ _ _) ≪≫ (Functor.Monoidal.μIso a.action _ _).symm ≪≫
      (a.rightIso.app M ⊗ᵢ a.leftIso.app L)⟩

/-- The trivial representation acts by the identity, by the same isomorphism in both actions. -/
theorem leftIso_unit : letI := a.monoidal
    Functor.LaxMonoidal.ε (DPerf.pullback (y ≫ fibreProduct.fst _ _ ≫ S.toTorus p) ⋙ a.action) ≫
      a.leftIso.hom.app (𝟙_ _) = Functor.LaxMonoidal.ε Jl :=
  letI := a.monoidal
  a.isMonoidal_leftIso.unit

theorem rightIso_unit : letI := a.monoidal
    Functor.LaxMonoidal.ε (DPerf.pullback (y ≫ fibreProduct.snd _ _ ≫ S.toTorus p) ⋙ a.action) ≫
      a.rightIso.hom.app (𝟙_ _) = Functor.LaxMonoidal.ε Jr :=
  letI := a.monoidal
  a.isMonoidal_rightIso.unit

theorem centralIso_unit : letI := a.monoidal
    Functor.LaxMonoidal.ε
        (DPerf.pullback (y ≫ fibreProduct.fst _ _ ≫ S.springer i ≫ S.toGroup H) ⋙ a.action) ≫
      a.centralIso.hom.app (𝟙_ _) = Functor.LaxMonoidal.ε Z :=
  letI := a.monoidal
  a.isMonoidal_centralIso.unit

end Properties

/-- The zero sheaf is a perfect complex. -/
theorem zeroSheaf_mem (Y : Prestack k) : (freeSheaf PEmpty.{u + 1} Y).1 ∈ (perfTensor Y).obj _ :=
  mem_perfTensor_iff.2 <| (isDualisable_iff_forall_isDualisable_qcValue Y _).2 fun y =>
    isDualisable_of_retract (nonempty_retract_qcValue y).some (isDualisable_qcValue_punit y)

/-- The zero sheaf as a perfect complex. -/
def zeroSheaf (Y : Prestack k) : DPerf Y :=
  colourAt (perfMonoidal Y) ⟨⟨_, zeroSheaf_mem Y⟩, (freeSheaf PEmpty.{u + 1} Y).2⟩

theorem pullback_zeroSheaf {X Y : Prestack k} (f : X ⟶ Y) :
    (DPerf.pullback f).obj (zeroSheaf Y) = zeroSheaf X :=
  have h := IntegralKernel.qcPullback_freeSheaf PEmpty.{u + 1} f
  Subtype.ext (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
    (perfMonoidal X).total)) (Subtype.ext h))

/-- The inclusion of the perfect complexes in the sheaves. -/
abbrev toSheaves (Y : Prestack k) :
    DPerf Y ⥤ Colours (isOperatorCategory_homotopyIndex (qcMonoidal Y)) :=
  colourFunctor _ _ (ofSymMon (C := perfMonoidal Y) (D := qcMonoidal Y)
    (isSymMonFunctor_perfTensor_ι Y))

/-- On a stack with a point the zero sheaf is not the structure sheaf. -/
theorem isEmpty_zeroSheaf_iso [Nontrivial k] {Y : Prestack k} (π : point k ⟶ Y) :
    IsEmpty (zeroSheaf Y ≅ 𝟙_ (DPerf Y)) := by
  refine ⟨fun e => ?_⟩
  have i : (toSheaves (point k)).obj (zeroSheaf (point k)) ≅ 𝟙_ _ :=
    (toSheaves _).mapIso (eqToIso (pullback_zeroSheaf π).symm ≪≫ (DPerf.pullback π).mapIso e ≪≫
      (Functor.Monoidal.εIso (DPerf.pullback π)).symm) ≪≫
        (Functor.Monoidal.εIso (toSheaves _)).symm
  obtain ⟨j⟩ := nonempty_objColour_iso_unit (C := qcMonoidal (point k))
    (IsUnitVertex.isUnitObject (x := freeSheaf PUnit.{u + 1} (point k))
      (isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) _)
      (isUnitVertex_freeSheaves (point k)))
  exact QCModule.not_vertexIso_freeSheaf (k := k)
    ⟨(coloursToUnderlying (qcMonoidal (point k))).mapIso (j ≪≫ i.symm)⟩

/-- Every object acts by the identity. -/
abbrev trivialAction (C : Type*) [Category* C] (D : Type*) [Category* D] : C ⥤ D ⥤ D :=
  (Functor.const C).obj (𝟭 D)

instance (C : Type*) [Category* C] [MonoidalCategory C] (D : Type*) [Category* D] :
    (trivialAction C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

/-- **Something that fails**: over the diagonal the two functors of an action agree. So there is no
action for which the representations of `T` act by the tensor product on the left and trivially on
the right. -/
theorem isEmpty_diagonal [Nontrivial k] [Algebra ℚ k] (Z : DPerf (S.classifying H) ⥤
    DPerf (S.classifying T) ⥤ DPerf (S.classifying T)) [Z.Monoidal] :
    IsEmpty (PerfectSteinbergAction S i p (fibreProduct.lift (𝟙 _) (𝟙 _) rfl)
      (DPerf (S.classifying T)) (tensoringRight _) (trivialAction _ _) Z) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨π, -⟩ := exists_isTrivialTorsorPoint k T
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (Z := S.classifying T)
      (S.unit.app _)
  have e : tensoringRight (DPerf (S.classifying T)) ≅ trivialAction _ _ :=
    a.leftIso.symm ≪≫ eqToIso (by
      rw [← Category.assoc, ← Category.assoc, fibreProduct.lift_fst, fibreProduct.lift_snd]) ≪≫
        a.rightIso
  exact (isEmpty_zeroSheaf_iso π).false ((λ_ _).symm ≪≫ (e.app (zeroSheaf _)).app (𝟙_ _))

end
end ComplementaryLemmas.PerfectAction
