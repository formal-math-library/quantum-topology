/-
The spaces of closed surfaces in the theory of an anomaly-free modular category.
-/
import Canon.Lemmas.Surface.TypeGenus
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.CentreTheory
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.HandleWords
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SmoothTwistCurves
import Canon.Lemmas.Bordism.ConnectedClassification
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.ClosedValue.ModelSpace
import Canon.ReshetikhinTuraev.ExtendedTheory

/-!
# The genus spaces of the theory of a modular category

A homomorphism out of the oriented bordism bicategory with the anomaly-free modular category `A`
on a circle assigns to a closed surface of genus `g` the space `Hom(𝟙, H^{⊗ g})`: the surface is
the value of a standard sentence, and the space of such a value is read in the model of `A`.

## Main results

* `BordismPresentation.Comparison.nonempty_surfaceImage_equiv_stateSpace`: the genus spaces, for
  every field of any characteristic.
* `BordismPresentation.Comparison.genusSpaces_center`: the clause of
  `ReshetikhinTuraev.IsExtendedTheory` on surfaces for the theory of a Drinfeld centre.
-/

open CategoryTheory Bicategory MonoidalCategory Limits TensorCat BordismB
open BordismPresentation.Classification BordismPresentation.SignatureTheory
open ReshetikhinTuraev ReshetikhinTuraev.ExtendedTheory
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace BordismPresentation.Comparison

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Connected closed surfaces of one genus are isomorphic 1-cells. -/
theorem nonempty_iso_of_isOfType
    (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ (BordismBicat 1).monoidal.tensorUnit.unit)
    {g : ℕ} (hf : Surface.IsOfType (BordismB.carrier (show BordismB
      (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1) from f)) g 0 0)
    (hf' : Surface.IsOfType (BordismB.carrier (show BordismB
      (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1) from f')) g 0 0) :
    Nonempty (f ≅ f') := by
  let W : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1) := f
  let W' : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1) := f'
  have genus_eq : ∀ (U : BordismB (ClosedOrientedManifold.empty 1)
      (ClosedOrientedManifold.empty 1)), Surface.IsOfType U.carrier g 0 0 →
      ∀ c, BordismB.genus U c = g := fun U hU c => by
    have := hU.connectedSpace
    have huniv : (ConnectedComponents.mk ⁻¹' {c} : Set U.carrier) = Set.univ :=
      Set.eq_univ_of_forall fun x => Subsingleton.elim _ _
    exact ((BordismB.isTyped U c).of_homeomorph
      ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ U.carrier))).genus_unique hU
  have : ConnectedSpace W.carrier := hf.connectedSpace
  have : ConnectedSpace W'.carrier := hf'.connectedSpace
  exact Surfaces.nonempty_iso_of_equiv
    (BordismB.equiv_of_genus_eq W W' fun c c' => (genus_eq W hf c).trans (genus_eq W' hf' c').symm)

/-- **The genus spaces.**  A homomorphism with an anomaly-free modular category on a circle gives
a closed surface of genus `g` the state space of genus `g` of the category. -/
theorem nonempty_surfaceImage_equiv_stateSpace
    {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, u} k}
    {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    {P : BalancedPseudomonoid (BordismBicat 1)}
    (hP : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)
    (C : ModularCat.{0, v, u} k) (hC : IsAnomalyFree k C.twist)
    (hZ : V.IsBalancedCategoryOfImage Z P C.carrier C.twist)
    [HasFiniteBiproducts C.carrier] [Finite (TensorCat.SimpleClass C.carrier)]
    (f : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) {g : ℕ}
    (hf : Surface.IsOfType f.carrier g 0 0) :
    Nonempty ((emptyGenerator Z ⟶ surfaceImage Z f) ≃ₗ[k] stateSpace k C.carrier g) := by
  classical
  obtain ⟨I, hI, rfl⟩ := exists_eq_circlePseudomonoid hP
  let F := anomalyFreeModularPresentation.{0}
  let φ₀ := modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data
  have hκ := isBiequivalence_freeModel F
  have hword := (bijective_word_freeModel F).2
  have hW := carriesTo_freeCoordinates F φ₀
  obtain ⟨hobj, hhom, hfull⟩ := Generation.reaches_of_carriesTo hκ hword hW rfl
    (heq_of_eq (Generation.classOf_mul hI)) (heq_of_eq (Generation.classOf_comul hI))
    (heq_of_eq (Generation.classOf_unit hI)) (heq_of_eq (Generation.classOf_counit hI))
    fun f g x => Generation.exists_paragraph_eq_builtModel hI hI.isAnomalyFree_data f g x
  obtain ⟨Q, J, hJ⟩ := Universal.exists_presentation_of_reaches hobj hhom hfull
  obtain ⟨φ, hφ⟩ := exists_isEquivalentTo_freeCoordinates F
    (((freeCoordinates F).homomorphism φ₀).comp Z)
  have hd : IsCategoryOfData V (dataOfModel φ) C.carrier C.twist :=
    ⟨hZ.1, (cellsMake_image_iff hJ Z hφ).2 hZ.2⟩
  obtain ⟨K, ψ, com, cap, adjm, adje, tA, t₂, t₁, hψ⟩ :=
    ModularObjectOfCategory.exists_model.{0, v, u} V C hC
  let A := ModularObjectOfCategory.ofModularCat C
  let _ : MonoidalCategory A.carrier := C.monoidalCategory
  let _ : BraidedCategory A.carrier := C.braidedCategory
  let _ : RightRigidCategory A.carrier := C.rightRigidCategory
  have hd' : IsCategoryOfData V (dataOfModel ψ) C.carrier C.twist := by
    rw [hψ]
    exact ⟨hC.1.2.1.1, CategoryTheory.Equivalence.refl, inferInstanceAs (𝟭 A.carrier).Additive,
      inferInstanceAs ((𝟭 A.carrier).Linear k), K.isBraidedEquivalenceOf_refl, fun _ => rfl⟩
  have e := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo
    (M := F.freeQuotient) (M' := V.toSymMonBicat)
  have he := e.trans hφ (isEquivalentTo_of_isRibbonEquivalent V φ ψ C C hd hd'
    (isRibbonEquivalent_of_isCategoryOfData V (isAnomalyFree_dataOfModel φ) hd hd))
  let D₀ := refinedData refinesModular_anomalyFree φ₀
  obtain ⟨Φ, -⟩ := exists_surfaceTransport (A := A) refinesModular_anomalyFree Z K C.twist adjm
    adje tA t₂ t₁ hW (carriesTo_freeCoordinates F ψ) he hψ g
  have := C.isMultifusion
  have : MonoidalPreadditive C.carrier := IsMultitensor.monoidalPreadditiveB (k := k) (C := C.carrier)
  have : MonoidalLinear k C.carrier := IsMultitensor.monoidalLinear (k := k) (C := C.carrier)
  let ft : Fintype (TensorCat.SimpleClass C.carrier) := Fintype.ofFinite _
  have : MonoidalPreadditive A.carrier := inferInstanceAs (MonoidalPreadditive C.carrier)
  have : MonoidalLinear k A.carrier := inferInstanceAs (MonoidalLinear k C.carrier)
  have : IsMultifusion k A.carrier := inferInstanceAs (IsMultifusion k C.carrier)
  let : Fintype (TensorCat.SimpleClass A.carrier) := ft
  obtain ⟨blocks⟩ := nonempty_stateSpace_equiv_blocks (k := k) (C := C.carrier) g
  let L := LinearEquiv.ofBijective _
    (bijective_rowBlock (A := A) K C.twist adjm adje tA t₂ t₁ g)
  obtain ⟨i⟩ := nonempty_iso_of_isOfType f (MappingClass.surface D₀ g) hf (by
    show Surface.IsOfType (BordismB.carrier (show BordismB (ClosedOrientedManifold.empty 1)
      (ClosedOrientedManifold.empty 1) from MappingClass.surface D₀ g)) g 0 0
    rw [← MappingClass.sentence_closedComponent D₀ g]
    exact Generation.isOfType_closedComponentValue hI g)
  exact ⟨((emptySpace Z).mapIso i).toLinearEquiv ≪≫ₗ Φ ≪≫ₗ L.symm ≪≫ₗ blocks.symm⟩

universe v' u'

/-- The theory of the centre gives the closed surfaces the state spaces of the centre, as the
extended Reshetikhin–Turaev theory does. -/
theorem genusSpaces_center (C : Type u') [Category.{v'} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {D : k}
    (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0)
    {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v', max u' v'} k}
    {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    {P : BalancedPseudomonoid (BordismBicat 1)}
    (hP : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)
    (hZ : V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
      (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
        PivotalCategoryB.pivotalIso_naturality)) :
    ∃ (_ : HasFiniteBiproducts (DrinfeldCenter C))
      (_ : Finite (TensorCat.SimpleClass (DrinfeldCenter C))),
      ∀ (f : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) (g : ℕ),
        Surface.IsOfType f.carrier g 0 0 →
          Nonempty ((emptyGenerator Z ⟶ surfaceImage Z f) ≃ₗ[k]
            stateSpace k (DrinfeldCenter C) g) := by
  have := (centerModularCat C hD hD₀).isMultifusion
  have hb : HasFiniteBiproducts (DrinfeldCenter C) :=
    IsLocallyFinite.hasFiniteBiproducts k (centerModularCat C hD hD₀).carrier
  have hs : Finite (TensorCat.SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian k (centerModularCat C hD hD₀).carrier
  exact ⟨hb, hs, fun f g hf => @nonempty_surfaceImage_equiv_stateSpace k _ _ V Z P hP
    (centerModularCat C hD hD₀) (isAnomalyFree_center C hD hD₀) hZ hb hs f g hf⟩

end BordismPresentation.Comparison

end
