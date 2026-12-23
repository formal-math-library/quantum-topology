/-
Tests of the glued extension.
-/
import Canon.Lemmas.Published5.GluedComparison
import Canon.Lemmas.TensorCat.Functor

/-!
# Tests of the glued extension

The data of a graded extension `E` glue to `E`: the functor that sends a family to its direct sum is
a tensor equivalence that respects the degrees and the embeddings of `C`. For all data the glued
extension is a fusion category, the product of homogeneous objects is the given one, and `C` is
embedded as the part of degree one.
-/

noncomputable section

namespace Published5.ExtensionData

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]

section Extension

variable [Finite G] (E : GradedExtension C G)

/-- The data of a graded extension glue to that extension. -/
theorem exists_equivalence_ofExtension :
    ∃ (F : (ofExtension E).Glued ⥤ E.total.carrier) (_ : F.Monoidal),
      IsTensorFunctor k F ∧ F.IsEquivalence ∧
        (∀ (g : G) (X : (ofExtension E).Glued), (∀ h, g ≠ h → IsZero (X h)) →
          E.grading.component g (F.obj X)) ∧
        ∃ α : (ofExtension E).inclusion ⋙ F ≅ E.incl, NatTrans.IsMonoidal α.hom :=
  ⟨toTotal E, inferInstance, .of_isEquivalence _, inferInstance,
    fun _ _ hX => component_toTotal E hX, inclusionIso E, isMonoidal_inclusionIso E⟩

/-- The finite tensor category glued from the data of a graded extension is that extension. -/
theorem isTensorEquivalent_total (hC : IsFusion k C.carrier) :
    IsTensorEquivalent k ((ofExtension E).total hC).carrier E.total.carrier :=
  show IsTensorEquivalent k (ofExtension E).Glued E.total.carrier from
    ⟨toTotal E, inferInstance, .of_isEquivalence _, inferInstance⟩

end Extension

variable (D : ExtensionData C G)

/-- A functor of left module categories from `A` is given by the action on the image of the unit. -/
def actionIso {A M : Type*} [Category* A] [MonoidalCategory A] [Category* M]
    [MonoidalLeftAction A M] (F : A ⥤ M) [F.LeftLinear A] :
    (MonoidalLeftAction.curriedAction A M).flip.obj (F.obj (𝟙_ A)) ≅ F :=
  NatIso.ofComponents (fun a => Functor.LeftLinear.μₗIso F a (𝟙_ A) ≪≫ F.mapIso (ρ_ a))
    fun {a b} f => by
      change f ⊵ₗ F.obj (𝟙_ A) ≫ μₗ F b (𝟙_ A) ≫ F.map (ρ_ b).hom =
        (μₗ F a (𝟙_ A) ≫ F.map (ρ_ a).hom) ≫ F.map f
      rw [μₗ_naturality_left_assoc, selfLeftAction_actionHomLeft, Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, rightUnitor_naturality]

/-- The embedding of `C` is the equivalence of `C` with the part of degree one. -/
def inclusionIsoUnit :
    D.inclusion ≅ D.unit.toFunctor ⋙ single (fun g => (D.component g).carrier) 1 :=
  let U : C.carrier ⥤ (D.component 1).carrier := D.unit.toFunctor
  letI : U.LeftLinear C.carrier := D.unit.leftLinear
  Functor.isoWhiskerRight (actionIso U) _

/-- The embedding of `C` is fully faithful. -/
theorem nonempty_fullyFaithful_inclusion : Nonempty D.inclusion.FullyFaithful :=
  have := D.unit_isEquivalence
  ⟨((Functor.FullyFaithful.ofFullyFaithful D.unit.toFunctor).comp
    (singleFullyFaithful _ 1)).ofIso D.inclusionIsoUnit.symm⟩

/-- The image of `C` is the part of degree one. -/
theorem essImage_inclusion_iff (X : D.Glued) :
    D.inclusion.essImage X ↔ ∀ g, 1 ≠ g → IsZero (X g) := by
  have := D.unit_isEquivalence
  constructor
  · rintro ⟨c, ⟨e⟩⟩ g hg
    exact (isZero_single (M := fun g => (D.component g).carrier) hg
      (D.unit.toFunctor.obj c)).of_iso (Pi.isoApp (e.symm ≪≫ D.inclusionIsoUnit.app c) g)
  · intro hX
    exact ⟨D.unit.toFunctor.objPreimage (X 1), ⟨D.inclusionIsoUnit.app _ ≪≫
      (isoSingle (D.unit.toFunctor.objObjPreimageIso (X 1)).symm hX).symm⟩⟩

/-- The glued extension by the trivial group is `C`. -/
theorem isEquivalence_inclusion [Subsingleton G] : D.inclusion.IsEquivalence where
  faithful := D.nonempty_fullyFaithful_inclusion.some.faithful
  full := D.nonempty_fullyFaithful_inclusion.some.full
  essSurj := ⟨fun X => (D.essImage_inclusion_iff X).2 fun _ hg => (hg (Subsingleton.elim _ _)).elim⟩

/-- An object of degree `g`. -/
def homogeneous (g : G) (x : (D.component g).carrier) : D.Glued :=
  (single (fun g => (D.component g).carrier) g).obj x

variable [Finite G]

/-- The tensor product of objects of degrees `g` and `h` is their product, in degree `g h`. -/
theorem nonempty_homogeneous_tensor (hC : IsFusion k C.carrier) (g h : G)
    (x : (D.component g).carrier) (y : (D.component h).carrier) :
    Nonempty (tensorObj (C := (D.total hC).carrier) (D.homogeneous g x) (D.homogeneous h y) ≅
      D.homogeneous (g * h) (((D.product rfl).functor.functor.obj x).obj y)) :=
  FamilyTensor.nonempty_single_tensor (T := D.familyTensor) rfl x y

/-- The glued extension is a fusion category. -/
theorem isFusion_total (hC : IsFusion k C.carrier) : IsFusion k (D.total hC).carrier :=
  have := D.gluingData.isFusion_total hC (D.gluingData.nonempty_rigidCategory_total hC)
  have h : IsTensorEquivalent k D.Glued D.gluingData.Total :=
    ⟨D.toGluing, inferInstance, D.isTensorFunctor_toGluing, inferInstance⟩
  h.symm.isFusion

end Published5.ExtensionData

end
