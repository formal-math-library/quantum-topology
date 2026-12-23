/-
Tests of the grading of the glued extension.
-/
import Canon.Lemmas.Published5.ConstantExtension
import Canon.Lemmas.TensorCat.SubcategoryModels
import Canon.Published5.GluedGrading
import Canon.TensorCat.TC.Vect

/-!
# Tests of the grading of the glued extension

* `component_grading_iff`, `isEquivalence_lift_single`: the component of degree `g` is the bimodule
  category of degree `g` of the data.
* `component_one_grading_iff`: the component of degree one is `C`, embedded in the extension.
* `isFaithful_grading_iff`: the grading is faithful when no bimodule category of the data is zero.
* `component_grading_constant_iff`: a value for the sum of copies of the category of vector spaces.
* `not_component_grading_constant`: an object without a degree.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G] [Finite G]

namespace ExtensionData

section

variable (D : ExtensionData C G)

/-- The functor that places an object of the bimodule category of degree `g` in degree `g`. -/
abbrev place (g : G) : (D.component g).carrier ⥤ D.Glued :=
  single (fun h => (D.component h).carrier) g

/-- An object placed in degree `g` has degree `g`. -/
theorem component_grading_place (g : G) (m : (D.component g).carrier) :
    D.grading.component g ((D.place g).obj m) :=
  fun _ p => isZero_single (M := fun h => (D.component h).carrier) p.symm m

/-- The objects of degree `g` are the objects of the bimodule category of degree `g`, placed in this
degree. -/
theorem component_grading_iff (g : G) (X : D.Glued) :
    D.grading.component g X ↔ ∃ m : (D.component g).carrier, Nonempty (X ≅ (D.place g).obj m) :=
  ⟨fun h => ⟨X g, ⟨isoSingle (Iso.refl _) fun a p => h a p.symm⟩⟩, fun ⟨m, ⟨e⟩⟩ =>
    have := D.grading.isClosedUnderIsomorphisms g
    (D.grading.component g).prop_of_iso e.symm (D.component_grading_place g m)⟩

/-- The component of degree `g` is the bimodule category of degree `g` of the data. -/
theorem isEquivalence_lift_place (g : G) :
    ((D.grading.component g).lift (D.place g) (D.component_grading_place g)).IsEquivalence :=
  have h := singleFullyFaithful (fun h => (D.component h).carrier) g
  have : (D.place g).Full := h.full
  have : (D.place g).Faithful := h.faithful
  { faithful := inferInstance
    full := inferInstance
    essSurj := ⟨fun X => by
      obtain ⟨m, ⟨e⟩⟩ := (D.component_grading_iff g X.obj).1 X.property
      exact ⟨m, ⟨(D.grading.component g).isoMk e.symm⟩⟩⟩ }

/-- The component of degree one is the category `C`, embedded in the extension. -/
theorem component_one_grading_iff (X : D.Glued) :
    D.grading.component 1 X ↔ ∃ c : C.carrier, Nonempty (X ≅ D.inclusion.obj c) := by
  have h (c : C.carrier) : D.unit.toFunctor.obj c ≅ c ⊙ₗ D.familyUnit.obj :=
    D.unit.toFunctor.mapIso (ρ_ c).symm ≪≫
      (Functor.LeftLinear.μₗIso D.unit.toFunctor c (𝟙_ C.carrier)).symm
  have := D.unit_isEquivalence
  rw [D.component_grading_iff]
  exact ⟨fun ⟨m, ⟨e⟩⟩ => ⟨_, ⟨e ≪≫ (D.place 1).mapIso
    ((D.unit.toFunctor.objObjPreimageIso m).symm ≪≫ h _)⟩⟩, fun ⟨c, ⟨e⟩⟩ => ⟨_, ⟨e⟩⟩⟩

omit [Finite G] in
/-- A family is zero when all its objects are. -/
theorem isZero_iff (X : D.Glued) :
    IsZero X ↔ ∀ h, IsZero (show (D.component h).carrier from X h) :=
  ⟨fun h g => (IsZero.iff_id_eq_zero _).2 (congrFun (h.eq_of_src (𝟙 X) 0) g), fun h =>
    (IsZero.iff_id_eq_zero X).2 (funext fun g => (h g).eq_of_src _ _)⟩

/-- The grading is faithful when no bimodule category of the data is zero. -/
theorem isFaithful_grading_iff :
    D.grading.IsFaithful ↔ ∀ g, ∃ m : (D.component g).carrier, ¬ IsZero m := by
  refine forall_congr' fun g => ⟨fun ⟨X, hX, h⟩ => ⟨X g, fun h' =>
    h ((D.isZero_iff X).2 fun a => ?_)⟩, fun ⟨m, hm⟩ => ⟨_, D.component_grading_place g m, fun h =>
      hm (((D.isZero_iff _).1 h g).of_iso
        (singleSelf (M := fun h => (D.component h).carrier) m).symm)⟩⟩
  by_cases p : a = g
  · exact p ▸ h'
  · exact hX a p

end

/-- In the direct sum of copies of the category of vector spaces over the rational numbers, one in
degree `1` and one in degree `-1`, the line that is placed in degree `g` has no other degree. -/
theorem component_grading_constant_iff (g h : ℤˣ) :
    (constant (FinTensorCat.vect ℚ) ℤˣ).grading.component h
      (((constant (FinTensorCat.vect ℚ) ℤˣ).place g).obj (𝟙_ (FGModuleCat ℚ))) ↔ g = h :=
  ⟨fun hX => of_not_not fun p => Witnesses.fgModuleCat_not_isZero_unit ((hX g p).of_iso
    (singleSelf (M := fun _ : ℤˣ => FGModuleCat ℚ) (g := g) (𝟙_ (FGModuleCat ℚ))).symm),
    fun p => p ▸ component_grading_place _ g _⟩

/-- In the same category, the sum of a line in degree `1` and a line in degree `-1` has no
degree. -/
theorem not_component_grading_constant (g : ℤˣ) :
    ¬ (constant (FinTensorCat.vect ℚ) ℤˣ).grading.component g fun _ => 𝟙_ (FGModuleCat ℚ) :=
  fun h => Witnesses.fgModuleCat_not_isZero_unit (h (-g) (neg_units_ne_self g))

end ExtensionData

end Published5

end
