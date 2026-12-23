/-
Tests of the extension data of a central extension.
-/
import Canon.Lemmas.FurtherNotions.TensorCat.InvertibleModuleCategory
import Canon.Lemmas.Published5.QuarterCentral
import Canon.Published5.CentralExtension
import Canon.Published5.ExtensionData.Sanity
import Canon.Published5.GluedExtension.Sanity

/-!
# Tests of the extension data of a central extension

The data of an extension `E` with a central structure embed into `E`, with the tensor product of
`E`, and they glue to `E`. Their components are invertible module categories over `C`, and as
bimodule categories they are the components of `E`. For the vector spaces graded by `ℤ/4`, which
extend those graded by `ℤ/2`, the product of the odd objects is computed.
-/

noncomputable section

namespace Published5.CentralStructure

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type w} [Group G] {E : GradedExtension C G} (s : CentralStructure E.incl)

/-- The components of the data are the homogeneous parts of the extension, with its tensor
product. -/
theorem exists_embedding :
    ∃ J : ∀ g, (s.extensionData.component g).carrier ⥤ E.total.carrier,
      (∀ g, (J g).Full ∧ (J g).Faithful ∧
        ∀ X, (J g).essImage X ↔ E.grading.component g X) ∧
      (∀ c : C.carrier,
        Nonempty ((J 1).obj (s.extensionData.unit.toFunctor.obj c) ≅ E.incl.obj c)) ∧
      ∀ (g h : G) (x : (s.extensionData.component g).carrier)
        (y : (s.extensionData.component h).carrier),
        Nonempty ((J (g * h)).obj (((s.extensionData.product rfl).functor.functor.obj x).obj y) ≅
          (J g).obj x ⊗ (J h).obj y) :=
  ⟨fun g => (E.grading.component g).ι,
    fun g => ⟨ObjectProperty.full_ι _, ObjectProperty.faithful_ι _,
      fun X => ⟨fun ⟨Y, ⟨e⟩⟩ => (E.grading.component g).prop_of_iso e Y.property,
        fun h => ⟨⟨X, h⟩, ⟨Iso.refl _⟩⟩⟩⟩,
    fun _ => ⟨Iso.refl _⟩, fun _ _ _ _ => ⟨Iso.refl _⟩⟩

/-- The components, as bimodule categories, are those of the extension. -/
theorem exists_isEquivalence_component (g : G) :
    ∃ F : s.extensionData.component g ⟶ E.component g, F.toFunctor.IsEquivalence :=
  ⟨s.toComponent g, isEquivalence_toComponentFunctor E g⟩

/-- The components are invertible module categories over `C`. -/
theorem exists_isInvertible_component [IsSemisimple C.carrier] (g : G) :
    ∃ M : SemisimpleModuleCat k C,
      @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M ∧
        ∃ F : s.extensionData.component g ⟶ M.revBimod, F.toFunctor.IsEquivalence :=
  ⟨moduleComponent E g,
    (@FurtherNotions.isInvertible_iff_exists_bimodule k _ C (reverseBraiding C.carrier) _
      (moduleComponent E g)).2 (s.extensionData.isInvertible_component g), 𝟙 _,
    inferInstanceAs (𝟭 (E.component g).carrier).IsEquivalence⟩

/-- Their products are products of module categories over `C`. -/
theorem isModuleComposite_product {g h m : G} (p : g * h = m) :
    @SemisimpleModuleCat.IsModuleComposite k _ C (reverseBraiding C.carrier) (moduleComponent E g)
      (moduleComponent E h) (moduleComponent E m) (s.extensionData.product p) :=
  (s.moduleProduct p).2

section Glued

variable [Finite G]

/-- The data glue to the extension. -/
theorem exists_equivalence_extensionData :
    ∃ (F : s.extensionData.Glued ⥤ E.total.carrier) (_ : F.Monoidal),
      IsTensorFunctor k F ∧ F.IsEquivalence ∧
        (∀ (g : G) (X : s.extensionData.Glued), (∀ h, g ≠ h → IsZero (X h)) →
          E.grading.component g (F.obj X)) ∧
        ∃ α : s.extensionData.inclusion ⋙ F ≅ E.incl, NatTrans.IsMonoidal α.hom :=
  ExtensionData.exists_equivalence_ofExtension E

end Glued

section Example

open groupCohomology FurtherTheory.QuarterTwist QuarterCentral

attribute [local instance] braidedBase

/-- In the vector spaces graded by `ℤ/4` the object of degree one is odd, and its square is the
object of degree two, which comes from the vector spaces graded by `ℤ/2`. -/
theorem exists_odd_square :
    ∃ x : (centralStructure.extensionData.component (.ofAdd 1)).carrier,
      Nonempty (((centralStructure.extensionData.product
          (by decide : Multiplicative.ofAdd (1 : ZMod 2) * .ofAdd 1 = 1)).functor.functor.obj x).obj
            x ≅
        centralStructure.extensionData.unit.toFunctor.obj
          (VecG.single ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) (.ofAdd 1))) :=
  ⟨⟨VecG.single ℂ (1 : mulCocycles₃ Z4 ℂˣ) (.ofAdd 1),
      fun _ => (by decide : parity (.ofAdd 1) = .ofAdd 1)⟩,
    ⟨ObjectProperty.isoMk _ (VecG.monoIso (Equiv.prodPUnit PUnit)
      (fun _ => (by decide : double.1 (.ofAdd 1) = .ofAdd 1 * .ofAdd 1)) fun _ => 1)⟩⟩

end Example

end Published5.CentralStructure

end
