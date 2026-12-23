/-
Tests for the dagger of a full subcategory.
-/
import Canon.Lemmas.TensorCat.KreinSpacePositive
import Canon.Published2.DaggerSubcategory
import Canon.TensorCat.UnitaryModule

/-!
# Tests for the dagger of a full subcategory

The inclusion commutes with the daggers, and this determines the dagger of the subcategory.  An
isomorphism is unitary in the subcategory exactly when it is so in the whole category.  The example
is the category of finite-dimensional Kreĭn spaces with the adjoint for the indefinite forms: on
the Hilbert spaces among them the dagger is positive, on all Kreĭn spaces it is not.
-/

namespace Published2.DaggerSubcategory.Sanity

open CategoryTheory TensorCat

section General

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The inclusion of a full subcategory is a dagger functor. -/
theorem inclusion (P : ObjectProperty C) : @IsDaggerFunctor _ _ _ _ (full P) _ _ _ _ _ P.ι :=
  fun _ _ _ => rfl

/-- An isomorphism is unitary in the subcategory exactly when it is so in the whole category. -/
theorem isUnitary_iff (P : ObjectProperty C) {X Y : P.FullSubcategory} (e : X ≅ Y) :
    (full P).dagger e.hom = e.inv ↔
      DaggerCategory.dagger (P.ι.mapIso e).hom = (P.ι.mapIso e).inv :=
  ⟨congrArg InducedCategory.Hom.hom, ObjectProperty.hom_ext P⟩

/-- No other dagger of the subcategory makes the inclusion a dagger functor. -/
theorem unique (P : ObjectProperty C) (d : DaggerCategory P.FullSubcategory)
    (h : @IsDaggerFunctor _ _ _ _ d _ _ _ _ _ P.ι) : d = full P := by
  obtain ⟨f, h₁, h₂⟩ := d
  have key : @f = @(full P).dagger := by
    funext X Y
    exact LinearMap.ext fun g => ObjectProperty.hom_ext P (h g)
  subst key
  rfl

end General

section Krein

attribute [local instance] KreinSpace.indefiniteDagger

/-- On the Kreĭn spaces with trivial symmetry the inherited dagger is the adjoint of linear maps
between Hilbert spaces. -/
theorem full_definite (X Y : KreinSpace.definite.FullSubcategory) (f : X ⟶ Y) :
    ((full KreinSpace.definite).dagger f).hom =
      LinearMap.adjoint (show X.obj →ₗ[ℂ] Y.obj from f.hom) := by
  change KreinSpace.kreinAdjoint f.hom = _
  rw [KreinSpace.kreinAdjoint_apply, show X.obj.symmetry = LinearMap.id from X.property,
    show Y.obj.symmetry = LinearMap.id from Y.property]
  rfl

/-- So it is positive there. -/
theorem eq_zero_of_definite {X Y : KreinSpace.definite.FullSubcategory} (f : X ⟶ Y)
    (h : (full KreinSpace.definite).dagger f ≫ f = 0) : f = 0 :=
  KreinSpace.isUnitaryFusion_definite.eq_zero_of_dagger_comp_self f h

/-- On the full subcategory of all Kreĭn spaces it is not positive. -/
theorem exists_ne_zero_of_top : ∃ (X Y : ObjectProperty.FullSubcategory (C := KreinSpace) ⊤)
    (f : X ⟶ Y), (full ⊤).dagger f ≫ f = 0 ∧ f ≠ 0 := by
  obtain ⟨X, Y, f, hf, h0⟩ := KreinSpace.exists_kreinAdjoint_comp_self_eq_zero_and_ne_zero
  exact ⟨⟨X, trivial⟩, ⟨Y, trivial⟩, ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf,
    fun h => h0 (congrArg InducedCategory.Hom.hom h)⟩

end Krein

end Published2.DaggerSubcategory.Sanity
