/-
Tests for the equivariant module of a sheaf.
-/
import Canon.CharacterStack.QCoh.Sanity
import Canon.Lemmas.Published5.SheafEquivalence
import Canon.Published5.EquivariantSheaf.Sanity
import Canon.Published5.SheafModule

/-!
# Tests for the equivariant module of a sheaf

* the module of a sheaf `F` over the point of a homomorphism `σ` is the extension of scalars of the
  equivariant module of `F` along the evaluation at `σ` (`nonempty_module_iso`);
* the equivariant module of the sheaf of an equivariant module `M` is `M`, with its action of the
  group scheme, and this is natural in `M` (`nonempty_toSheaf_comp_ofSheaf_iso`);
* the equivariant module of the structure sheaf is the ring of functions on the representation
  variety, on which the group scheme acts by conjugation (`nonempty_ofSheaf_structureSheaf_iso`).
-/

namespace Published5.EquivariantModule

noncomputable section

open AffineGroup CategoryTheory CharacterStack TensorProduct

universe u

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ] {R : Type u} [CommRing R] [Algebra k R]

/-- The module of a sheaf over the point of a homomorphism `σ` is the extension of scalars of the
equivariant module of the sheaf along the evaluation of functions at `σ`. -/
theorem nonempty_module_iso (F : (HomQuotientStack k H Γ).QCoh) (σ : Γ →* Points k H R) :
    Nonempty (F.module (HomQuotientStack.of (trivialPoint σ)) ≅
      (ModuleCat.extendScalars (HomCoordinateRing.eval σ).toRingHom).obj
        (ModuleCat.of (HomCoordinateRing k H Γ) (ofSheaf.obj F).rep.carrier)) :=
  ⟨(@asIso _ _ _ _ _ (BasedCategory.QCoh.isIso_extendScalars F (HomQuotientStack.ofMap
    (HomCoordinateRing.eval σ) (HomCoordinateRing.map_eval_universal σ)))).symm⟩

/-- The equivariant module of the sheaf of an equivariant module `M` is `M`, naturally in `M`. -/
theorem nonempty_toSheaf_comp_ofSheaf_iso :
    Nonempty (toSheaf ⋙ ofSheaf ≅ 𝟭 (EquivariantModule k H Γ)) := by
  let ε : toSheaf ⋙ ofSheaf ⟶ 𝟭 (EquivariantModule k H Γ) :=
    { app := fun M => ⟨counitApp M, coact_counitApp M⟩
      naturality := fun _ _ α => Subtype.ext (LinearMap.ext (counitApp_map α)) }
  have (M : EquivariantModule k H Γ) : IsIso (ε.app M) :=
    isIso_of_bijective _ (bijective_counitApp M)
  have : IsIso ε := NatIso.isIso_of_isIso_app ε
  exact ⟨asIso ε⟩

variable (k H Γ) in
/-- The equivariant module of the structure sheaf is the ring of functions on the representation
variety. -/
theorem nonempty_ofSheaf_structureSheaf_iso :
    Nonempty (ofSheaf.obj (BasedCategory.QCoh.structureSheaf (HomQuotientStack k H Γ)) ≅
      regular k H Γ) := by
  obtain ⟨e⟩ := nonempty_iso_structureSheaf (k := k) (H := H) (Γ := Γ)
  obtain ⟨e'⟩ := nonempty_toSheaf_comp_ofSheaf_iso (k := k) (H := H) (Γ := Γ)
  exact ⟨ofSheaf.mapIso e ≪≫ e'.app (regular k H Γ)⟩

end

end Published5.EquivariantModule
