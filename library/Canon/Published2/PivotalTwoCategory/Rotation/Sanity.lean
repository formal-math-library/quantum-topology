/-
Tests for rotations of 1-morphisms in a pivotal 2-category.
-/
import Canon.Lemmas.Bicategory.ActionDeloopPivotal
import Canon.Published2.PivotalTwoCategory.Rotation

/-!
# Tests for rotations of 1-morphisms

Every 1-morphism has a rotation, and it is unique up to isomorphism. In the pivotal 2-category of a
group `Q` acting on a group `A`, whose objects are the elements of `Q`, the rotation of a 1-morphism
with the target `z` is its image under the inverse of `z`.
-/

namespace Published2.PivotalTwoCategory.RotationSanity

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P) {A X Y : B}

/-- Every 1-morphism has a rotation. -/
theorem nonempty_rotation (f : M.tensorObj A X ⟶ Y) : Nonempty (Rotation V f) :=
  haveI : (bendRight V (M.tensorObj (V.dualObj Y) A) X).IsEquivalence := V.isEquivalence_bendDual _ X
  ⟨_, (bendRight V (M.tensorObj (V.dualObj Y) A) X).objObjPreimageIso _⟩

/-- The rotation of a 1-morphism is unique up to isomorphism. -/
theorem nonempty_iso {f : M.tensorObj A X ⟶ Y} (r r' : Rotation V f) : Nonempty (r.hom ≅ r'.hom) :=
  haveI : (bendRight V (M.tensorObj (V.dualObj Y) A) X).IsEquivalence := V.isEquivalence_bendDual _ X
  ⟨(bendRight V (M.tensorObj (V.dualObj Y) A) X).preimageIso (r.iso ≪≫ r'.iso.symm)⟩

end General

section Example

open ActionDeloop

/-- The rotation of a 1-morphism with the target `z` is its image under the inverse of `z`. -/
theorem hom_elt {Q A K : Type} [AddCommGroup A] [CommMonoid K] [Group Q] (D : TensorData Q A K)
    {x y z : Obj Q A K} (f : (monoidal D).tensorObj x y ⟶ z) (r : Rotation (onePivotal D) f) :
    Hom.elt r.hom = D.act z.as⁻¹ (Hom.elt f) := by
  have h := elt₁_eq_of_hom₂ r.iso.hom
  have he (x : Obj Q A K) : Hom.elt (evaluation (onePivotal D) x) = 0 :=
    (comp_elt₁ _ _).trans (by rw [eqToHom_elt₁, zero_add]; rfl)
  have h' : Hom.elt r.hom = D.act ((onePivotal D).dualObj z).as (Hom.elt f) := by
    simpa [bendRight, bendLeft, postcomp, he] using h
  exact h'

end Example

end Published2.PivotalTwoCategory.RotationSanity
