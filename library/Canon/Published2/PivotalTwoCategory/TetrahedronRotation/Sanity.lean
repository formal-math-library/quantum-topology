/-
Tests for the rotation of a tetrahedron in a pivotal 2-category.
-/
import Canon.Lemmas.Bicategory.ActionDeloopPivotal
import Canon.Published2.PivotalTwoCategory.TetrahedronRotation

/-!
# Tests for the rotation of a tetrahedron

In the pivotal 2-category of a group acting on two groups the rotation is given by a formula.
-/

namespace Published2.PivotalTwoCategory.TetrahedronRotationSanity

open CategoryTheory Bicategory SemistrictMonoidal ActionDeloop DouglasReutter

universe w' w v u

section Linear

variable {k : Type w'} [Field k] {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {M : SemistrictMonoidal B}
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} {V : Pivotal P}

include h

private theorem bendRight_map {A X : B} {f g : A ⟶ V.dualObj X} (s : k) (η θ : f ⟶ g) :
    (bendRight V A X).map (η + s • θ) = (bendRight V A X).map η + s • (bendRight V A X).map θ := by
  have := h.locallyLinear
  simp only [bendRight, postcomp, Functor.comp_map, h.tensorRight_map_add, h.tensorRight_map_smul,
    LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight]
  rfl

private theorem bendLeft_map {A X : B} {f g : A ⟶ X} (s : k) (η θ : f ⟶ g) :
    (bendLeft V A X).map (η + s • θ) = (bendLeft V A X).map η + s • (bendLeft V A X).map θ := by
  have := h.locallyLinear
  simp only [bendLeft, postcomp, Functor.comp_map, h.tensorLeft_map_add, h.tensorLeft_map_smul,
    LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight]
  rfl

/-- In a prefusion 2-category the rotation is an isomorphism of vector spaces. -/
theorem map_add_smul {A X C D E F : B} {t₀₂₃ : M.tensorObj D C ⟶ F} {t₁₂₃ : M.tensorObj X C ⟶ E}
    {t₀₁₃ : M.tensorObj A E ⟶ F} (t₀₁₂ : M.tensorObj A X ⟶ D) (r₀₂₃ : Rotation V t₀₂₃)
    (r₀₁₃ : Rotation V t₀₁₃) (r₁₂₃ : Rotation V t₁₂₃) (s : k)
    (α β : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    tetrahedronRotation t₀₁₂ r₀₂₃ r₀₁₃ r₁₂₃ (α + s • β) =
      tetrahedronRotation t₀₁₂ r₀₂₃ r₀₁₃ r₁₂₃ α + s • tetrahedronRotation t₀₁₂ r₀₂₃ r₀₁₃ r₁₂₃ β := by
  have := h.locallyLinear
  have : (bendRight V (M.tensorObj (V.dualObj F) (M.tensorObj A X)) C).IsEquivalence :=
    V.isEquivalence_bendDual _ C
  have key (γ) := Rotation.bendRight_map_homEquiv (r₀₁₃.assocRight r₁₂₃) (r₀₂₃.assocLeft t₀₁₂)
    (eqToHom (M.tensorObj_assoc A X C) ◁ γ)
  refine (bendRight V (M.tensorObj (V.dualObj F) (M.tensorObj A X)) C).map_injective
    ((key _).trans (Eq.trans ?_ (bendRight_map h s _ _).symm))
  refine Eq.trans ?_ (congrArg₂ (· + s • ·) (key α) (key β)).symm
  rw [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul, bendLeft_map h,
    LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]

end Linear

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K]

private theorem eqToIso_elt {x y : Obj Q A K} {f g : x ⟶ y} (h : f = g) :
    Hom₂.elt (eqToIso h).hom = 1 :=
  eqToHom_elt h

private theorem whiskerLeftIso_elt {x y z : Obj Q A K} (f : x ⟶ y) {g h : y ⟶ z} (e : g ≅ h) :
    Hom₂.elt (whiskerLeftIso f e).hom = Hom₂.elt e.hom :=
  whiskerLeft_elt f e.hom

private theorem whiskerRightIso_elt {x y z : Obj Q A K} {g h : x ⟶ y} (e : g ≅ h) (f : y ⟶ z) :
    Hom₂.elt (whiskerRightIso e f).hom = Hom₂.elt e.hom :=
  whiskerRight_elt e.hom f

variable [Group Q] (D : TensorData Q A K) {a x c d e f : Obj Q A K}
  {t₀₂₃ : (monoidal D).tensorObj d c ⟶ f} {t₁₂₃ : (monoidal D).tensorObj x c ⟶ e}
  {t₀₁₃ : (monoidal D).tensorObj a e ⟶ f}

private theorem assocLeft_iso_elt (t₀₁₂ : (monoidal D).tensorObj a x ⟶ d)
    (r₀₂₃ : Rotation (onePivotal D) t₀₂₃) :
    Hom₂.elt (r₀₂₃.assocLeft t₀₁₂).iso.hom = 1 * (Hom₂.elt r₀₂₃.iso.hom * 1) :=
  congrArg₂ _ (eqToIso_elt _) (congrArg₂ _ (whiskerLeftIso_elt _ _) (eqToIso_elt _))

private theorem assocRight_iso_elt (r₀₁₃ : Rotation (onePivotal D) t₀₁₃)
    (r₁₂₃ : Rotation (onePivotal D) t₁₂₃) :
    Hom₂.elt (r₀₁₃.assocRight r₁₂₃).iso.hom = 1 * (Hom₂.elt r₁₂₃.iso.hom * (1 *
      (↑(D.c (Hom.elt r₀₁₃.hom) (Hom.elt t₁₂₃))⁻¹ * (1 * (Hom₂.elt r₀₁₃.iso.hom * 1))))) :=
  congrArg₂ _ (eqToIso_elt _) (congrArg₂ _ (whiskerLeftIso_elt _ _)
    (congrArg₂ _ (eqToIso_elt _) (congrArg₂ _ (monoidal_interchange_inv_elt D _ _)
      (congrArg₂ _ (eqToIso_elt _) (congrArg₂ _ (whiskerLeftIso_elt _ _) (eqToIso_elt _))))))

/-- The value of the rotation. -/
theorem twist_elt (t₀₁₂ : (monoidal D).tensorObj a x ⟶ d) (r₀₂₃ : Rotation (onePivotal D) t₀₂₃)
    (r₀₁₃ : Rotation (onePivotal D) t₀₁₃) (r₁₂₃ : Rotation (onePivotal D) t₁₂₃)
    (α : assocRight (monoidal D) t₁₂₃ t₀₁₃ ⟶ assocLeft (monoidal D) t₀₁₂ t₀₂₃) :
    D.twist c.as (Hom₂.elt (tetrahedronRotation t₀₁₂ r₀₂₃ r₀₁₃ r₁₂₃ α)) * Hom₂.elt r₀₂₃.iso.hom =
      Hom₂.elt r₁₂₃.iso.hom * ↑(D.c (Hom.elt r₀₁₃.hom) (Hom.elt t₁₂₃))⁻¹ * Hom₂.elt r₀₁₃.iso.hom *
        Hom₂.elt α := by
  have h : D.twist c.as (Hom₂.elt (tetrahedronRotation t₀₁₂ r₀₂₃ r₀₁₃ r₁₂₃ α)) =
      Hom₂.elt (r₀₁₃.assocRight r₁₂₃).iso.hom *
        (Hom₂.elt α * Hom₂.elt (r₀₂₃.assocLeft t₀₁₂).iso.inv) :=
    congrArg Hom₂.elt (Rotation.bendRight_map_homEquiv (r₀₁₃.assocRight r₁₂₃)
      (r₀₂₃.assocLeft t₀₁₂) (eqToHom ((monoidal D).tensorObj_assoc a x c) ◁ α))
  have h' := hom_elt_mul_inv_elt (r₀₂₃.assocLeft t₀₁₂).iso
  rw [assocLeft_iso_elt, one_mul, mul_one] at h'
  rw [h, assocRight_iso_elt, mul_assoc, mul_assoc (Hom₂.elt α), mul_comm _ (Hom₂.elt r₀₂₃.iso.hom), h']
  simp [mul_assoc]

end Published2.PivotalTwoCategory.TetrahedronRotationSanity
