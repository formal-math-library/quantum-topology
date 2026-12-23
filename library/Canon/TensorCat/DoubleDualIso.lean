import Canon.TensorCat.Ribbon
import Canon.Lemmas.TensorCat.DrinfeldMorphism
import Mathlib.Data.Sign.Defs

/-!
# The isomorphisms of an object of a ribbon category with its double duals

In a braided monoidal category with duals, capping off a crossing of an object `X` with one of
its two duals gives a morphism from `X` to the double dual on that side.  There are four of
them, one for each side and each of the two crossings, and all are isomorphisms.  A twist `ν`
gives two more, one for each side.

Mathlib's left dual `ᘁX` comes with `ε_ (ᘁX) X : X ⊗ ᘁX ⟶ 𝟙_ C` and
`η_ (ᘁX) X : 𝟙_ C ⟶ ᘁX ⊗ X`; Mathlib's right dual `Xᘁ` comes with
`ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙_ C` and `η_ X Xᘁ : 𝟙_ C ⟶ X ⊗ Xᘁ`.

## Main definitions

* `TensorCat.leftDualLoop X t`, `TensorCat.rightDualLoop X t`: the loop through a crossing `t`
  of `X` with its left dual, respectively its right dual.
* `TensorCat.IsRibbon.doubleDualIso hν a X`: the pair of isomorphisms `X ≅ ᘁ(ᘁX)` and
  `X ≅ (Xᘁ)ᘁ` of index `a`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The loop `X ⟶ ᘁ(ᘁX)` through a crossing `t : ᘁX ⊗ X ⟶ X ⊗ ᘁX` of an object with its left
dual: the coevaluation `𝟙 ⟶ ᘁ(ᘁX) ⊗ ᘁX` of `ᘁX` on the left of `X`, then `t` on the last two
factors, then the evaluation `X ⊗ ᘁX ⟶ 𝟙` of `X` on the last two factors. -/
def leftDualLoop [LeftRigidCategory C] (X : C) (t : (ᘁX : C) ⊗ X ⟶ X ⊗ (ᘁX : C)) :
    X ⟶ (ᘁ(ᘁX : C) : C) :=
  (λ_ X).inv ≫ η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ▷ X ≫ (α_ (ᘁ(ᘁX : C) : C) (ᘁX : C) X).hom ≫
    (ᘁ(ᘁX : C) : C) ◁ t ≫ (ᘁ(ᘁX : C) : C) ◁ ε_ (ᘁX : C) X ≫ (ρ_ (ᘁ(ᘁX : C) : C)).hom

/-- The loop `X ⟶ (Xᘁ)ᘁ` through a crossing `t : X ⊗ Xᘁ ⟶ Xᘁ ⊗ X` of an object with its
right dual: the coevaluation `𝟙 ⟶ Xᘁ ⊗ (Xᘁ)ᘁ` of `Xᘁ` on the right of `X`, then `t` on the
first two factors, then the evaluation `Xᘁ ⊗ X ⟶ 𝟙` of `X` on the first two factors. -/
def rightDualLoop [RightRigidCategory C] (X : C) (t : X ⊗ (Xᘁ : C) ⟶ (Xᘁ : C) ⊗ X) :
    X ⟶ ((Xᘁ : C)ᘁ : C) :=
  (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫
    t ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ ((Xᘁ : C)ᘁ : C)).hom

variable [BraidedCategory C]

section Left

variable [LeftRigidCategory C]

/-- The loop through the braiding of `ᘁX` with `X` is the comparison of the two left duals `X`
and `ᘁ(ᘁX)` of `ᘁX`, the first one by the pairing obtained from the braiding. -/
theorem leftDualLoop_braiding_hom (X : C) :
    leftDualLoop X (β_ (ᘁX : C) X).hom =
      (leftDualIso (BraidedCategory.exactPairing_swap (ᘁX : C) X)
        (inferInstance : ExactPairing (ᘁ(ᘁX : C) : C) (ᘁX : C))).hom := by
  symm
  change (λ_ X).inv ≫ η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ▷ X ≫
    ((ᘁ(ᘁX : C) : C) ◁ 𝟙 (ᘁX : C)) ▷ X ≫ (α_ _ _ _).hom ≫
    (ᘁ(ᘁX : C) : C) ◁ ((β_ (ᘁX : C) X).hom ≫ ε_ (ᘁX : C) X) ≫ (ρ_ _).hom = _
  simp [leftDualLoop]

/-- The loop through the braiding of `ᘁX` with `X` is an isomorphism. -/
instance isIso_leftDualLoop_braiding_hom (X : C) :
    IsIso (leftDualLoop X (β_ (ᘁX : C) X).hom) := by
  rw [leftDualLoop_braiding_hom]
  infer_instance

/-- The loop through the inverse braiding of `X` with `ᘁX` is an isomorphism. -/
instance isIso_leftDualLoop_braiding_inv (X : C) :
    IsIso (leftDualLoop X (β_ X (ᘁX : C)).inv) :=
  @isIso_leftDualLoop_braiding_hom C _ _ (reverseBraiding C) _ X

end Left

section Right

variable [RightRigidCategory C]

/-- The loop through the braiding of `X` with `Xᘁ` is an isomorphism: it is the Drinfeld
morphism. -/
instance isIso_rightDualLoop_braiding_hom (X : C) :
    IsIso (rightDualLoop X (β_ X (Xᘁ : C)).hom) :=
  isIso_drinfeldMorphism X

/-- The loop through the inverse braiding of `Xᘁ` with `X` is an isomorphism. -/
instance isIso_rightDualLoop_braiding_inv (X : C) :
    IsIso (rightDualLoop X (β_ (Xᘁ : C) X).inv) :=
  @isIso_drinfeldMorphism C _ _ (reverseBraiding C) _ X

end Right

/-- The isomorphisms `u_a^2 : X ≅ X∨∨` and `u_a^{-2} : X ≅ ∨∨X` from an object `X` of a ribbon
category to its two double duals, for `a = 1, -1, 0`, as the pair `(u_a^2, u_a^{-2})`.

Here `X∨ = ᘁX` is the dual with evaluation `ev_X : X ⊗ X∨ ⟶ 𝟙` and coevaluation
`coev_X : 𝟙 ⟶ X∨ ⊗ X`, and `∨X = Xᘁ` is the dual with evaluation `ev'_X : ∨X ⊗ X ⟶ 𝟙` and
coevaluation `coev'_X : 𝟙 ⟶ X ⊗ ∨X`, so that `X∨∨ = ᘁ(ᘁX)` and `∨∨X = (Xᘁ)ᘁ`.  With `c` the
braiding and `ν` the twist:
* `u_1^2 = (id ⊗ ev_X) ∘ (id ⊗ c_{X∨,X}) ∘ (coev_{X∨} ⊗ id_X)`, and `u_{-1}^2` is the same
  composite with `(c_{X,X∨})⁻¹` in place of `c_{X∨,X}`;
* `u_1^{-2} = (ev'_X ⊗ id) ∘ (c_{X,∨X} ⊗ id) ∘ (id_X ⊗ coev'_{∨X})`, and `u_{-1}^{-2}` is the
  same composite with `(c_{∨X,X})⁻¹` in place of `c_{X,∨X}`;
* `u_0^2 = u_1^2 ∘ ν_X⁻¹` and `u_0^{-2} = u_1^{-2} ∘ ν_X⁻¹`.

Through `u_0^2` and `u_0^{-2}` the object `X` is identified with `X∨∨` and with `∨∨X`, and
thereby `∨X` with `X∨`.  The hypothesis on `ν` is not used in the construction: it is the
standing assumption of the source, under which `u_0^2 = u_{-1}^2 ∘ ν_X` and
`u_0^{-2} = u_{-1}^{-2} ∘ ν_X` as well.

Convention: the source's right dual `X∨` is Mathlib's left dual `ᘁX`, its left dual `∨X` is Mathlib's right dual `Xᘁ`; its twist `ν` is the inverse of a ribbon structure `θ`, with `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`; no equivalent category is substituted, so `u_0^2`, `u_0^{-2}` are not identities.

See more: lyubashenko-invariants-mcg p.5
See more: lyubashenko-invariants-mcg p.5 -/
noncomputable def IsRibbon.doubleDualIso [RigidCategory C] {ν : 𝟭 C ≅ 𝟭 C}
    (_hν : IsRibbon ν.symm) (a : SignType) (X : C) :
    (X ≅ (ᘁ(ᘁX : C) : C)) × (X ≅ ((Xᘁ : C)ᘁ : C)) :=
  match a with
  | .pos => (asIso (leftDualLoop X (β_ (ᘁX : C) X).hom),
      asIso (rightDualLoop X (β_ X (Xᘁ : C)).hom))
  | .neg => (asIso (leftDualLoop X (β_ X (ᘁX : C)).inv),
      asIso (rightDualLoop X (β_ (Xᘁ : C) X).inv))
  | .zero => ((show X ≅ X from ν.symm.app X) ≪≫ asIso (leftDualLoop X (β_ (ᘁX : C) X).hom),
      (show X ≅ X from ν.symm.app X) ≪≫ asIso (rightDualLoop X (β_ X (Xᘁ : C)).hom))

end TensorCat
