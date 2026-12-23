/-
Tests for duality in an equivariantization.
-/
import Canon.Lemmas.TensorCat.EquivariantTrivial
import Canon.Published2.Equivariantization.Rigid
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Tests for duality in an equivariantization

* The equivariantization of a rigid monoidal category is rigid, every dual of an equivariant object
  is isomorphic to the given one, and an equivariant object has a dual only if its underlying object
  has one.
* For a finite dimensional representation `V` over a field `k` the evaluation `V* ⊗ V ⟶ k` is that
  of linear forms on vectors, and the coevaluation `k ⟶ V ⊗ V*` sends `1` to the canonical element.
-/

namespace Published2.Equivariantization.RigidSanity

open CategoryTheory MonoidalCategory TensorCat

universe w v u

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : GroupAction G C} (X : Equivariant T)

/-- Property. The equivariantization of a rigid monoidal category is rigid. -/
theorem nonempty_rigidCategory [RigidCategory C] : Nonempty (RigidCategory (Equivariant T)) :=
  ⟨{ rightDual := fun X => hasRightDual X
     leftDual := fun X => hasLeftDual X }⟩

/-- Property. Every right dual of an equivariant object is isomorphic to the given one. -/
theorem nonempty_iso_rightDual [HasRightDual X.obj] (Y : Equivariant T) (h : ExactPairing X Y) :
    Nonempty (Y ≅ rightDual X) :=
  ⟨rightDualIso h (hasRightDual X).exact⟩

/-- Property. Every left dual of an equivariant object is isomorphic to the given one. -/
theorem nonempty_iso_leftDual [HasLeftDual X.obj] (Y : Equivariant T) (h : ExactPairing Y X) :
    Nonempty (Y ≅ leftDual X) :=
  ⟨leftDualIso h (hasLeftDual X).exact⟩

private theorem nonempty_exactPairing {X Y : Equivariant T} (h : ExactPairing X Y) :
    Nonempty (ExactPairing X.obj Y.obj) :=
  ⟨{ coevaluation' := (η_ X Y).1
     evaluation' := (ε_ X Y).1
     coevaluation_evaluation' := congrArg Subtype.val (ExactPairing.coevaluation_evaluation X Y)
     evaluation_coevaluation' := congrArg Subtype.val (ExactPairing.evaluation_coevaluation X Y) }⟩

/-- Property. An equivariant object has a right dual exactly if its underlying object has one. -/
theorem nonempty_hasRightDual_iff : Nonempty (HasRightDual X) ↔ Nonempty (HasRightDual X.obj) :=
  ⟨fun ⟨h⟩ => (nonempty_exactPairing h.exact).map (@HasRightDual.mk _ _ _ _ _),
    fun ⟨_⟩ => ⟨hasRightDual X⟩⟩

/-- Property. An equivariant object has a left dual exactly if its underlying object has one. -/
theorem nonempty_hasLeftDual_iff : Nonempty (HasLeftDual X) ↔ Nonempty (HasLeftDual X.obj) :=
  ⟨fun ⟨h⟩ => (nonempty_exactPairing h.exact).map (@HasLeftDual.mk _ _ _ _ _),
    fun ⟨_⟩ => ⟨hasLeftDual X⟩⟩

end General

section Transpose

variable {G : Type} [Group G] {C : Type 1} [Category.{0} C] [MonoidalCategory C]
  {T : GroupAction G C} {X Y : Equivariant T}

/-- Property. The transpose of a morphism of equivariant objects for right duals is its transpose in
the given category. -/
theorem rightAdjointMate_val [HasRightDual X.obj] [HasRightDual Y.obj] (f : X ⟶ Y) :
    (@rightAdjointMate _ _ _ X Y (hasRightDual X) (hasRightDual Y) f).1 = rightAdjointMate f.1 :=
  rfl

/-- Property. The transpose of a morphism of equivariant objects for left duals is its transpose in
the given category. -/
theorem leftAdjointMate_val [HasLeftDual X.obj] [HasLeftDual Y.obj] (f : X ⟶ Y) :
    (@leftAdjointMate _ _ _ X Y (hasLeftDual X) (hasLeftDual Y) f).1 = leftAdjointMate f.1 :=
  rfl

end Transpose

section Representations

open TensorProduct

variable {k : Type} [Field k] {G : Type} [Group G]
  (X : Equivariant (GroupAction.trivial G (FGModuleCat.{0} k)))

/-- Value. The evaluation of the right dual of a finite dimensional representation sends the tensor
product of a linear form and a vector to the value of the form at the vector. -/
theorem evaluation_rightDual_tmul (φ : Module.Dual k X.obj) (x : X.obj) :
    (@ExactPairing.evaluation _ _ _ X _ (hasRightDual X).exact).1.hom.hom (φ ⊗ₜ[k] x) = φ x :=
  rfl

/-- Value. The coevaluation of the right dual of a finite dimensional representation sends `1` to
the canonical element of the tensor product of the representation and its dual. -/
theorem coevaluation_rightDual_one :
    (@ExactPairing.coevaluation _ _ _ X _ (hasRightDual X).exact).1.hom.hom (1 : k) =
      coevaluation k X.obj 1 :=
  rfl

/-- Value. If linear forms are taken as the left dual of a vector space, then the evaluation of the
left dual of a finite dimensional representation sends the tensor product of a vector and a linear
form to the value of the form at the vector. -/
theorem evaluation_leftDual_tmul (φ : Module.Dual k X.obj) (x : X.obj) :
    (@ExactPairing.evaluation _ _ _ _ X (@hasLeftDual _ _ _ _ _ _ X
      BraidedCategory.hasLeftDualOfHasRightDual).exact).1.hom.hom (x ⊗ₜ[k] φ) = φ x :=
  rfl

end Representations

end Published2.Equivariantization.RigidSanity
