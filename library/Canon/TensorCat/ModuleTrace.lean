/-
Module traces on module categories over pivotal categories.
-/
import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Module traces

A module trace on a module category over a pivotal category assigns to every endomorphism a
scalar, cyclically and non-degenerately, so that the scalar of an endomorphism of `X ⊙ₗ m` is
that of its partial trace over `X`.

* `TensorCat.actionPartialTrace f`: the partial trace of `f : X ⊙ₗ m ⟶ X ⊙ₗ m` over `X`.
* `TensorCat.ModuleTrace k C M`: module traces on `M`.
-/

universe w v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction PivotalCategoryB

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- The partial trace over `X` of an endomorphism `f` of `X ⊙ₗ m`: the strand `X` is closed on
the left, by the coevaluation given by the pivotal structure and the evaluation of `X`. -/
def actionPartialTrace {X : C} {m : M} (f : X ⊙ₗ m ⟶ X ⊙ₗ m) : m ⟶ m :=
  (λₗ m).inv ≫
    (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv) ⊵ₗ m ≫
      (αₗ (Xᘁ : C) X m).hom ≫ (Xᘁ : C) ⊴ₗ f ≫ (αₗ (Xᘁ : C) X m).inv ≫
        ε_ X (Xᘁ : C) ⊵ₗ m ≫ (λₗ m).hom

/-- A **module trace** on a left module category `M` over a pivotal category `C`: linear maps
`Θ_m : End m → k` that are cyclic, give non-degenerate pairings of `m ⟶ n` with `n ⟶ m`, and
send an endomorphism of `X ⊙ₗ m` to the value at its partial trace over `X`.

See more: kmrs-domain-walls-between p.21
Convention: the module category is any linear category with an action, the source's being finite semisimple; non-degeneracy is asked in the first argument of the pairing, which by cyclicity gives it in the second. -/
structure ModuleTrace (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] (M : Type u₂)
    [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M] where
  /-- The trace of the endomorphisms of each object. -/
  tr (m : M) : (m ⟶ m) →ₗ[k] k
  /-- The trace is cyclic. -/
  tr_comm {m n : M} (f : m ⟶ n) (g : n ⟶ m) : tr m (f ≫ g) = tr n (g ≫ f)
  /-- The pairing is non-degenerate. -/
  nondegenerate {m n : M} (f : m ⟶ n) : (∀ g : n ⟶ m, tr m (f ≫ g) = 0) → f = 0
  /-- The trace is compatible with the action through partial traces. -/
  tr_action (X : C) (m : M) (f : X ⊙ₗ m ⟶ X ⊙ₗ m) :
    tr (X ⊙ₗ m) f = tr m (actionPartialTrace f)

end TensorCat
