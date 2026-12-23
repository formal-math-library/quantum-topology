import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Deloop
import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.TensorCat.Basic
import Canon.TensorCat.Suspension
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Statement: the suspension of a braided fusion category is a fusion 2-category
-/

universe w v u

open CategoryTheory MonoidalCategory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TensorCat

variable (k : Type w) [Field k] (B : Type (max u v)) [Category.{v} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

/-- Let `B` be a braided fusion category over an algebraically closed field `k` of characteristic
zero. The braiding makes the delooping of `B` a monoidal 2-category. There are a monoidal
structure on the 2-category of finite semisimple left `B`-module categories and a `k`-linear
equivalence with it of the condensation completion `ΣB` of the delooping, such that: the
structure extends that of the delooping along the inclusion sending the point to `B`, which is the
inclusion into the completion followed by the equivalence; its product is the relative Deligne
product over `B`, through the braiding, and its unit `B` itself; and it is a fusion 2-category,
each of whose objects is a finite direct sum of simple objects.

Catalogue: qt-thm-w-the-suspension-of-a-braided-fusion-category-is-a
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2010), Fusion categories and homotopy theory (the monoidal 2-category of module categories); Douglas, Reutter (2018), Fusion 2-categories and a state-sum invariant for 4-manifolds (statement); Décoppet (2022), Weak fusion 2-categories (proof).
See more: douglas-reutter-fusion-2-categories-4-manifolds p.43
Convention: left `B`-module categories are right ones over `Bᴹᵒᵖ`; condensation completion is by separable monads; each object being a finite sum of simple ones is presemisimplicity; linearity of the equivalence is asked on maps of bimodules as morphisms of `B`. -/
theorem exists_isFusionTwoCategory_suspension [IsAlgClosed k] [CharZero k] [BraidedCategory B]
    [TensorCat.IsFusion k B] :
    haveI := TensorCat.IsLocallyFinite.isIdempotentComplete k B
    haveI : ∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b) := fun _ _ =>
      inferInstanceAs (IsIdempotentComplete B)
    letI : Preadditive Bᴹᵒᵖ := mopPreadditive
    letI : Linear k Bᴹᵒᵖ := mopLinear
    haveI : MonoidalPreadditive Bᴹᵒᵖ := mopMonoidalPreadditive
    haveI : MonoidalLinear k Bᴹᵒᵖ := mopMonoidalLinear
    ∃ (_ : LocallyLinear k (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ))
      (M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ))
      (completion : SeparableMonad (MonoidalSingleObj B) ⥤ᵖ
        SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)
      (d : HigherFusion.DeloopingExtension M),
      completion.IsEquivalence ∧
        (∀ {P Q : SeparableMonad (MonoidalSingleObj B)} {F G : P ⟶ Q} (η θ ζ : F ⟶ G) (c : k),
          (ζ.hom : (F.X : B) ⟶ G.X) = (η.hom : (F.X : B) ⟶ G.X) + c • θ.hom →
            completion.map₂ ζ = completion.map₂ η + c • completion.map₂ θ) ∧
        Nonempty (Bicategory.Equivalence d.extension.toPseudofunctor
          ((HigherFusion.Suspension.completionInclusion B).comp completion)) ∧
        Nonempty (RelativeDeligneTensor M) ∧ IsFusionTwoCategory k M ∧
        Bicategory.Presemisimple k (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ) := sorry

end TensorCat
