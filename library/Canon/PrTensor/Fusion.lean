/-
Semisimplicity with infinite direct sums, and multifusion and fusion categories in the
presentable setting.
-/
import Mathlib.CategoryTheory.Simple
import Mathlib.RingTheory.Finiteness.Defs
import Canon.PrTensor.Basic

/-!
# Fusion categories in the presentable setting

* `PrTensor.IsDirectSumOfSimples X`: `X` is a coproduct of a small family of simple objects.
* `PrTensor.IsPrMultifusion k A`: cp-rigid, every object a direct sum of simple objects,
  finitely many simple objects up to isomorphism, finite-dimensional endomorphisms of the
  unit object.
* `PrTensor.IsPrFusion k A`: multifusion with simple unit object.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

/-- An object is a direct sum of simple objects when it is a coproduct of a small family
of simple objects; the family may be infinite or empty.

See more: brochier-jordan-snyder-dualizability p.26 -/
def IsDirectSumOfSimples {C : Type (u + 1)} [Category.{u} C] [HasZeroMorphisms C] (X : C) :
    Prop :=
  ∃ (ι : Type u) (S : ι → C) (c : Cofan S),
    (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt)

variable (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A]

/-- A multifusion category in the presentable setting: a cp-rigid tensor category in which
every object is a direct sum of simple objects, which has finitely many simple objects up to
isomorphism, that is some finite list of simple objects contains an isomorphic copy of each
simple object, and in which the endomorphisms of the unit object form a finite-dimensional
vector space. The unit object is not required to be simple.

Convention: multifusion is the fusion category of the cited page without the condition on the unit; by the remark there the ind-completion of such a category of the literature is meant, so the endomorphisms of the unit are finite-dimensional, a hypothesis without which dualizability fails

See more: brochier-jordan-snyder-dualizability p.26 -/
def IsPrMultifusion : Prop :=
  IsCpRigid k A ∧ (∀ X : A, IsDirectSumOfSimples X) ∧
    (∃ (n : ℕ) (S : Fin n → A),
      (∀ i, Simple (S i)) ∧ ∀ X : A, Simple X → ∃ i, Nonempty (X ≅ S i)) ∧
    Module.Finite k (End (𝟙_ A))

/-- A fusion category in the presentable setting: a tensor category in the presentable
setting that is a multifusion category in the presentable setting and whose unit object is
simple. So it is a cp-rigid tensor category in which every object is a direct sum of simple
objects, with simple unit object and finitely many simple objects up to isomorphism, and the
endomorphisms of the unit object form a finite-dimensional vector space; they are not
required to be the scalars.

Convention: the cited definition is silent on the size of the morphism spaces; the standard choice of the literature is made, where a fusion category has finite-dimensional morphism spaces: the endomorphisms of the unit are finite-dimensional, not necessarily scalars; the definition is the ind-completed form

See more: brochier-jordan-snyder-dualizability p.26 -/
def IsPrFusion : Prop :=
  IsPrTensor k A ∧ IsPrMultifusion k A ∧ Simple (𝟙_ A)

end PrTensor
