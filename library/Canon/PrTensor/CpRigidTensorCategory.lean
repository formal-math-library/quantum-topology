/-
Cp-rigid tensor categories, under the name that Brochier, Jordan and Snyder give them.
-/
import Canon.PrTensor.CompactProjective
import Canon.PrTensor.TensorCategory
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Cp-rigid tensor categories

* `PrTensor.IsCpRigidTensorCategory k A`: the monoidal `k`-linear category `A` is a cp-rigid
  tensor category: a tensor category with enough compact projectives in which every compact
  projective object has a left dual and a right dual.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

/-- A monoidal `k`-linear category `A` is a cp-rigid tensor category when it is a tensor
category in the presentable setting, it has enough compact projectives, and every compact
projective object of `A` has a left dual and a right dual. Being a tensor category, that is
locally presentable with a tensor product that is linear and cocontinuous in each variable,
is part of the condition. Objects that are not compact projective need not have duals.

Convention: of the three conditions that the cited definition-proposition proves equivalent for a tensor category with enough compact projectives, the first is taken as the definition, both duals for every compact projective object; the other two are not restated

See more: brochier-jordan-snyder-dualizability p.5
See more: brochier-jordan-snyder-dualizability p.44
See more: brochier-jordan-snyder-dualizability p.5 -/
def IsCpRigidTensorCategory (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] : Prop :=
  IsTensorCategory k A ∧ HasEnoughCompactProjectives k A ∧
    ∀ c : A, IsCompactProjective k c → Nonempty (HasLeftDual c) ∧ Nonempty (HasRightDual c)

end PrTensor
