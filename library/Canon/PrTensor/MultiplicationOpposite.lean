/-
The multiplication opposite of a tensor category in the presentable setting.
-/
import Canon.Lemmas.PrTensor.ReverseMonoidal
import Canon.PrTensor.Cells

/-!
# The multiplication opposite of a tensor category

Brochier, Jordan and Snyder attach to a tensor category `C` its multiplication opposite
`C^mop`: the same category with the tensor product taken in the other order and with the
inverse associativity constraint. A right module category over `C` is a left module category
over `C^mop`, and a `C`–`D`-bimodule category is a left module category over the product of
`C` and `D^mop`.

* `PrTensor.TensCat.mulOpposite C`: the multiplication opposite of `C`.
* `PrTensor.TensCat.toMulOpposite C`: the identity functor, from `C` to its multiplication
  opposite.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

namespace TensCat

variable {k : Type u} [Field k]

/-- The multiplication opposite `C^mop` of a tensor category `C`: the tensor category with
the same underlying linear category as `C`, in which

* the tensor product of `x` and `y` is `y ⊗ x`, on objects and on morphisms;
* the unit object is the unit object of `C`;
* the associativity constraint at `x`, `y`, `z`, a morphism from `z ⊗ (y ⊗ x)` to
  `(z ⊗ y) ⊗ x`, is the inverse of the associativity constraint of `C` at `z`, `y`, `x`;
* the left unit constraint at `x`, a morphism from `x ⊗ 𝟙` to `x`, is the right unit
  constraint of `C`, and the right unit constraint at `x` is the left unit constraint of `C`.

It is again a tensor category in the presentable setting: its tensor product is linear and
preserves small colimits in each variable, since that of `C` does.

See more: brochier-jordan-snyder-dualizability p.25
See more: brochier-jordan-snyder-dualizability p.25
Convention: tensor categories are those of the source, in the presentable setting (`PrTensor.TensCat`); the objects and morphisms of `C^mop` are those of `C` themselves, so `C^mop` is not Mathlib's monoidal opposite, which is a copy of the category, but is monoidally equivalent to it. -/
def mulOpposite (C : TensCat k) : TensCat k where
  carrier := C.carrier
  monoidal := PrTensorLemmas.reverseMonoidal C.carrier
  isPrTensor := PrTensorLemmas.isPrTensor_reverseMonoidal k C.isPrTensor

/-- The identity functor from a tensor category to its multiplication opposite: it regards
an object or a morphism of `C` as one of `C^mop`. -/
def toMulOpposite (C : TensCat k) : C.carrier ⥤ C.mulOpposite.carrier :=
  𝟭 C.carrier

end TensCat

end PrTensor
