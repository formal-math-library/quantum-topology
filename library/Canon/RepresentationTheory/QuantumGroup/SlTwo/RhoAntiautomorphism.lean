/-
The linear antiautomorphism `ρ` of the quantum group of `sl₂` over `ℚ(q)`.
-/
import Canon.RepresentationTheory.QuantumGroup.SlTwo.TauAntiautomorphism
import Canon.Lemmas.QuantumGroup.RhoExistence

/-!
# The antiautomorphism `ρ` of `U_q(sl₂)`

Let `U` be the quantum group of `sl₂` over the field `ℚ(q)`, with generators `E`, `F`, `K` and
`K⁻¹`. Lauda's `ρ` is the bijection of `U` that is additive, linear over `ℚ(q)`, reverses
products, and takes the values `q K F`, `q K⁻¹ E` and `K` on `E`, `F` and `K`.

## Main definitions

* `QuantumGroup.Uqsl2.IsRhoAntiautomorphism ρ`: the map `ρ` of `U` has the properties that
  determine Lauda's `ρ`.
* `QuantumGroup.Uqsl2.rho`: the antiautomorphism `ρ` of `U`.

## Main results

* `QuantumGroup.Uqsl2.existsUnique_isRhoAntiautomorphism`: exactly one map has these properties.
  It is built from the presentation of `U` in `Canon.Lemmas.QuantumGroup.RhoExistence`, where the
  uniqueness is proved too.

That `ρ` is an involution, and its relation to the antiautomorphism `τ`, are proved in
`Canon.RepresentationTheory.QuantumGroup.SlTwo.RhoAntiautomorphism.Sanity`.
-/

noncomputable section

namespace QuantumGroup

namespace Uqsl2

/-- The properties that determine the antiautomorphism `ρ`: a map `ρ` of the quantum group `U` of
`sl₂` over `ℚ(q)` to itself is bijective and additive, linear over `ℚ(q)`, so `ρ (f x) = f ρ x`,
reverses products, `ρ (x y) = ρ y * ρ x`, and takes the values `ρ E = q K F`, `ρ F = q K⁻¹ E`
and `ρ K = K` on the generators. -/
def IsRhoAntiautomorphism (ρ : Uqsl2 indeterminate → Uqsl2 indeterminate) : Prop :=
  Function.Bijective ρ ∧ (∀ x y, ρ (x + y) = ρ x + ρ y) ∧
    (∀ (f : RatFunc ℚ) (x : Uqsl2 indeterminate), ρ (f • x) = f • ρ x) ∧
    (∀ x y, ρ (x * y) = ρ y * ρ x) ∧
    ρ (UqAt.gen _ 1 indeterminate (.E ())) = (RatFunc.X : RatFunc ℚ) •
      (UqAt.gen _ 1 indeterminate (.K ()) * UqAt.gen _ 1 indeterminate (.F ())) ∧
    ρ (UqAt.gen _ 1 indeterminate (.F ())) = (RatFunc.X : RatFunc ℚ) •
      (UqAt.gen _ 1 indeterminate (.Kinv ()) * UqAt.gen _ 1 indeterminate (.E ())) ∧
    ρ (UqAt.gen _ 1 indeterminate (.K ())) = UqAt.gen _ 1 indeterminate (.K ())

namespace IsRhoAntiautomorphism

variable {ρ : Uqsl2 indeterminate → Uqsl2 indeterminate} (h : IsRhoAntiautomorphism ρ)

include h

theorem bijective : Function.Bijective ρ :=
  h.1

theorem map_add (x y : Uqsl2 indeterminate) : ρ (x + y) = ρ x + ρ y :=
  h.2.1 x y

theorem map_smul (f : RatFunc ℚ) (x : Uqsl2 indeterminate) : ρ (f • x) = f • ρ x :=
  h.2.2.1 f x

theorem map_mul (x y : Uqsl2 indeterminate) : ρ (x * y) = ρ y * ρ x :=
  h.2.2.2.1 x y

theorem map_E : ρ (UqAt.gen _ 1 indeterminate (.E ())) = (RatFunc.X : RatFunc ℚ) •
    (UqAt.gen _ 1 indeterminate (.K ()) * UqAt.gen _ 1 indeterminate (.F ())) :=
  h.2.2.2.2.1

theorem map_F : ρ (UqAt.gen _ 1 indeterminate (.F ())) = (RatFunc.X : RatFunc ℚ) •
    (UqAt.gen _ 1 indeterminate (.Kinv ()) * UqAt.gen _ 1 indeterminate (.E ())) :=
  h.2.2.2.2.2.1

theorem map_K : ρ (UqAt.gen _ 1 indeterminate (.K ())) = UqAt.gen _ 1 indeterminate (.K ()) :=
  h.2.2.2.2.2.2

end IsRhoAntiautomorphism

/-- Exactly one map has the properties of `IsRhoAntiautomorphism`. It exists because the values
on the generators satisfy the relations of the opposite algebra, and the map so obtained is its
own inverse; it is the only one because `E`, `F`, `K` and `K⁻¹` generate `U`. -/
theorem existsUnique_isRhoAntiautomorphism : ∃! ρ, IsRhoAntiautomorphism ρ :=
  Rho.existsUnique_bijective_linear_antihom

/-- The antiautomorphism `ρ` of the quantum group `U` of `sl₂` over `ℚ(q)`: the map of `U` to
`U` with reversed multiplication that is bijective, additive, linear over `ℚ(q)` and
product-reversing, and takes the values `q K F`, `q K⁻¹ E` and `K` on `E`, `F` and `K`. Exactly
one map has these properties (`existsUnique_isRhoAntiautomorphism`), and `rho` is that map. It is
an involution, and it is the composite of the antilinear antiautomorphism `τ` with the bar
involution.

See more: lauda-categorification-quantum-sl2 p.9
Convention: the passage to the opposite algebra is the reversal of the products, so the values of `ρ` are taken in `U` itself; `ρ` is taken from the proof that exactly one map has the listed properties. -/
def rho : Uqsl2 indeterminate → Uqsl2 indeterminate :=
  Exists.choose existsUnique_isRhoAntiautomorphism

end Uqsl2

end QuantumGroup
