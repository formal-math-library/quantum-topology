/-
The antilinear antiautomorphism `τ` of the quantum group of `sl₂` over `ℚ(q)`.
-/
import Canon.RepresentationTheory.QuantumGroup.Forms.UqAt
import Canon.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.TauExistence

/-!
# The antiautomorphism `τ` of `U_q(sl₂)`

Let `U` be the quantum group of `sl₂` over the field `ℚ(q)`, with generators `E`, `F`, `K` and
`K⁻¹`. Lauda's `τ` is the bijection of `U` that is additive, semilinear for the bar conjugation
`q ↦ q⁻¹` of `ℚ(q)`, reverses products, and takes the values `q F K⁻¹`, `q E K` and `K⁻¹` on
`E`, `F` and `K`.

## Main definitions

* `QuantumGroup.Uqsl2.indeterminate`: the indeterminate `q` as a unit of `ℚ(q)`.
* `QuantumGroup.Uqsl2.IsTauAntiautomorphism τ`: the map `τ` of `U` has the properties that
  determine Lauda's `τ`.
* `QuantumGroup.Uqsl2.tau`: the antiautomorphism `τ` of `U`.

## Main results

* `QuantumGroup.Uqsl2.existsUnique_isTauAntiautomorphism`: exactly one map has these properties.
  It is built from the presentation of `U` in `Canon.Lemmas.QuantumGroup.TauExistence`, where
  the uniqueness is proved as well.

The values of the inverse of `τ` are proved in
`Canon.RepresentationTheory.QuantumGroup.SlTwo.TauAntiautomorphism.Sanity`.
-/

noncomputable section

namespace QuantumGroup

namespace Uqsl2

/-- The indeterminate `q` of the field `ℚ(q)` of rational functions, as a unit. -/
def indeterminate : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The properties that determine the antiautomorphism `τ`: a map `τ` of the quantum group `U` of
`sl₂` over `ℚ(q)` to itself is bijective and additive, antilinear for the bar conjugation
`f ↦ f̄` of `ℚ(q)` that sends `q` to `q⁻¹`, so `τ (f x) = f̄ τ x`, reverses products,
`τ (x y) = τ y * τ x`, and takes the values `τ E = q F K⁻¹`, `τ F = q E K` and `τ K = K⁻¹` on
the generators. -/
def IsTauAntiautomorphism (τ : Uqsl2 indeterminate → Uqsl2 indeterminate) : Prop :=
  Function.Bijective τ ∧ (∀ x y, τ (x + y) = τ x + τ y) ∧
    (∀ (f : RatFunc ℚ) (x : Uqsl2 indeterminate), τ (f • x) = ratFuncBar f • τ x) ∧
    (∀ x y, τ (x * y) = τ y * τ x) ∧
    τ (UqAt.gen _ 1 indeterminate (.E ())) = (RatFunc.X : RatFunc ℚ) •
      (UqAt.gen _ 1 indeterminate (.F ()) * UqAt.gen _ 1 indeterminate (.Kinv ())) ∧
    τ (UqAt.gen _ 1 indeterminate (.F ())) = (RatFunc.X : RatFunc ℚ) •
      (UqAt.gen _ 1 indeterminate (.E ()) * UqAt.gen _ 1 indeterminate (.K ())) ∧
    τ (UqAt.gen _ 1 indeterminate (.K ())) = UqAt.gen _ 1 indeterminate (.Kinv ())

namespace IsTauAntiautomorphism

variable {τ : Uqsl2 indeterminate → Uqsl2 indeterminate} (h : IsTauAntiautomorphism τ)

include h

theorem bijective : Function.Bijective τ :=
  h.1

theorem map_add (x y : Uqsl2 indeterminate) : τ (x + y) = τ x + τ y :=
  h.2.1 x y

theorem map_smul (f : RatFunc ℚ) (x : Uqsl2 indeterminate) : τ (f • x) = ratFuncBar f • τ x :=
  h.2.2.1 f x

theorem map_mul (x y : Uqsl2 indeterminate) : τ (x * y) = τ y * τ x :=
  h.2.2.2.1 x y

theorem map_E : τ (UqAt.gen _ 1 indeterminate (.E ())) = (RatFunc.X : RatFunc ℚ) •
    (UqAt.gen _ 1 indeterminate (.F ()) * UqAt.gen _ 1 indeterminate (.Kinv ())) :=
  h.2.2.2.2.1

theorem map_F : τ (UqAt.gen _ 1 indeterminate (.F ())) = (RatFunc.X : RatFunc ℚ) •
    (UqAt.gen _ 1 indeterminate (.E ()) * UqAt.gen _ 1 indeterminate (.K ())) :=
  h.2.2.2.2.2.1

theorem map_K : τ (UqAt.gen _ 1 indeterminate (.K ())) = UqAt.gen _ 1 indeterminate (.Kinv ()) :=
  h.2.2.2.2.2.2

end IsTauAntiautomorphism

/-- Exactly one map has the properties of `IsTauAntiautomorphism`. It exists because the values
on the generators satisfy the relations of the opposite algebra with the scalars twisted by the
bar conjugation, and the map so obtained has an inverse of the same kind; it is the only one
because a map with these properties sends `1` to `1` and `K⁻¹` to `K`, so two of them agree on
the generators. -/
theorem existsUnique_isTauAntiautomorphism : ∃! τ, IsTauAntiautomorphism τ :=
  Tau.existsUnique_bijective_antilinear_antihom

/-- A map with the properties of `IsTauAntiautomorphism` exists. -/
theorem exists_isTauAntiautomorphism : ∃ τ, IsTauAntiautomorphism τ :=
  existsUnique_isTauAntiautomorphism.exists

/-- The antilinear antiautomorphism `τ` of the quantum group `U` of `sl₂` over `ℚ(q)`: the map of
`U` to `U` with reversed multiplication that is bijective, additive, antilinear for the bar
conjugation of `ℚ(q)` and product-reversing, and takes the values `q F K⁻¹`, `q E K` and `K⁻¹`
on `E`, `F` and `K`. Exactly one map has these properties (`existsUnique_isTauAntiautomorphism`),
and `τ` is that map.

See more: lauda-categorification-quantum-sl2 p.9
Convention: the passage to the opposite algebra is the reversal of the products, so the values of `τ` are taken in `U` itself; `τ` is the one map with the listed properties, taken from the proof `existsUnique_isTauAntiautomorphism` that exactly one such map exists. -/
def tau : Uqsl2 indeterminate → Uqsl2 indeterminate :=
  Exists.choose existsUnique_isTauAntiautomorphism

end Uqsl2

end QuantumGroup
