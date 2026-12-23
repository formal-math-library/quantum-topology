import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Basic

/-!
# The explicit form of a strict 2-representation of a 2-Kac-Moody algebra

Let `D` be a root datum with weights `X`, let `Q` be a matrix of parameters over a commutative
ring `k`, and let `B` be a `k`-linear bicategory.  A strict 2-representation of the 2-Kac-Moody
algebra on `B` can be given explicitly: objects `V_λ`, 1-arrows `E_s` and `F_s`, 2-arrows `x_s`
and `τ_{st}` and adjunctions between `E_s` and `F_s`, subject to the quiver Hecke relations and
to the invertibility of the 2-arrows `ρ_{s,λ}` and `σ_{st}`.

## Main definitions

* `TwoKacMoody.TwoRepresentationData D Q B`: the data `TwoKacMoody.GeneratingData D B` together
  with the two requirements, which are stated by `TwoKacMoody.GeneratingData.IsTwoRepresentation`.
-/

open CategoryTheory Bicategory

namespace TwoKacMoody

universe u w v

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}
  (D : C.RootDatum X Y) {k : Type*} [CommRing k] (Q : ParameterMatrix C k)

/-- The explicit data of a strict 2-representation of the 2-Kac-Moody algebra of the root datum
`D` with parameters `Q` on a `k`-linear bicategory `B`: an object `V_λ` for every weight `λ`,
1-arrows `E_s` from `V_λ` to `V_{λ + α_s}` and `F_s` back, 2-arrows `x_s` on `E_s` and `τ_{st}`
from `E_s E_t` to `E_t E_s`, and adjunctions in which `E_s` is the left adjoint of `F_s`, such
that `x` and `τ` satisfy the four quiver Hecke relations and the 2-arrows `ρ_{s,λ}` and, for
`s ≠ t`, `σ_{st}` built from these data are invertible.

See more: rouquier-2-kac-moody p.46
See more: rouquier-2-kac-moody p.47
Convention: `B` is any bicategory whose categories of 1-arrows are `k`-linear, not only a strict 2-category; the set of indices need not be finite; the 2-arrows and the adjunctions are part of the data, the two requirements are a property. -/
structure TwoRepresentationData (B : Type u) [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] extends GeneratingData D B where
  /-- The quiver Hecke relations hold, and `ρ_{s,λ}` and `σ_{st}` for `s ≠ t` are invertible. -/
  isTwoRepresentation : toGeneratingData.IsTwoRepresentation Q

end TwoKacMoody
