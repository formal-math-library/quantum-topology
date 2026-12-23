import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The data of a 2-representation of a 2-Kac-Moody algebra

Let `D` be a root datum with weights `X` and simple roots `α_s`, and let `B` be a bicategory.
This file holds the data on which the relations of a 2-representation are imposed.

## Main definitions

* `TwoKacMoody.ActionData D B`: an object `V_λ` of `B` for every weight `λ`, with 1-arrows
  `E_s` from `V_λ` to `V_{λ + α_s}` and `F_s` from `V_{λ + α_s}` to `V_λ`.
* `TwoKacMoody.GeneratingData D B`: action data with 2-arrows `x_s` on `E_s` and `τ_{st}` from
  `E_s E_t` to `E_t E_s`, and with adjunctions in which `E_s` is the left adjoint of `F_s`.

Composites of 1-arrows are written in the order of the bicategory, so that `E_s E_t`, which
applies `E_t` first, is `e t _ ≫ e s _`.
-/

open CategoryTheory Bicategory

namespace TwoKacMoody

universe u w v

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}
  (D : C.RootDatum X Y)

/-- The objects and the 1-arrows among the data of a 2-representation of the root datum `D` in
a bicategory `B`: an object for every weight, and for every index `s` a 1-arrow `E_s` raising
the weight by the simple root `α_s` and a 1-arrow `F_s` lowering it by `α_s`: the parts (a) and
(b) of the explicit data.  The parts (c) and (d), the 2-arrows and the adjunctions, are added in
`GeneratingData`, and the two requirements in `TwoRepresentationData`.

See more: rouquier-2-kac-moody p.46
See more: rouquier-2-kac-moody p.47
See more: rouquier-2-kac-moody p.46
Convention: only the objects and 1-arrows of the explicit data; `B` is any bicategory, linearity being used first by the requirements; the set of indices need not be finite; composites are written in diagrammatic order. -/
structure ActionData (B : Type u) [Bicategory.{w, v} B] where
  /-- The object `V_λ` at the weight `λ`. -/
  obj : X → B
  /-- The 1-arrow `E_s` from `V_μ` to `V_ν`, where `ν = μ + α_s`. -/
  e (s : I) {μ ν : X} (h : μ + D.simpleRoot s = ν) : obj μ ⟶ obj ν
  /-- The 1-arrow `F_s` from `V_ν` to `V_μ`, where `ν = μ + α_s`. -/
  f (s : I) {μ ν : X} (h : μ + D.simpleRoot s = ν) : obj ν ⟶ obj μ

/-- The data generating a 2-representation of the root datum `D` on a bicategory `B`: action
data with a 2-arrow `x_s` on every `E_s`, a 2-arrow `τ_{st}` from `E_s E_t` to `E_t E_s` for
every two indices, and an adjunction with unit and counit in which `E_s` is the left adjoint
of `F_s`.  These are the parts (a) to (d) of the explicit data; the requirements on them, the
relations and the invertibility of `ρ` and `σ`, are `GeneratingData.IsTwoRepresentation`, and
`TwoRepresentationData` bundles both.

See more: rouquier-2-kac-moody p.46
See more: rouquier-2-kac-moody p.47
See more: rouquier-2-kac-moody p.46
Convention: the data alone, before the two requirements; `B` is any bicategory, linearity being used first by the requirements; the set of indices need not be finite; composites are written in diagrammatic order. -/
structure GeneratingData (B : Type u) [Bicategory.{w, v} B] extends ActionData D B where
  /-- The 2-arrow `x_s` from `E_s` to itself. -/
  x (s : I) {μ ν : X} (h : μ + D.simpleRoot s = ν) : e s h ⟶ e s h
  /-- The 2-arrow `τ_{st}` from `E_s E_t` to `E_t E_s`, between the two composites from `V_μ` to
  `V_ρ`, where `ρ = μ + α_s + α_t`. -/
  tau (s t : I) {μ ν₁ ν₂ ρ : X} (h₁ : μ + D.simpleRoot t = ν₁)
    (h₂ : ν₁ + D.simpleRoot s = ρ) (h₃ : μ + D.simpleRoot s = ν₂) (h₄ : ν₂ + D.simpleRoot t = ρ) :
    e t h₁ ≫ e s h₂ ⟶ e s h₃ ≫ e t h₄
  /-- The adjunction between `E_s` and `F_s`, with `E_s` the left adjoint. -/
  adj (s : I) {μ ν : X} (h : μ + D.simpleRoot s = ν) : Bicategory.Adjunction (e s h) (f s h)

end TwoKacMoody
