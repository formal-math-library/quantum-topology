/-
The equations for the braiding of the Ising anyons.
-/
import Canon.Anyon.Basic

/-!
# The equations for the braiding of the Ising anyons

The Ising anyons have five exchanges that do not involve the vacuum, each given by one number: of
two fermions `ε`, of `σ` and `ε` in both orders, and of two vortices `σ` with total charge `1` or
`ε`.  Once the associativity relations are fixed, which leaves a sign `κ`, the two hexagon
identities become a system of equations for these five numbers.

## Main definitions

* `Published2.IsingBraiding.SolvesFirstHexagon κ R`: the R-symbols `R` solve the equations of the
  first hexagon identity.
* `Published2.IsingBraiding.SolvesHexagons κ R`: they solve the equations of both.
-/

namespace Published2.IsingBraiding

open Anyon Anyon.Ising

/-- The R-symbols `R` of the Ising anyons solve the system of equations that the *first hexagon
identity* imposes on the five symbols without the vacuum, for the sign `κ = ±1` in the
associativity relations.  The first three equations come from three vortices with total charge
`σ`, the fourth from three fermions, and the other six from two vortices and a fermion or from a
vortex and two fermions.

See more: kitaev-anyons p.39 ; kitaev-anyons p.40
Convention: exchanges with the vacuum are trivial and do not occur; `R a b c` is the symbol of the exchange of `a` and `b` with total charge `c`; the equations are (89) and (90) of the source and make sense for every complex number `κ`. -/
structure SolvesFirstHexagon (κ : ℂ) (R : Ising → Ising → Ising → ℂ) : Prop where
  one_add_eq_vacuum : 1 + R σ ε σ = κ * √2 * R σ σ one ^ 2
  one_sub_eq : 1 - R σ ε σ = κ * √2 * (R σ σ one * R σ σ ε)
  one_add_eq_fermion : 1 + R σ ε σ = -(κ * √2 * R σ σ ε ^ 2)
  fermion_sq : R ε ε one ^ 2 = 1
  mul_fermion : R σ ε σ * R σ σ ε = R σ σ one
  mul_vacuum : R σ ε σ * R σ σ one = -R σ σ ε
  fermion_eq : R ε ε one = -1
  left_sq_eq : R ε σ σ ^ 2 = R ε ε one
  neg_left_sq : -(R ε σ σ ^ 2) = 1
  neg_right_sq : -(R σ ε σ ^ 2) = 1

/-- The R-symbols `R` of the Ising anyons solve the *system of equations that the hexagon
identities impose* on them, for the sign `κ = ±1` in the associativity relations: they solve the
equations of the first hexagon identity, and so do the symbols of the inverse exchanges, which is
the second identity.

See more: kitaev-anyons p.40 ; kitaev-anyons p.39
Convention: exchanges with the vacuum are trivial and do not occur; the symbol of the inverse exchange of `a` and `b` with total charge `c` is the inverse of `R b a c`. -/
def SolvesHexagons (κ : ℂ) (R : Ising → Ising → Ising → ℂ) : Prop :=
  SolvesFirstHexagon κ R ∧ SolvesFirstHexagon κ fun a b c => (R b a c)⁻¹

end Published2.IsingBraiding
