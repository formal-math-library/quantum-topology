import Canon.Other.Proofs.QuantumGroup.ConnectionIndex
import Canon.Other.Proofs.QuantumGroup.WeylModule
import Canon.Other.Proofs.QuantumInvariant.ColouredModuleInvariant
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.OrderOfElement

/-!
# The values of coloured links at a level

At a level `v ^ (1/N) = ζ`, `N` the connection index, a colour is a combination of the modules
`V_λ` of dominant weights, and the quantum link invariant extends to colours by linearity.

## Main definitions

* `Canon.CartanDatum.Colour`, `Canon.CartanDatum.IsRootColour`: colours and root colours.
* `Canon.CartanDatum.quantumDimension`: the quantum dimension of a module at `v`, and
  `Canon.CartanDatum.weylQuantumDimension` that of `V_λ`.
* `Canon.CartanDatum.kirbyCandidate`: the colour `Ω_g(ζ)`.
* `Canon.CartanDatum.IsColourValue`: the value of a coloured closed braid at the level `ζ`.
-/

noncomputable section

namespace Canon.CartanDatum

/-- A colour: a combination of the modules `V_λ`, `λ` dominant, with coefficients in `R`.


-/
abbrev Colour (I R : Type*) [Zero R] : Type _ := (I → ℕ) →₀ R

variable {I : Type*} (D : CartanDatum I)

/-- A root colour: a combination of the modules `V_λ` with `λ` in the root lattice.

-/
def IsRootColour {R : Type*} [Zero R] (C : Colour I R) : Prop :=
  ∀ w ∈ C.support, (fun i => (w i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom

/-- The parameter `v` at the level `v ^ (1/N) = ζ`, `N` the connection index. -/
def quantumParameter (ζ : ℂˣ) : ℂˣ := ζ ^ D.connectionIndex

/-- The root `s` of `v` with `s ^ L = v` that the R-matrix needs, at the level `v ^ (1/N) = ζ`. -/
def rMatrixRoot [Fintype I] (ζ : ℂˣ) : ℂˣ := ζ ^ (D.connectionIndex / D.weightDenominator)

/-- The quantum dimension `dim_q V` of a module at the value `v` of the quantum parameter,
`q = v ^ 2`: the trace of `K_2ρ` on it, the invariant of the 0-framed unknot coloured by it.


-/
def quantumDimension {k : Type*} [Field k] [CharZero k] (v : kˣ) (V : Type*) [AddCommGroup V]
    [Module k V] [Module (LusztigSpecialisation D v) V]
    [IsScalarTower k (LusztigSpecialisation D v) V] : k :=
  LinearMap.trace k V
    (DistribSMul.toLinearMap k V (LusztigSpecialisation.pivotalElement D v))

/-- The quantum dimension `dim_q V_λ` of the Weyl module with highest weight `w`. -/
def weylQuantumDimension {k : Type*} [Field k] [CharZero k] (v : kˣ) (w : I → ℕ) : k :=
  D.quantumDimension v (LusztigSpecialisation.WeylModule D v w)

variable [Fintype I]

/-- The colour `Ω_g(ζ)`: the sum of `dim_q V_λ`, at `v = ζ ^ N`, times `V_λ` over the dominant
weights `λ` whose coordinates are less than `2 r N`, `r` the order of `ζ ^ (2 N)`.


-/
def kirbyCandidate (ζ : ℂˣ) : Colour I ℂ :=
  open scoped Classical in
  ∑ w ∈ Fintype.piFinset
      fun _ : I => Finset.range (2 * orderOf (ζ ^ (2 * D.connectionIndex)) * D.connectionIndex),
    Finsupp.single w (D.weylQuantumDimension (D.quantumParameter ζ) w)

/-- The number `x` is the value at the level `v ^ (1/N) = ζ` of the closure of the braid `β`
with the strand in position `p` coloured by the colour `C (component p)`, the link invariant
extended to colours by linearity in each component.


-/
def IsColourValue (ζ : ℂˣ) {n : ℕ} {J : Type*} [Fintype J] (β : BraidGroup n)
    (component : Fin n → J) (C : J → Colour I ℂ) (x : ℂ) : Prop :=
  open scoped Classical in
  (Function.Surjective component ∧
      ∀ p q, component p = component q ↔ (BraidGroup.toPerm β).SameCycle p q) ∧
    ∃ value : (J → I → ℕ) → ℂ,
      (∀ g ∈ Fintype.piFinset fun j => (C j).support,
        LusztigSpecialisation.IsColouredInvariant D (D.quantumParameter ζ) (D.rMatrixRoot ζ)
          (fun j => LusztigSpecialisation.WeylModule D (D.quantumParameter ζ) (g j))
          β component (value g)) ∧
      x = ∑ g ∈ Fintype.piFinset fun j => (C j).support, (∏ j, C j (g j)) * value g

end Canon.CartanDatum

end
