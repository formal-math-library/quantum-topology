/-
Weyl alternants and Weyl characters of a Cartan datum.
-/
import Canon.RootSystem.Highest
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# The Weyl character formula

Let `C` be a Cartan datum on an index type `I`.  Weights are given by their coordinates
`x : I → ℤ` in the basis of fundamental weights, as in `Canon.RootSystem.Basic`, and formal
characters live in the group ring `ℤ[I → ℤ]` of the weight lattice, with basis the `e^x`.

## Main definitions

* `CartanDatum.weylAlternant C x`: the alternating sum `∑ w, sgn(w) e^(w x)` over the Weyl group.
* `CartanDatum.weylCharacter C x`: the Weyl character `χ_x`, the quotient of the alternant of
  `x + ρ` by the alternant of `ρ`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The Weyl alternant of a weight `x`: the alternating sum `∑ w, sgn(w) e^(w x)` over the Weyl
group, an element of the group ring `ℤ[I → ℤ]` of the weight lattice.  The sign `sgn(w)` is the
determinant of `w` acting on the weight lattice.

See more: habiro-le-unified-simple-lie p.102
Convention: the basis element `e^μ` of the group ring of the weight lattice stands for the source's `K_{-2μ}`; the sign of `w` is its determinant on the weight lattice, `-1` on every reflection when `I` is finite; the alternant is `0` when the Weyl group is infinite, in particular when `I` is infinite. -/
noncomputable def weylAlternant (x : I → ℤ) : AddMonoidAlgebra ℤ (I → ℤ) :=
  ∑ᶠ w : C.weylGroup, AddMonoidAlgebra.single ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x)
    ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ)

open Classical in
/-- The Weyl character `χ_x` of highest weight `x`, given by Weyl's character formula: the
quotient of the alternant of `x + ρ` by the alternant of `ρ` in the group ring `ℤ[I → ℤ]` of the
weight lattice.  For a dominant weight `x` of a datum of finite type it is the formal character
of the simple module of highest weight `x`.

See more: habiro-le-unified-simple-lie p.102
See more: egno-tensor-categories p.121
Convention: `e^μ` stands for the source's `K_{-2μ}`; the character is `0` when the alternant of `ρ` is `0`, as for an infinite Weyl group, or does not divide the alternant of `x + ρ`; neither occurs in finite type, and the quotient is unique, the group ring being a domain. -/
noncomputable def weylCharacter (x : I → ℤ) : AddMonoidAlgebra ℤ (I → ℤ) :=
  if h : C.weylAlternant C.rho ≠ 0 ∧
      ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho) then h.2.choose else 0

end CartanDatum

end QuantumGroup
