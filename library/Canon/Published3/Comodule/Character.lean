/-
Matrix coefficients and characters of finite-dimensional comodules.
-/
import Canon.Comodule.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The character of a comodule

A finite-dimensional right comodule over a coalgebra `A` is given, in a basis, by a matrix with
entries in `A`.  The sum of its diagonal entries is the character of the comodule.

## Main definitions

* `Published3.comoduleCoefficient M φ v`: the matrix coefficient of a linear form `φ` and a vector
  `v` of the comodule `M`.
* `Published3.comoduleCharacter M`: the character of `M`.
-/

noncomputable section

namespace Published3

universe u v

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The **matrix coefficient** `∑ φ(v₀) v₁` of a linear form `φ` and a vector `v` of a
finite-dimensional right comodule `M` over a coalgebra `A`, where `v ↦ ∑ v₀ ⊗ v₁` is the coaction:
an element of `A`.  In a basis `e_i` of `M` with the dual basis `e^i` the coefficient of `e^i` and
`e_j` is the entry of the matrix of `M` at `i`, `j`; for `i = j` it is a diagonal coefficient.

Original citation: Montgomery, Hopf Algebras and Their Actions on Rings.
See more: standard notion (Sherman, Layers of the coradical filtration, arXiv:2004.00657, §3) -/
def comoduleCoefficient (M : FDComod k A) (φ : Module.Dual k M) (v : M) : A :=
  TensorProduct.lid k A (φ.rTensor A (M.coact v))

/-- The **character** of a finite-dimensional right comodule `M` over a coalgebra `A`: the element
of `A` that is the sum of the diagonal coefficients of `M` in a basis.  It is the same for every
basis.

See more: banica-principles-operator-algebras p.168
Convention: a comodule over any coalgebra over a field, where the source has a unitary matrix over a Woronowicz algebra that gives one. -/
def comoduleCharacter (M : FDComod k A) : A :=
  ∑ i, comoduleCoefficient M ((Module.finBasis k M).coord i) (Module.finBasis k M i)

end Published3

end
