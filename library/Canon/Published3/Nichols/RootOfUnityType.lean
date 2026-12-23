import Canon.RootSystem.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Braidings of finite Cartan type at a root of unity

A braiding of diagonal type, `c (x_i ⊗ x_j) = q i j • x_j ⊗ x_i`, is given by its matrix `q`. In the
classification of pointed Hopf algebras by Andruskiewitsch and Schneider the matrices of finite
Cartan type whose diagonal entries are powers of one root of unity play the main role: their Nichols
algebras are twisted versions of the positive part of Lusztig's small quantum group.

## Main definition

* `Published3.Nichols.IsCartanTypeAt C ζ q`: the matrix `q` is of the type of the Cartan datum `C`
  at the root of unity `ζ`.
-/

namespace Published3.Nichols

open QuantumGroup

/-- The matrix `q` of a braiding of diagonal type is **of finite Cartan type at the root of unity
`ζ`**, with the Cartan matrix `a` and the symmetrizers `d` of a Cartan datum `C` of finite type: the
order of `ζ` is odd, greater than `1` and prime to each `d i`, and `q i i = ζ ^ (2 * d i)`,
`q i j * q j i = q i i ^ a i j` for all `i` and `j`. The entries `q i j` and `q j i` themselves are
not fixed, only their product.

See more: standard notion (Andruskiewitsch–Schneider, On the classification of finite-dimensional pointed Hopf algebras, Section 1) -/
structure IsCartanTypeAt {I k : Type*} [Fintype I] [Field k] (C : CartanDatum I) (ζ : kˣ)
    (q : I → I → kˣ) : Prop where
  /-- The Cartan datum is of finite type. -/
  isFiniteType : C.IsFiniteType
  /-- The order of `ζ` is greater than `1`. -/
  one_lt_orderOf : 1 < orderOf ζ
  /-- The order of `ζ` is odd. -/
  odd_orderOf : Odd (orderOf ζ)
  /-- The order of `ζ` is prime to the symmetrizers. -/
  coprime (i : I) : (orderOf ζ).Coprime (C.d i)
  /-- The diagonal entries. -/
  diag (i : I) : q i i = ζ ^ (2 * C.d i)
  /-- The Cartan condition. -/
  mul_swap (i j : I) : q i j * q j i = q i i ^ C.cartan i j

end Published3.Nichols
