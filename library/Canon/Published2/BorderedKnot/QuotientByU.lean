import Canon.BorderedKnot.UVComplex
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The one-variable quotient of a knot complex

A knot complex over `F[U, V] / (U V)`, with `F` the field with two elements, has a quotient over
`F[V]`, in which `U` is zero.

## Main definitions

* `Published2.BorderedKnot.quotientByU C`: the quotient of the complex `C`.
-/

namespace Published2.BorderedKnot

open _root_.BorderedKnot Polynomial

/-- The quotient `C / U C` of a bigraded complex `C` over `F[U, V] / (U V)`, a bigraded complex over
`F[V]`. It has the basis of `C` with the same bidegrees, and the coefficients of its differential
are those of `C` with `U` set to zero.  So it is the tensor product of `C` with `F[U, V] / (U)`, by
which a knot complex in two variables gives the one in the variable `V`.

See more: jmz-knot-cobordisms-bridge p.19
See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: `V` is the second source's variable of Alexander degree one; `U`, with `U V = 0`, is absent there; the first source's complex is over `F[U, V]`, and its quotient by `U V` has the same quotient by `U`. -/
noncomputable def quotientByU (C : BigradedUVComplex) : BigradedVComplex 1 where
  Gen := C.Gen
  fintype := C.fintype
  maslov := C.maslov
  alexander := C.alexander
  coefficient g h :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (R := ZMod 2) ![0, X])
      (fun a ha => by obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha; simp)
      (C.differential (Finsupp.single g 1) h)

end Published2.BorderedKnot
