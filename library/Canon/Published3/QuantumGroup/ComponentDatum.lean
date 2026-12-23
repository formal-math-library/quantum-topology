/-
The Cartan datum of a connected component of a Dynkin diagram.
-/
import Canon.QuantumGroup.Component

/-!
# The Cartan datum of a connected component

The Cartan matrix of a Cartan datum is a matrix of blocks, one for each connected component of the
Dynkin diagram.  Each block is a Cartan datum with a connected Dynkin diagram.

## Main definition

* `Published3.componentDatum C κ`: the Cartan datum of the component `κ` of the Cartan datum `C`.
-/

namespace Published3

open QuantumGroup

/-- The **Cartan datum of a connected component** `κ` of the Dynkin diagram of a Cartan datum `C`:
the Cartan matrix `(a i j)`, with its symmetrizers `d i`, restricted to the vertices of `κ`.

See more: andruskiewitsch-schneider-pointed-hopf p.34
Convention: the vertices of `κ` are those whose component is `κ`. -/
def componentDatum {I : Type*} (C : CartanDatum I) (κ : C.Component) :
    CartanDatum {i : I // C.component i = κ} where
  cartan i j := C.cartan i j
  d i := C.d i
  cartan_diag i := C.cartan_diag i
  cartan_nonpos i j h := C.cartan_nonpos i j fun e => h (Subtype.ext e)
  d_pos i := C.d_pos i
  symm i j := C.symm i j

end Published3
