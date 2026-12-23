import Canon.RingTheory.HopfAlgebra.HopfSubalgebra
import Canon.RingTheory.HopfAlgebra.RestrictedStructure
import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Nichols–Zoeller theorem

A Hopf subalgebra of a finite-dimensional Hopf algebra is a Hopf algebra by restriction, and the
Hopf algebra is free as a left module and as a right module over each of its Hopf subalgebras,
whose dimensions divide that of the algebra.
-/

universe u v

namespace HopfAlgebra

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- **Nichols–Zoeller theorem**: each Hopf subalgebra `K` of a finite-dimensional Hopf algebra `H`
is a Hopf algebra under the restricted structure maps, and `H` is a free left module over `K` for the
multiplication `x • h = x * h`.

Catalogue: qt-thm-w-nicholszoeller-theorem-left-freeness-over-a-hopf

First proved or stated (we believe): Nichols–Zoeller (1989), A Hopf algebra freeness theorem.
See more: egno-tensor-categories p.141 -/
theorem IsHopfSubalgebra.free_left {K : Subalgebra k H} (hK : IsHopfSubalgebra K) :
    (∃ i : HopfAlgebra k K, IsRestrictedStructure K i) ∧ Module.Free K H := sorry

/-- **Nichols–Zoeller theorem**, right-hand version: a finite-dimensional Hopf algebra `H` is a
free right module, for the multiplication `h * x`, over each Hopf subalgebra `K`. Right modules
over `K` are written as left modules over its opposite `K.op ⊆ Hᵐᵒᵖ`, which acts on `H` by
`op x • h = h * x`.

Catalogue: qt-thm-w-nicholszoeller-theorem-right-module-version

First proved or stated (we believe): Nichols–Zoeller (1989), A Hopf algebra freeness theorem.
See more: egno-tensor-categories p.141 -/
theorem IsHopfSubalgebra.free_right {K : Subalgebra k H} (hK : IsHopfSubalgebra K) :
    Module.Free K.op H := sorry

/-- **Lagrange divisibility** of Nichols and Zoeller: the dimension of a Hopf subalgebra divides
that of the finite-dimensional Hopf algebra.

Catalogue: qt-thm-w-lagrange-divisibility-for-hopf-subalgebras-nicho

First proved or stated (we believe): Nichols–Zoeller (1989), A Hopf algebra freeness theorem.
See more: egno-tensor-categories p.141 -/
theorem IsHopfSubalgebra.finrank_dvd {K : Subalgebra k H} (hK : IsHopfSubalgebra K) :
    Module.finrank k K ∣ Module.finrank k H := sorry

end HopfAlgebra
