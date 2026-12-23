/-
Realizations of generalized Cartan matrices.
-/
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Complex.Basic
import Canon.QuantumGroup.CartanDatum

/-!
# Realizations of a generalized Cartan matrix

A realization of a generalized Cartan matrix `A = (a i j)` is the linear-algebraic datum from
which the Kac–Moody algebra and the quantum group with a torus indexed by weights are built:
a complex vector space `h` with simple roots in its dual and simple coroots in `h` itself.

## Main definitions

* `QuantumGroup.Realization C h`: a realization of the Cartan matrix of the Cartan datum `C`
  on the complex vector space `h`.
-/

namespace QuantumGroup

/-- A realization of the generalized Cartan matrix `A = (a i j)` of the Cartan datum `C` on a
complex vector space `h`: simple roots `root i` in the dual of `h` and simple coroots
`coroot i` in `h`, both families linearly independent, with `root j (coroot i) = a i j`, and
with `dim h + rank A = 2 * |I|`, where the rank is that of `A` read as a complex matrix.  The
last condition is stated for the dimension as a cardinal, so `h` is finite dimensional.

See more: berenstein-zelevinsky-quantum-cluster p.24 -/
structure Realization {I : Type*} [Fintype I] (C : CartanDatum I) (h : Type*) [AddCommGroup h]
    [Module ℂ h] where
  /-- The simple roots `α i`, linear forms on `h`. -/
  (root : I → Module.Dual ℂ h)
  /-- The simple coroots `α i ^∨`, vectors of `h`. -/
  (coroot : I → h)
  /-- The simple roots are linearly independent. -/
  linearIndependent_root : LinearIndependent ℂ root
  /-- The simple coroots are linearly independent. -/
  linearIndependent_coroot : LinearIndependent ℂ coroot
  /-- The value of the `j`-th simple root on the `i`-th simple coroot is `a i j`. -/
  root_coroot : ∀ i j, root j (coroot i) = (C.cartan i j : ℂ)
  /-- The dimension of `h` plus the rank of the Cartan matrix is twice the number of indices. -/
  rank_add_rank : Module.rank ℂ h + ((C.cartan.map (Int.cast : ℤ → ℂ)).rank : Cardinal) =
    ((2 * Fintype.card I : ℕ) : Cardinal)

end QuantumGroup
