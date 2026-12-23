/-
Matrix units and Jones projections in the infinite tensor power of the algebra of matrices.
-/
import Canon.Published3.SpinSystem.LocalObservables
import Canon.Quantum.Lattice.OnSite

/-!
# Jones projections in the infinite tensor power of `M_n`

In a quantum spin system with `n` levels at every site, the tensor factor of each site has its
matrix units `E_{kl}`. Two sites have the maximally entangled vector `n ^ (-1/2) ∑ e_k ⊗ e_k`, and
the projection onto it is `n⁻¹ ∑ E_{kl} ⊗ E_{kl}`. The projections of neighbouring sites are the
Jones projections of the infinite tensor power of `M_n`: they satisfy the relations of the
Temperley–Lieb algebra of index `n ^ 2`.

## Main definitions

* `Published3.LocalObservables.matrixUnit`: the matrix unit `E_{kl}` at a site.
* `Published3.LocalObservables.entangledProjection`: the projection onto the maximally entangled
  vector of two sites.
* `Published3.TensorPower.jonesProjection`: the Jones projections.
-/

namespace Published3

open Quantum.Lattice

variable {V : Type*} [DecidableEq V] {n : ℕ}

namespace LocalObservables

/-- The **matrix unit** `E_{kl}` at the site `x` of a quantum spin system: the matrix with a `1` in
the row `k` and the column `l` and zeros elsewhere in the tensor factor of this site, and the
identity in all others.

See more: ogata-classification-pure-states p.4 -/
noncomputable def matrixUnit (x : V) (k l : Fin n) : LocalObservables fun _ : V => n :=
  of {x} (productOp fun _ => Matrix.single k l 1)

/-- The projection onto the **maximally entangled vector** `n ^ (-1/2) ∑ e_k ⊗ e_k` of two different
sites `x` and `y`: the element `n⁻¹ ∑ E_{kl} ⊗ E_{kl}`.

See more: banica-principles-operator-algebras p.327
Convention: the source has neighbouring sites, numbered by the natural numbers; for `x = y` the formula gives `n⁻¹`. -/
noncomputable def entangledProjection (x y : V) : LocalObservables fun _ : V => n :=
  (n : ℂ)⁻¹ • ∑ k, ∑ l, matrixUnit x k l * matrixUnit y k l

end LocalObservables

/-- The **Jones projection** `e_k` of the infinite tensor power of `M_n`: the projection onto the
maximally entangled vector of the sites `k` and `k + 1`.

See more: banica-principles-operator-algebras p.327
See more: standard notion (V. F. R. Jones, Index for subfactors)
Convention: the projections are numbered from `k = 0`. -/
noncomputable def TensorPower.jonesProjection (k : ℕ) : TensorPower n :=
  LocalObservables.entangledProjection k (k + 1)

end Published3
