import Mathlib.LinearAlgebra.Pi
import Canon.Lemmas.Soergel.RootRealization
import Canon.RepresentationTheory.Coxeter.Realization
import Canon.RootSystem.CoxeterMatrix

/-!
# The realization of a Cartan datum on the dual of its root lattice

Let `C` be a Cartan datum on `Fin n` with Cartan matrix `a`. The root lattice is free on the simple
roots, so over a ring `k` its dual is `h = kⁿ`: the root `α_j` is the `j`-th coordinate form and
the coroot `α_i^∨` is the row `(a_i1, …, a_in)`. This is a realization of the Coxeter matrix of
`C`; when `a` is invertible over `k`, as in finite type in characteristic zero, the coroots form
a basis of `h`, so that `h` is the reflection representation of the Weyl group.

* `QuantumGroup.CartanDatum.rootRealization`: this realization.
-/

noncomputable section

namespace QuantumGroup.CartanDatum

/-- The Cartan realization of a Cartan datum attached to its root lattice: on `h = kⁿ` the simple
root `α_j` is the `j`-th coordinate form and the simple coroot `α_i^∨` has the coordinates
`⟨α_i^∨, α_j⟩ = a_ij`.

See more: amrw-koszul-tilting p.8
Convention: it is that page's `h_k` for the Kac–Moody root datum with `X = ℤⁿ` free on the simple roots, so that `V = kⁿ`; the roots form a basis of `h*`, and the coroots, which such a datum need not keep independent, are the rows of the Cartan matrix. -/
def rootRealization (k : Type*) [CommRing k] {n : ℕ} (C : CartanDatum (Fin n)) :
    C.coxeterMatrix.Realization k (Fin n → k) where
  coroot i j := (C.cartan i j : k)
  root j := LinearMap.proj j
  root_coroot i := by
    change ((C.cartan i i : ℤ) : k) = 2
    rw [C.cartan_diag]
    norm_num
  isLiftable := C.isLiftable_preReflection _ _ fun _ _ ↦ rfl
  twoColorQuantum_eq_zero _ _ hst hm := C.twoColorQuantum_cartan hst hm

end QuantumGroup.CartanDatum
