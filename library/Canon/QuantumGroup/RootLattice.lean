/-
The root lattice datum of a Cartan datum.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# The root lattice datum of a Cartan datum

`RootDatum.rootLattice C` is the root lattice of the Cartan datum `C` with its symmetric bilinear
form: the free abelian group on the index set, with the simple roots as a basis and the form
`⟨α_i, α_j⟩ = d i * a i j`, recorded through the pairings with the simple roots.
-/

namespace QuantumGroup

namespace RootDatum

variable {I : Type*} (C : CartanDatum I)

/-- The root lattice of a Cartan datum with its symmetric bilinear form: the lattice is the free
abelian group on `I`, the simple root `α_i = root i` is the `i`-th basis vector, and the form is
`⟨α_i, α_j⟩ = d i * a i j`.  The form is recorded by the additive maps `pairing j = ⟨·, α_j⟩`,
which determine it because the simple roots form a basis of the lattice.

See more: costantino-geer-patureau-surgery-non-semisimple p.43
Convention: `d`, `a` are the symmetrizers and Cartan matrix of `C`. The source has finite type and `min d = 1`, so `(α, α) = 2` at short roots; outside this domain (other symmetrizers or types, infinite `I`) the same formula is taken. The form is recorded by the maps `⟨·, α_j⟩`, which determine it. -/
noncomputable def rootLattice : LatticeDatum C (I →₀ ℤ) :=
  LatticeDatum.mk (fun i => Finsupp.single i 1)
    (fun j => Finsupp.liftAddHom fun i => (zmultiplesHom ℤ) ((C.d i : ℤ) * C.cartan i j))
    (fun i j => by simp)

end RootDatum

end QuantumGroup
