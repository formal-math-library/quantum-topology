/-
The Clebsch–Gordan rule: its multiplicities, and the compact quantum groups whose irreducible
corepresentations multiply by it.
-/
import Canon.Published.CompactQuantumGroup.RepresentativeSystem
import Canon.QuantumGroup.Corepresentation

/-!
# The Clebsch–Gordan rule

The irreducible representations `V_0, V_1, …` of `SU(2)`, with `V_k` of dimension `k + 1`, multiply
by the Clebsch–Gordan rule: `V_k ⊗ V_l` is the direct sum of the `V_(k + l - 2 i)` for
`0 ≤ i ≤ min k l`. The irreducible corepresentations of the free orthogonal quantum groups can be
labelled by the natural numbers so that they obey the same rule.

* `Published.CompactQuantumGroup.clebschGordanMultiplicity k l j`: the multiplicity of `V_j` in
  `V_k ⊗ V_l`.
* `Published.CompactQuantumGroup.IsClebschGordanSequence u`: the sequence `u 0, u 1, …` is such a
  labelling of the irreducible corepresentations of a compact matrix quantum group.
-/

open CategoryTheory

namespace Published.CompactQuantumGroup

/-- The *Clebsch–Gordan multiplicity*: the number of times that the irreducible representation `V_j`
of `SU(2)` occurs in `V_k ⊗ V_l`, the representation `V_k` having dimension `k + 1`. As this tensor
product is the direct sum of the `V_(k + l - 2 i)` for `0 ≤ i ≤ min k l`, it is the number of the
indices `i` in this range with `k + l - 2 i = j`.

See more: egno-tensor-categories p.68 -/
def clebschGordanMultiplicity (k l j : ℕ) : ℕ :=
  ((Finset.range (min k l + 1)).filter fun i => k + l = j + 2 * i).card

universe u

/-- The sequence `u 0, u 1, …` labels the irreducible corepresentations of a compact matrix quantum
group by the natural numbers with the *fusion rules of `SU(2)`*: its members are irreducible unitary
corepresentations, every irreducible corepresentation is equivalent to exactly one of them, and
`u k ⊗ u l` is isomorphic to the direct sum of the `u (k + l - 2 i)` for `0 ≤ i ≤ min k l`.

See more: bdv-ergodic-coactions-with p.20
See more: egno-tensor-categories p.68
Convention: such a labelling is defined for every compact matrix quantum group; the source speaks of it for the quantum groups A_o(F), which have one. -/
structure IsClebschGordanSequence {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n}
    (u : ℕ → UnitaryCorep G) : Prop where
  /-- The members represent the classes of equivalent irreducible corepresentations. -/
  isRepresentativeSystem : IsRepresentativeSystem G.comul fun k => (u k).mat
  /-- The tensor products decompose by the Clebsch–Gordan rule. -/
  nonempty_iso_directSum : ∀ k l, Nonempty ((u k).tensor (u l) ≅
    UnitaryCorep.directSum fun i : Fin (min k l + 1) => u (k + l - 2 * (i : ℕ)))

end Published.CompactQuantumGroup
