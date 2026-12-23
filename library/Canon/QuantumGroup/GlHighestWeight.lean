/-
The simple highest weight modules of the quantum group of gl_N.
-/
import Canon.Hopf.FDRep
import Canon.Hopf.Irreducible
import Canon.QuantumGroup.GlVector

/-!
# The simple highest weight modules of `U_q(gl_N)`

* `QuantumGroup.IsGlHighestWeightModule q l L`: the finite-dimensional representation `L` is the
  simple module with highest weight `l = (l_1, …, l_N)`.
-/

namespace QuantumGroup

variable {k : Type*} [Field k] {N : ℕ}

/-- The finite-dimensional representation `L` of `U_q(gl_N)` is **the simple highest weight
module of highest weight** `l = (l_1, …, l_N)`: it is irreducible and has a nonzero vector killed
by every `E_i` on which `K_j` acts as the scalar `q ^ l_j`. For `q` not a root of unity there is
at most one, up to isomorphism, and none unless `l_1 ≥ … ≥ l_N`; for a partition `l` with at most
`N` parts this is the module `L^N_l` of quantum Schur–Weyl duality.

Convention: indices start at 0, as in `glLattice`; `l` may be any integer vector and `q` any unit, the source taking partitions and `q` not a root of unity.

See more: crampe-d-andecy-fused-braids-centralisers p.28 -/
structure IsGlHighestWeightModule (q : kˣ) (l : Fin N → ℤ)
    (L : Hopf.FDRep k (Uq k q (glLattice N))) : Prop where
  /-- The representation is irreducible. -/
  irreducible : Hopf.IsIrreducibleRep L.ρ
  /-- It has a highest weight vector of weight `l`. -/
  exists_highest : ∃ v : L.V, v ≠ 0 ∧ (∀ i, L.ρ (Uq.E k q (glLattice N) i) v = 0) ∧
    ∀ j : Fin N, L.ρ (Uq.K k q (glLattice N) (Pi.single j 1)) v = (q : k) ^ l j • v

end QuantumGroup
