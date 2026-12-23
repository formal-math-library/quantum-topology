import Canon.QuantumHyperbolic.MatrixDilogarithm

/-!
# The state sum of a charged triangulation

Baseilhac and Benedetti contract the symmetrised quantum dilogarithms of the tetrahedra of a
triangulation: a state gives every face an index in `ℤ / N`, and so every tetrahedron an entry of
its matrix.  The sum over all states of the products of these entries is defined for any charges of
the tetrahedra.  Charges with global constraints and a factor for the vertices turn it into the
quantum hyperbolic invariant `QuantumHyperbolic.stateSum`.

## Main definitions

* `Published2.ChargedStateSum.stateSum`: the state sum of a roughly charged triangulation.
-/

namespace Published2.ChargedStateSum

open QuantumHyperbolic TuraevViro

universe u

variable {M : Type u} [TopologicalSpace M] (T : GluedTetrahedra M) (N : ℕ) [NeZero N]

open scoped Classical in
/-- The *state sum* `R_N (T, c)` of a roughly charged triangulation: the sum, over the states
`σ : T.Face → ℤ / N`, of the products over the tetrahedra `t` of the entries of the symmetrised
quantum dilogarithm of `D t` at the states of the four faces.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.22
See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.19
Convention: each tetrahedron has its own charged structure `D t` and roots `q t`; in the source the branchings, orientations and moduli fit together along the faces, and `N` is odd; `α, β, γ, δ` are the states of the faces opposite to `v₃, v₁, v₂, v₀`, as in `QuantumHyperbolic.stateSum`. -/
noncomputable def stateSum (D : T.Tet → ChargedTetrahedron) (q : ∀ t, (D t).Roots N) : ℂ :=
  ∑ σ : T.Face → ZMod N, ∏ t : T.Tet,
    symDilog N (D t) (q t)
      (σ (T.side.symm (t, (D t).rank.symm 3)).1) (σ (T.side.symm (t, (D t).rank.symm 1)).1)
      (σ (T.side.symm (t, (D t).rank.symm 2)).1) (σ (T.side.symm (t, (D t).rank.symm 0)).1)

end Published2.ChargedStateSum
