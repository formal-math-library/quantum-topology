import Canon.Quantum.Lattice.OnSite

/-!
# On-site actions on the algebras of regions

In a lattice system with `n` levels at every site, a unitary representation of a group `G` on
`ℂ ^ n` acts on the algebra of every region: on the operators of a finite volume by conjugation
with the same unitary at each of its sites. The on-site symmetries of quantum spin systems are
actions of this kind.

## Main definitions

* `Published.QuantumLattice.IsRegionAction`: the on-site action on the algebra of a region.
-/

namespace Published.QuantumLattice

open Quantum.Lattice

/-- The homomorphism `τ` from `G` to the automorphisms of the algebra of the region `Γ` is the
**on-site action** of `G` given by the unitary representation `U`: on the operators of every finite
volume `X` inside `Γ`, the automorphism `τ g` is conjugation by the tensor product over the sites of
`X` of the unitary matrices `U g`.

See more: ogata-h-3-g p.4
See more: ogata-classification-pure-states p.4 -/
def IsRegionAction {V : Type*} [DecidableEq V] {n : ℕ} {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup (Fin n) ℂ) (Γ : Set V)
    (τ : G →* (hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ)) : Prop :=
  ∀ (g : G) (X : Finset V) (a : VolumeOp (fun _ => n) X) (x : hι.regionAlgebra Γ),
    (X : Set V) ⊆ Γ → (x : A) = ι X a → (τ g x : A) = ι X
      (productOp (fun _ : X => (U g : Matrix (Fin n) (Fin n) ℂ)) * a *
        star (productOp fun _ : X => (U g : Matrix (Fin n) (Fin n) ℂ)))

end Published.QuantumLattice
