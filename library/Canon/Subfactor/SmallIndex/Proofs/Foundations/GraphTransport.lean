import Canon.Lemmas.SmallIndexSubfactors.Foundations.TowerGraphs
import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.Tower

/-!
# The two graphs of an inclusion and its standard invariant

The principal graph and the dual principal graph of an inclusion, defined by bimodules, are the
principal graphs of its standard λ-lattice and of the dual lattice.

## Main results

* `SmallIndexSubfactors.isPrincipalGraph_iff_lattice`,
  `SmallIndexSubfactors.isDualPrincipalGraph_iff_lattice`: the graphs read on a tracial lattice.
-/

universe v

namespace SmallIndexSubfactors

open Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K} {V : Type v} {Γ : PointedGraph V}
  {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The principal graph of an inclusion is that of its tracial λ-lattice. -/
theorem isPrincipalGraph_iff_lattice {L : LambdaLattice 𝔄}
    (h : IsStandardInvariant N M L.toCommutingSquareLattice) :
    VonNeumannAlgebra.IsPrincipalGraph N M Γ ↔ Γ.Isomorphic L.principalGraph := by
  obtain ⟨-, B, i₁, i₂, i₃, i₄, T, e, tr, hT, -⟩ := id h
  have hL := principalGraph_isomorphic_tower h hT
  rw [isPrincipalGraph_iff_isomorphic_tower hT Γ]
  exact ⟨fun g => isomorphic_trans g (isomorphic_symm hL), fun g => isomorphic_trans g hL⟩

/-- The dual principal graph of an inclusion is that of the dual of its tracial λ-lattice. -/
theorem isDualPrincipalGraph_iff_lattice {L : LambdaLattice 𝔄}
    (h : IsStandardInvariant N M L.toCommutingSquareLattice) :
    VonNeumannAlgebra.IsDualPrincipalGraph N M Γ ↔ Γ.Isomorphic L.dual.principalGraph := by
  obtain ⟨-, B, i₁, i₂, i₃, i₄, T, e, tr, hT, -⟩ := id h
  have hL := dual_principalGraph_isomorphic_tower h hT
  rw [isDualPrincipalGraph_iff_isomorphic_tower hT Γ]
  exact ⟨fun g => isomorphic_trans g (isomorphic_symm hL), fun g => isomorphic_trans g hL⟩

end SmallIndexSubfactors
