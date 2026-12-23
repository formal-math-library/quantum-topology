import Canon.Skein.Cluster.Ensemble.Lattice.Sanity

noncomputable section
open CategoryTheory AlgebraicGeometry Module
namespace ClusterAlgebra.FeedLattice.Sanity

/-- Comparison with the printed dual lattice. Under the source's hypotheses (a lattice `Λ_X`
with basis `{e_i}` and multipliers `d_i > 0`), `dualLattice` contains the printed
`Λ*_X := Hom_ℤ(Λ_X, ℤ)` (read in `Hom(Λ_X, ℚ)`). The two are equal exactly when every
`d_i = 1`. Where some `d_i > 1`, `dualLattice` is strictly larger.
See more: fock-goncharov-quantum-dilogarithm, §2.3, unnumbered, pdf p. 16.
Catalogue: qt-con-the-lattices-x-d-and-the-quasidual-basis. -/
theorem dualLattice_eq_hom_iff {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) :
    (∀ g : Λ →ₗ[ℤ] ℤ, Algebra.linearMap ℤ ℚ ∘ₗ g ∈ L.dualLattice) ∧
      (L.dualLattice = LinearMap.range (LinearMap.compRight ℤ (Algebra.linearMap ℤ ℚ) :
        (Λ →ₗ[ℤ] ℤ) →ₗ[ℤ] (Λ →ₗ[ℤ] ℚ)) ↔ ∀ i, L.d i = 1) := by
  refine ⟨intDual_mem_dualLattice L, fun h => ?_, fun h => ?_⟩
  · refine (dualLattice_integral_iff L).1 fun φ hφ => ?_
    rw [h] at hφ
    obtain ⟨g, rfl⟩ := LinearMap.mem_range.1 hφ
    exact ⟨g, rfl⟩
  · refine SetLike.coe_injective ?_
    rw [dualLattice_eq_range_of_d_eq_one L h, LinearMap.coe_range]
    rfl

end ClusterAlgebra.FeedLattice.Sanity
end
