/-
The canonical basis of an integrable highest weight module of the quantum group of a root datum:
proof.
-/
import Mathlib.Algebra.Module.LinearMap.Rat
import Canon.StandardForms.CanonicalBasis.HighestWeight.Statements
import Canon.Lemmas.StandardForms.CanonicalBasis.Presented

/-!
# The canonical basis of an integrable highest weight module: proof

The statement is deduced from the earlier theorem on Lusztig's quotient of `f` by the transfer
lemmas of `Canon/Lemmas/StandardForms/CanonicalBasis`.
-/

namespace StandardForms.CanonicalBasis

open QuantumGroup

universe w

/-- Lusztig's theorem on the canonical basis of an integrable highest weight module of the
quantum group of a root datum.

Route: reduction to the proved theorem on Lusztig's quotient of `f`.  The map `f → U⁻`,
`θ_i ↦ F_i`, is an isomorphism for every lattice datum by the quantum Gabber–Kac theorem
(`QuantumGroup.LusztigAlgebraB.mk_eq_zero_iff_mkAlgHom_serreRel_eq_zero`; Lusztig 33.1.3); it
matches the integral forms and the bar involutions (`StandardForms.CanonicalBasis.map_integralForm`,
`negHom_bar`).  A highest weight vector in an integrable module is killed by
`F_i ^ (⟨h_i, λ⟩ + 1)` (`QuantumGroup.Uq.F_pow_succ_smul_eq_zero`, the string of quantum `sl₂`),
and Lusztig's quotient of `f` is simple over `U`
(`QuantumGroup.IntegrableModule.RootForm.vector_mem_of_opE_mem`; Lusztig 6.2.3, there by the
Casimir operator, here by the grand loop), so every such module is that quotient
(`StandardForms.CanonicalBasis.exists_linearEquiv`).  The bases, the bar invariance and the kernel
come from Kashiwara's global bases (`QuantumGroup.IntegrableModule.RootForm.canonical_basis_of`)
and the comparison `QuantumGroup.LusztigAlgebraB.canonicalBasis_eq_globalBasis`.  Departure:
this replaces the compatibility of `B` with the left ideals `f θ_i^(n)` (Lusztig 14.3.2,
14.4.11). -/
theorem canonical_basis_integrable_highest_weight_proved {I : Type*} [Finite I] {C : CartanDatum I}
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (D : C.cartan.RootDatumOfType X Y) (lam : X)
    (hlam : (rootDatumLattice D).IsDominant (D.pairing.flip lam).toAddMonoidHom) :
    LusztigAlgebraB.canonicalBasis C = LusztigAlgebraB.integralGlobalBasis C ∧
    IsIntegrableHighestWeight (rootDatumLattice D)
      (PresentedModule (rootDatumLattice D) (D.pairing.flip lam).toAddMonoidHom)
      (D.pairing.flip lam).toAddMonoidHom
      (PresentedModule.vector (rootDatumLattice D) (D.pairing.flip lam).toAddMonoidHom) ∧
    ∀ (V : Type w) [AddCommGroup V] [Module ℚ V] [Module (RatFunc ℚ) V]
      [Module (RationalQuantumGroup (rootDatumLattice D)) V]
      [IsScalarTower (RatFunc ℚ) (RationalQuantumGroup (rootDatumLattice D)) V] (v : V),
      ∀ hV : IsIntegrableHighestWeight (rootDatumLattice D) V (D.pairing.flip lam).toAddMonoidHom v,
      (∃! Φ : PresentedModule (rootDatumLattice D) (D.pairing.flip lam).toAddMonoidHom
          ≃ₗ[RationalQuantumGroup (rootDatumLattice D)] V,
        Φ (PresentedModule.vector (rootDatumLattice D) (D.pairing.flip lam).toAddMonoidHom) = v) ∧
      (∃! ψ : V →ₗ[ℚ] V, IsBarInvolution (rootDatumLattice D) V v hV.highest ψ) ∧
      (LinearIndependent (RatFunc ℚ)
          (fun b : {b : RationalQuantumGroup (rootDatumLattice D) //
              b ∈ negCanonicalBasis (rootDatumLattice D) ∧ b • v ≠ 0} =>
            (b : RationalQuantumGroup (rootDatumLattice D)) • v) ∧
        Submodule.span (RatFunc ℚ)
          ((fun b : RationalQuantumGroup (rootDatumLattice D) => b • v) ''
            {b | b ∈ negCanonicalBasis (rootDatumLattice D) ∧ b • v ≠ 0}) = ⊤ ∧
        LinearIndependent (laurentSubalgebra ℤ ℚ)
          (fun b : {b : RationalQuantumGroup (rootDatumLattice D) //
              b ∈ negCanonicalBasis (rootDatumLattice D) ∧ b • v ≠ 0} =>
            (b : RationalQuantumGroup (rootDatumLattice D)) • v) ∧
        Submodule.span (laurentSubalgebra ℤ ℚ)
          ((fun b : RationalQuantumGroup (rootDatumLattice D) => b • v) ''
            {b | b ∈ negCanonicalBasis (rootDatumLattice D) ∧ b • v ≠ 0}) =
          highestWeightForm (rootDatumLattice D) V v hV.highest) ∧
      (∀ ψ : V →ₗ[ℚ] V, IsBarInvolution (rootDatumLattice D) V v hV.highest ψ →
        ∀ b ∈ negCanonicalBasis (rootDatumLattice D), b • v ≠ 0 → ψ (b • v) = b • v) ∧
      LinearIndependent (RatFunc ℚ)
        (fun b : {b : RationalQuantumGroup (rootDatumLattice D) //
            b ∈ negCanonicalBasis (rootDatumLattice D) ∧ b • v = 0} =>
          (b : RationalQuantumGroup (rootDatumLattice D))) ∧
      ∀ u : RationalQuantumGroup (rootDatumLattice D),
        u ∈ Submodule.span (RatFunc ℚ)
            {b | b ∈ negCanonicalBasis (rootDatumLattice D) ∧ b • v = 0} ↔
          u ∈ Uq.negPart (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (rootDatumLattice D) ∧ u • v = 0 := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_negHom (rootDatumLattice D)
  have hn := apply_root_eq_mul_corootValue hlam
  refine ⟨canonicalBasis_eq_integralGlobalBasis C, ⟨presented_isIntegrable hlam,
    presented_isHighestWeightVector hlam, presented_span_vector⟩, ?_⟩
  intro V _ _ _ _ _ v hV
  have hv := hV.highest
  have hspan := hV.generates
  have hF := fun i => F_pow_succ_smul_highest hn hv i (hV.nilpotent_F i)
  obtain ⟨ψ₀, hψ₀, hψuniq⟩ := existsUnique_bar hn φ hφ hv hF hspan
  have hfield := basis_over_field hn φ hφ hv hF hspan
  have hlaurent := basis_over_laurent hn φ hφ hv hF hspan
  have hker := basis_of_kernel hn φ hφ hv hF
  rw [← negCanonicalBasis_eq_image φ hφ] at hfield hlaurent hker
  refine ⟨existsUnique_equiv hlam hv hF hspan, ⟨ψ₀.toRatLinearMap, hψ₀, fun ψ hψ => ?_⟩,
    ⟨hfield.1, ?_, hlaurent.1, ?_⟩, ?_, hker.1, hker.2⟩
  · exact LinearMap.toAddMonoidHom_injective (hψuniq ψ.toAddMonoidHom hψ)
  · refine Eq.trans (congrArg _ ?_) hfield.2
    ext x
    exact ⟨fun ⟨b, ⟨hb, hb0⟩, e⟩ => ⟨b, hb, hb0, e.symm⟩,
      fun ⟨b, hb, hb0, e⟩ => ⟨b, ⟨hb, hb0⟩, e.symm⟩⟩
  · have hset : (fun b : RationalQuantumGroup (rootDatumLattice D) => b • v) ''
        {b | b ∈ negCanonicalBasis (rootDatumLattice D) ∧ b • v ≠ 0} =
        {x | ∃ b ∈ negCanonicalBasis (rootDatumLattice D), b • v ≠ 0 ∧ x = b • v} := by
      ext x
      exact ⟨fun ⟨b, ⟨hb, hb0⟩, e⟩ => ⟨b, hb, hb0, e.symm⟩,
        fun ⟨b, hb, hb0, e⟩ => ⟨b, ⟨hb, hb0⟩, e.symm⟩⟩
    have himg : (fun u : RationalQuantumGroup (rootDatumLattice D) => u • v) ''
        (Uq.lusztigFormNeg ℤ ℚ (rootDatumLattice D) :
          Set (RationalQuantumGroup (rootDatumLattice D))) =
        {x | ∃ u ∈ Uq.lusztigFormNeg ℤ ℚ (rootDatumLattice D), x = u • v} := by
      ext x
      exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩, fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩⟩
    rw [highestWeightForm, hset, himg, ← hlaurent.2, Submodule.span_eq]
  · intro ψ hψ b hb _
    have hb' : b ∈ φ '' LusztigAlgebraB.canonicalBasis C := negCanonicalBasis_eq_image φ hφ ▸ hb
    have hmem : b ∈ Uq.negPart (RatFunc ℚ) (genericParameter ℚ) (rootDatumLattice D) := by
      obtain ⟨P, -, rfl⟩ := hb'
      rw [← range_negHom φ hφ]
      exact ⟨P, rfl⟩
    exact (hψ b hmem).trans
      (congrArg (fun u : RationalQuantumGroup (rootDatumLattice D) => u • v)
        (bar_eq_of_mem φ hφ hb'))

end StandardForms.CanonicalBasis
