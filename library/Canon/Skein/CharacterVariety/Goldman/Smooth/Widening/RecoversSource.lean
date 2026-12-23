import Canon.Skein.CharacterVariety.Goldman.Smooth.Sanity

open scoped MatrixGroups DualNumber
open Matrix
noncomputable section
namespace GoldmanSmoothSanity

section MinimalCentralizerRegime

open GeneralLinearGroup

/-- Relation to the source's definition: for `G ≤ GL_n(k)`, `k`
algebraically closed, `Hom(Γ, G)⁻` (`adMinimalCentralizerLocus`) is the auxiliary
`minimalCentralizerLocus` at the library's adjoint representation `adRepresentation G` on
`Lie(G)`.
Catalogue: qt-def-smooth-locus-of-the-representation-variety. -/
theorem adMinimalCentralizerLocus_eq_minimalCentralizerLocus {n k Γ : Type} [Fintype n]
    [DecidableEq n] [Field k] [IsAlgClosed k] [Group Γ] (G : Subgroup (GL n k)) :
    adMinimalCentralizerLocus Γ G =
      CharacterVariety.minimalCentralizerLocus (adRepresentation G) := rfl

/-- Outside the source's setting (`dim 𝔤 = ∞`): `ℚˣ` acting by
scalars has no nonzero invariants, yet the trivial `φ` lies in the locus on `𝔤 = ℕ →₀ ℚ`, both
ranks being `0` by convention; on the finite-dimensional `𝔤 = ℚ` it does not (`1 ≠ 0`).
Catalogue: qt-def-smooth-locus-of-the-representation-variety. -/
theorem one_mem_minimalCentralizerLocus_infinite :
    (1 : FreeGroup (Fin 2) →* ℚˣ) ∈ CharacterVariety.minimalCentralizerLocus
        ((algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ))).toMonoidHom.comp (Units.coeHom ℚ)) ∧
      (1 : FreeGroup (Fin 2) →* ℚˣ) ∉ CharacterVariety.minimalCentralizerLocus
        ((algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom.comp (Units.coeHom ℚ)) := by
  have hbot : ∀ (V : Type) [AddCommGroup V] [Module ℚ V],
      Representation.invariants
        ((algebraMap ℚ (Module.End ℚ V)).toMonoidHom.comp (Units.coeHom ℚ)) = ⊥ :=
    fun V _ _ => eq_bot_iff.2 fun v hv => by
      have h := hv (Units.mk0 2 two_ne_zero)
      simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, Units.val_mk0,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Module.algebraMap_end_apply,
        two_smul] at h
      exact (Submodule.mem_bot ℚ).2 (by simpa using h)
  have htop : ∀ (V : Type) [AddCommGroup V] [Module ℚ V], Representation.invariants
      (((algebraMap ℚ (Module.End ℚ V)).toMonoidHom.comp (Units.coeHom ℚ)).comp
        (1 : FreeGroup (Fin 2) →* ℚˣ)) = ⊤ :=
    fun V _ _ => eq_top_iff.2 fun v _ g => by simp
  have hinf : Module.finrank ℚ (ℕ →₀ ℚ) = 0 := by
    rw [Module.finrank, rank_finsupp_self, Cardinal.mk_nat, Cardinal.lift_aleph0,
      Cardinal.aleph0_toNat]
  refine ⟨?_, fun h => ?_⟩
  · show Module.finrank ℚ _ = Module.finrank ℚ _
    rw [htop, hbot, finrank_top, finrank_bot, hinf]
  · have h' : Module.finrank ℚ (Representation.invariants
        (((algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom.comp (Units.coeHom ℚ)).comp
          (1 : FreeGroup (Fin 2) →* ℚˣ))) = Module.finrank ℚ (Representation.invariants
        ((algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom.comp (Units.coeHom ℚ))) := h
    rw [htop, hbot, finrank_top, finrank_bot, Module.finrank_self] at h'
    exact one_ne_zero h'

end MinimalCentralizerRegime

end GoldmanSmoothSanity
end
