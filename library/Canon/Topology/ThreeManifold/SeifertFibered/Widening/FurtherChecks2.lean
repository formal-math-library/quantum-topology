import Canon.Topology.ThreeManifold.SeifertFibered

namespace SeifertFibration

universe u v

/-- Every fibre of a Seifert fibration is a circle: `p⁻¹(b) ≃ₜ S¹` for each `b` (the clause
cited in `SeifertFibration`'s docstring). The local model at
`b` carries `p⁻¹(b)` onto the fibre of `(z, u) ↦ z^{q_b} u^{-k}` over `0`, which is the core
circle `{0} × S¹` since `q_b ≥ 1`.
See more: Thurston, The geometry and topology of three-manifolds, p. 64, prose.
Catalogue: qt-def-seifert-fibration. -/
theorem nonempty_fibre_homeomorph_circle {M : Type u} {B : Type v} [TopologicalSpace M]
    [TopologicalSpace B] [T2Space M] [T2Space B] (S : SeifertFibration M B) (b : B) :
    Nonempty (S.proj ⁻¹' {b} ≃ₜ Circle) := by
  obtain ⟨U, -, hb, k, -, φ, ψ, h0, hcomm⟩ := S.exists_localModel b
  have hq : S.multiplicity b ≠ 0 := by
    intro hq
    obtain ⟨m, rfl⟩ := S.surjective b
    have h := hcomm ⟨m, hb⟩
    rw [h0, hq, localModel, pow_zero, one_mul] at h
    exact Circle.coe_ne_zero _ h.symm
  have key : ∀ x : S.proj ⁻¹' U, S.proj x = b ↔ (φ x).1 = 0 := by
    intro x
    have e : S.proj x = b ↔ ψ ⟨S.proj x, x.2⟩ = ψ ⟨b, hb⟩ := by
      rw [ψ.injective.eq_iff, Subtype.mk.injEq]
    rw [e, h0, hcomm, localModel, mul_eq_zero, pow_eq_zero_iff hq,
      or_iff_left (Circle.coe_ne_zero _)]
  let f : Circle → S.proj ⁻¹' {b} := fun u =>
    ⟨(φ.symm (0, u) : M), (key _).2 (by rw [φ.apply_symm_apply])⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp
      (φ.symm.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _
  have hinj : Function.Injective f := by
    intro u u' h
    have h' := congrArg Subtype.val h
    have h1 : φ.symm (0, u) = φ.symm (0, u') := Subtype.val_injective h'
    exact (Prod.mk.inj (φ.symm.injective h1)).2
  have hsurj : Function.Surjective f := by
    rintro ⟨m, hm⟩
    have hmU : m ∈ S.proj ⁻¹' U := by
      show S.proj m ∈ U
      rw [show S.proj m = b from hm]
      exact hb
    have h1 := (key ⟨m, hmU⟩).1 hm
    have h2 : ((0 : ℂ), (φ ⟨m, hmU⟩).2) = φ ⟨m, hmU⟩ := Prod.ext h1.symm rfl
    refine ⟨(φ ⟨m, hmU⟩).2, Subtype.ext ?_⟩
    show ((φ.symm (0, (φ ⟨m, hmU⟩).2) : S.proj ⁻¹' U) : M) = m
    rw [h2, φ.symm_apply_apply]
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf).symm⟩

end SeifertFibration
