import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum

namespace Matrix.RootDatum.IsDualWeylVector

variable {I : Type*} {C : Matrix I I ℤ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : C.RootDatum X Y}

/-- Two dual Weyl vectors `ρ^∨, ρ'^∨ : X → ℚ` (`ρ^∨(α_i) = ρ'^∨(α_i) = 1` for all `i`) are equal
when every `μ ∈ X` has an integer `n ≠ 0` with `n μ` in the `ℤ`-span of the simple roots.
Catalogue: qt-not-root-datum-symmetrized-pairing-weyl-vectors-and-weight-tuple. -/
theorem eq_of_forall_smul_mem_span {ρv ρv' : X →ₗ[ℤ] ℚ} (h : D.IsDualWeylVector ρv)
    (h' : D.IsDualWeylVector ρv')
    (hspan : ∀ μ : X, ∃ n : ℤ, n ≠ 0 ∧ n • μ ∈ Submodule.span ℤ (Set.range D.simpleRoot)) :
    ρv = ρv' := by
  have hon : Set.EqOn ρv ρv' (Submodule.span ℤ (Set.range D.simpleRoot)) := by
    refine LinearMap.eqOn_span' ?_
    rintro _ ⟨i, rfl⟩
    rw [h i, h' i]
  ext μ
  obtain ⟨n, hn, hmem⟩ := hspan μ
  have key := hon hmem
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at key
  exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hn) key

end Matrix.RootDatum.IsDualWeylVector
