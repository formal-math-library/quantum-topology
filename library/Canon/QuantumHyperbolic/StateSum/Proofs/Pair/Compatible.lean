/-
Whitehead's uniqueness of triangulations of class C¹ for a compact space with a marked subset.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Step

/-!
# Compatibility up to isotopy keeping a set

Two complexes of class `C¹` onto a compact space, both cut along a set which about each point
misses a chart or is a linear subspace in it, have piecewise affine change after an isotopy whose
end keeps the set.

## Main results

* `SpineCalculus.exists_isotopic_compatible_keeping`
-/

open Set Filter Geometry Metric Function
open scoped Topology NNReal

namespace SpineCalculus

open Canon

variable {E E₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]
  [T2Space M] [CompactSpace M]
  {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E}
  {L : SimplicialComplex ℝ E₂} {f : E → M} {g : E₂ → M} {X : Set M}

/-- **Whitehead's theorem for pairs.** Two complexes of class `C¹` onto a compact space, cut along
the same set, flat in charts, have piecewise affine change after the first is moved by a
homeomorphism isotopic to the identity which keeps the set. -/
theorem exists_isotopic_compatible_keeping [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂]
    [FiniteDimensional ℝ F] (hat : IsC1Atlas 𝔄) (hf : IsC1Complex 𝔄 K f)
    (hg : IsC1Complex 𝔄 L g) (hfs : f '' K.space = univ) (hgs : g '' L.space = univ)
    (hcf : IsCutAlong K f X) (hcg : IsCutAlong L g X)
    (hX : ∀ p : M, ∃ φ ∈ 𝔄, p ∈ φ.source ∧
      (Disjoint φ.source X ∨ ∃ Λ : Submodule ℝ F, ∀ q ∈ φ.source, q ∈ X ↔ φ q ∈ Λ)) :
    ∃ h : M ≃ₜ M, IsIsotopicToIdRel ∅ h ∧ h '' X = X ∧
      IsCompatibleOn K (h ∘ f) L g univ := by
  classical
  choose φ hφ hpφ hflat using hX
  choose C hC hpC hCφ using fun p => exists_compact_between (isCompact_singleton (x := p))
    (φ p).open_source (singleton_subset_iff.2 (hpφ p))
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun p => interior (C p))
    (fun _ => isOpen_interior) fun p _ => mem_iUnion.2 ⟨p, hpC p rfl⟩
  suffices key : ∀ P : Finset M, ∃ (K₁ : SimplicialComplex ℝ E) (L₁ : SimplicialComplex ℝ E₂)
      (Φ Γ : M ≃ₜ M) (U : Set M),
      IsCutAlong K₁ (Φ ∘ f) X ∧ IsCutAlong L₁ (Γ ∘ g) X ∧
      (∀ p, Φ p ∈ X ↔ p ∈ X) ∧ (∀ p, Γ p ∈ X ↔ p ∈ X) ∧
      IsIsotopicToIdRel ∅ Φ ∧ IsIsotopicToIdRel ∅ Γ ∧
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
      K₁.space = K.space ∧ L₁.space = L.space ∧
      IsOpen U ∧ (⋃ p ∈ P, C p) ⊆ U ∧ IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) U by
    obtain ⟨K₁, L₁, Φ, Γ, U, -, -, hΦX, hΓX, hΦ, hΓ, -, hg₁, hK₁, hL₁, -, hCU, hc⟩ := key T
    refine ⟨Φ.trans Γ.symm, hΦ.trans hΓ.symm, ?_, ?_⟩
    · ext p
      rw [(Φ.trans Γ.symm).image_eq_preimage_symm, mem_preimage]
      change Φ.symm (Γ p) ∈ X ↔ p ∈ X
      rw [← hΦX, Φ.apply_symm_apply, hΓX]
    · have hU : ∀ p, p ∈ U := fun p => hCU (by
        obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hT (mem_univ p))
        exact mem_iUnion₂.2 ⟨q, hq, interior_subset hpq⟩)
      refine (hc.mono fun z hz => ⟨hK₁ ▸ hz.1, hU _⟩).congr fun z hz => ?_
      obtain ⟨y, hy, hyz⟩ : Γ.symm (Φ (f z)) ∈ g '' L.space := hgs ▸ mem_univ _
      change invFunOn g L.space (Γ.symm (Φ (f z))) = invFunOn (Γ ∘ g) L₁.space (Φ (f z))
      have hyz' : (Γ ∘ g) y = Φ (f z) := by
        rw [comp_apply, hyz, Γ.apply_symm_apply]
      rw [← hyz, hg.injOn.leftInvOn_invFunOn hy, ← hyz']
      exact (hg₁.injOn.leftInvOn_invFunOn (hL₁.symm ▸ hy)).symm
  intro P
  induction P using Finset.induction with
  | empty =>
    exact ⟨K, L, Homeomorph.refl M, Homeomorph.refl M, ∅, hcf, hcg, fun _ => Iff.rfl,
      fun _ => Iff.rfl, isIsotopicToIdRel_refl ∅, isIsotopicToIdRel_refl ∅, hf, hg, rfl, rfl,
      isOpen_empty, by simp, by
        refine (IsPiecewiseAffineOn.mono (s := (∅ : Set E)) ?_ fun z hz => hz.2).congr
          fun _ _ => rfl
        exact isPiecewiseAffineOn_of_locally fun z hz => hz.elim⟩
  | insert p P _ ih =>
    obtain ⟨K₁, L₁, Φ, Γ, U, hcf₁, hcg₁, hΦX, hΓX, hΦ, hΓ, hf₁, hg₁, hK₁, hL₁, hU, hPU, hc⟩ := ih
    have hfim : (Φ ∘ f) '' K₁.space = univ := by
      rw [image_comp, hK₁, hfs, image_univ, Φ.range_coe]
    have hgim : (Γ ∘ g) '' L₁.space = univ := by
      rw [image_comp, hL₁, hgs, image_univ, Γ.range_coe]
    obtain ⟨K₂, L₂, Φ', Γ', U', hcf₂, hcg₂, hΦ'X, hΓ'X, hf₂, hg₂, hK₂, hL₂, hΦ', hΓ', -, -, hU',
      hPU', hc'⟩ := exists_compatible_step_keeping hat hf₁ hg₁ (hfim.trans hgim.symm).subset hU hc
        (P.finite_toSet.isCompact_biUnion fun q _ => hC q) hPU (hφ p) (φ p).open_source
        subset_rfl (hfim ▸ subset_univ _) (hC p) (hCφ p) hcf₁ hcg₁ (hflat p)
    refine ⟨K₂, L₂, Φ.trans Φ', Γ.trans Γ', U', hcf₂, hcg₂,
      fun q => (hΦ'X (Φ q)).trans (hΦX q), fun q => (hΓ'X (Γ q)).trans (hΓX q),
      hΦ.trans (hΦ'.mono (empty_subset _)), hΓ.trans (hΓ'.mono (empty_subset _)), hf₂, hg₂,
      hK₂.trans hK₁, hL₂.trans hL₁, hU', ?_, hc'⟩
    rw [Finset.set_biUnion_insert, union_comm]
    exact hPU'

end SpineCalculus
