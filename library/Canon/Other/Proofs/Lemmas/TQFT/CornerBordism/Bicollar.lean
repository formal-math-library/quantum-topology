import Canon.Other.Proofs.Lemmas.Manifold.FibreInterpolation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Isotopy

/-!
# Mapping cylinders of maps that move points along a bicollar

A diffeomorphism of a bordism relative to the boundary which is supported in a bicollar and keeps
its fibres has the mapping cylinder of the identity.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W : Bordism X Y}

/-- A diffeomorphism relative to the boundary which is the identity off `σ (Z × [-a, a])` and
maps each point `σ (z, r)` into the fibre of `z` has a mapping cylinder equivalent to the
identity, for an injective local diffeomorphism `σ : Z × ℝ → W`. -/
theorem isEquivalent_mappingCylinder_refl_of_bicollar (θ : Bordism.Iso W W)
    {Z : ClosedOrientedManifold d} {σ : Z.carrier × ℝ → W.carrier} (hinj : Injective σ)
    (hσ : IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞ σ) {a : ℝ}
    (hfix : ∀ w ∉ σ '' (univ ×ˢ Icc (-a) a), θ.toDiffeomorph w = w)
    (hfib : ∀ z r, ∃ r', θ.toDiffeomorph (σ (z, r)) = σ (z, r')) :
    IsEquivalent (mappingCylinder_o θ) (refl W) := by
  obtain ⟨G, hG, hGfix, hG₀, hG₁⟩ := exists_family_of_fibrewise hinj hσ θ.toDiffeomorph hfix hfib
  have hclosed : IsClosed (σ '' (univ ×ˢ Icc (-a) a)) :=
    ((isCompact_univ.prod isCompact_Icc).image hσ.contMDiff.continuous).isClosed
  have hbd : ∀ w ∈ (collarModel d).boundary W.carrier, w ∉ σ '' (univ ×ˢ Icc (-a) a) := by
    rintro _ hw ⟨q, -, rfl⟩
    have hq : q ∈ ((𝓡 d).prod 𝓘(ℝ)).boundary (Z.carrier × ℝ) :=
      hσ.preimage_boundary (by simp) ▸ hw
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact hq
  have hoff : ∀ {A : ClosedOrientedManifold d} (c : A.Collar → W.carrier), Continuous c →
      (∀ x, c (x, 0) ∈ (collarModel d).boundary W.carrier) →
      ∀ x, ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)), ∀ t, G t (c p) = c p := fun c hc hb x ↦ by
    filter_upwards [hc.continuousAt.eventually_mem
      (hclosed.isOpen_compl.mem_nhds (hbd _ (hb x)))] with p hp t
    exact hGfix t _ hp
  have hin := hoff W.inCollar W.isOpenEmbedding_inCollar.continuous
    fun x ↦ W.boundary_eq ▸ Or.inl ⟨(x, 0), rfl, rfl⟩
  have hout := hoff W.outCollar W.isOpenEmbedding_outCollar.continuous
    fun y ↦ W.boundary_eq ▸ Or.inr ⟨(y, 0), rfl, rfl⟩
  have hor : ∀ t, IsOrientationPreserving W.orientation W.orientation (G t) := fun t w ↦ by
    have hid : (G 0 : W.carrier → W.carrier) = id := funext hG₀
    have h := preservesOrientation_family (f := fun p : ℝ × W.carrier ↦ G (p.1 * t) p.2) (x := w)
      (fun s ↦ ((hG.comp ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd)) (s, w)).of_le
        (by simp))
      (fun s ↦ bijective_differential ((G (s * t)).isLocalDiffeomorph w) (by simp))
      (W.orientation.orient w) W.orientation (by
        simp only [zero_mul, hG₀]
        exact isOrientationPreserving_id W.orientation w)
    simpa using h
  let Φ : ℝ → Bordism.Iso W W := fun t ↦ ⟨G t, hor t, fun x ↦ (hin x).mono fun p hp ↦ hp t,
    fun y ↦ (hout y).mono fun p hp ↦ hp t⟩
  have h := isEquivalent_mappingCylinder_of_family Φ hG hin hout
  have h₀ : Φ 0 = Bordism.Iso.refl W := by
    have hd : G 0 = Diffeomorph.refl _ _ _ := Diffeomorph.ext hG₀
    simp only [Φ, Bordism.Iso.refl, hd]
  have h₁ : Φ 1 = θ := by
    obtain ⟨θ', h₁, h₂, h₃⟩ := θ
    have hd : G 1 = θ' := Diffeomorph.ext hG₁
    simp only [Φ, hd]
  rw [h₀, h₁] at h
  exact h.symm

end Canon.CornerBordism
