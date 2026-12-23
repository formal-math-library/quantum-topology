import Canon.Topology.FiberBundle.Classical.Sanity

open Bundle Set Topology
open scoped LinearAlgebra.Projectivization
noncomputable section
namespace Bundle

section Regime

/-- Under the source's hypotheses: for fibres that are inner-product spaces over `𝕜 = ℝ` or `ℂ`,
the norm is the length defined by the inner product, so `p ∈ S(E)` exactly when
`re ⟪p.2, p.2⟫ = 1`: Hatcher's unit vectors of a bundle with an inner product.
Catalogue: ht-def-sphere-bundle. -/
theorem mem_sphereBundle_iff_re_inner_self {B : Type*} (𝕜 : Type*) [RCLike 𝕜] (F : Type*)
    (E : B → Type*) [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace 𝕜 (E b)]
    (p : TotalSpace F E) :
    p ∈ sphereBundle F E ↔ RCLike.re (inner 𝕜 p.2 p.2) = (1 : ℝ) := by
  change ‖p.2‖ = 1 ↔ _
  rw [inner_self_eq_norm_sq (𝕜 := 𝕜), pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- Under the source's hypotheses (inner-product fibres), `p ∈ D(E)` exactly when
`re ⟪p.2, p.2⟫ ≤ 1`. This matches Hatcher's description of `D(E)` as the vectors of length at
most `1`.
Catalogue: ht-def-disk-bundle-d-e. -/
theorem mem_unitDiskBundle_iff_re_inner_self {B : Type*} (𝕜 : Type*) [RCLike 𝕜] (F : Type*)
    (E : B → Type*) [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace 𝕜 (E b)]
    (p : TotalSpace F E) :
    p ∈ unitDiskBundle F E ↔ RCLike.re (inner 𝕜 p.2 p.2) ≤ (1 : ℝ) := by
  change ‖p.2‖ ≤ 1 ↔ _
  rw [inner_self_eq_norm_sq (𝕜 := 𝕜), sq_le_one_iff₀ (norm_nonneg _)]

/-- An example outside the source's setting: here the fibres
carry only a `Norm`, with no axioms. For the fibre norm that is the constant `1` on `Unit × ℝ`,
the zero vector lies in `S(E)`. When the norm is the length of an inner product, the zero vector
is never in `S(E)` (`Bundle.ne_zero_of_mem_sphereBundle`).
Catalogue: ht-def-sphere-bundle. -/
theorem zero_mem_sphereBundle_const_norm :
    (⟨(), 0⟩ : TotalSpace ℝ (Trivial Unit ℝ)) ∈
      @sphereBundle Unit ℝ (Trivial Unit ℝ) (fun _ ↦ ⟨fun _ ↦ 1⟩) :=
  rfl

/-- An example outside the source's setting: for the fibre norm
that is the constant `2` on `Unit × ℝ` (no axioms), the zero vector is not in `D(E)`. When the
norm is the length of an inner product, the zero section always lies in `D(E)`.
Catalogue: ht-def-disk-bundle-d-e. -/
theorem zero_notMem_unitDiskBundle_const_norm :
    (⟨(), 0⟩ : TotalSpace ℝ (Trivial Unit ℝ)) ∉
      @unitDiskBundle Unit ℝ (Trivial Unit ℝ) (fun _ ↦ ⟨fun _ ↦ 2⟩) := by
  change ¬ ((2 : ℝ) ≤ 1)
  norm_num

/-- Recovers the topology given in the source: for `k ≥ 1` and a continuous projection
`P(E) → B`, the topology of `F_k(E)` is just the subspace topology of `P(E)ᵏ`, as in Hatcher; the
factor `B` adds nothing.
Catalogue: ht-def-flag-bundle-f-e. -/
theorem flagBundle_topologicalSpace_eq_induced_pi {B : Type*} [TopologicalSpace B] (𝕜 : Type*)
    [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (E : B → Type*)
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace 𝕜 (E b)]
    [TopologicalSpace (TotalSpace F E)] (k : ℕ) (hk : 0 < k)
    (hπ : Continuous (TotalSpace.proj : TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E) → B)) :
    FlagBundle.TotalSpace.topologicalSpace 𝕜 E k =
      TopologicalSpace.induced (fun p : TotalSpace
          {L : Fin k → ℙ 𝕜 F // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
          (FlagBundle 𝕜 E k) ↦
        fun i ↦ (⟨p.proj, p.2.1 i⟩ : TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E))) inferInstance := by
  apply le_antisymm
  · have hind : Continuous fun p : TotalSpace
        {L : Fin k → ℙ 𝕜 F // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
        (FlagBundle 𝕜 E k) ↦
        (p.proj, fun i ↦ (⟨p.proj, p.2.1 i⟩ : TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E))) :=
      continuous_induced_dom
    exact continuous_iff_le_induced.1 hind.snd
  · let _ : TopologicalSpace (TotalSpace
        {L : Fin k → ℙ 𝕜 F // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
        (FlagBundle 𝕜 E k)) :=
      TopologicalSpace.induced (fun p ↦ fun i ↦
        (⟨p.proj, p.2.1 i⟩ : TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E))) inferInstance
    have hg : Continuous fun p : TotalSpace
        {L : Fin k → ℙ 𝕜 F // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
        (FlagBundle 𝕜 E k) ↦
        fun i ↦ (⟨p.proj, p.2.1 i⟩ : TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E)) :=
      continuous_induced_dom
    exact continuous_iff_le_induced.1
      ((hπ.comp ((continuous_apply ⟨0, hk⟩).comp hg)).prodMk hg)

/-- Recovers the topology given in the source: for `k ≥ 1` and a continuous projection `E → B`,
the topology of `V_k(E)` is just the subspace topology of `S(E)ᵏ`, as in Hatcher; the factor `B`
adds nothing.
Catalogue: ht-def-stiefel-bundle-v-e. -/
theorem stiefelBundle_topologicalSpace_eq_induced_pi_sphereBundle {B : Type*} [TopologicalSpace B]
    (𝕜 : Type*) [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (E : B → Type*) [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace 𝕜 (E b)]
    [TopologicalSpace (TotalSpace F E)] (k : ℕ) (hk : 0 < k)
    (hπ : Continuous (TotalSpace.proj : TotalSpace F E → B)) :
    StiefelBundle.TotalSpace.topologicalSpace 𝕜 E k =
      TopologicalSpace.induced (fun p : TotalSpace (OrthonormalStiefelManifold 𝕜 F k)
          (StiefelBundle 𝕜 E k) ↦
        fun i ↦ (⟨⟨p.proj, p.2.1 i⟩, p.2.2.1 i⟩ : sphereBundle F E)) inferInstance := by
  apply le_antisymm
  · have hind : Continuous fun p : TotalSpace (OrthonormalStiefelManifold 𝕜 F k)
        (StiefelBundle 𝕜 E k) ↦ (p.proj, fun i ↦ (⟨p.proj, p.2.1 i⟩ : TotalSpace F E)) :=
      continuous_induced_dom
    exact continuous_iff_le_induced.1
      (continuous_pi fun i ↦ ((continuous_apply i).comp hind.snd).subtype_mk _)
  · let _ : TopologicalSpace (TotalSpace (OrthonormalStiefelManifold 𝕜 F k)
        (StiefelBundle 𝕜 E k)) :=
      TopologicalSpace.induced (fun p ↦
        fun i ↦ (⟨⟨p.proj, p.2.1 i⟩, p.2.2.1 i⟩ : sphereBundle F E)) inferInstance
    have hg : Continuous fun p : TotalSpace (OrthonormalStiefelManifold 𝕜 F k)
        (StiefelBundle 𝕜 E k) ↦ fun i ↦ (⟨⟨p.proj, p.2.1 i⟩, p.2.2.1 i⟩ : sphereBundle F E) :=
      continuous_induced_dom
    have hv : Continuous fun p : TotalSpace (OrthonormalStiefelManifold 𝕜 F k)
        (StiefelBundle 𝕜 E k) ↦ fun i ↦ (⟨p.proj, p.2.1 i⟩ : TotalSpace F E) :=
      continuous_pi fun i ↦ continuous_subtype_val.comp ((continuous_apply i).comp hg)
    exact continuous_iff_le_induced.1
      ((hπ.comp ((continuous_apply ⟨0, hk⟩).comp hv)).prodMk hv)

end Regime

end Bundle
end
