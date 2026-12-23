/-
The circle of a birth of indices one and two read in space off a surgery link.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Position
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Space

/-!
# The circle read off a surgery link

A surgery onto a copy of the old level can be moved so that the tube about the circle of a birth
comes from a tube in space off the surgery link and off the loops read there.  A ball about the
circle in the coordinates of the graph is embedded in space off both, the loop of the tube has
framing number zero and bounds a disc in the image of the ball.

## Main results

* `HandleCalculus.exists_ring_reading`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

/-- The four-space of the chart. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3}
  {j : Y.carrier → M} {F K : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3}
  {ψ : SphereThree → Y.carrier} {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}
  {T : Fin K.numComponents → ℝ → TangentBundle (𝓡 3) Y.carrier}

/-- **The circle read off a surgery link.** -/
theorem exists_ring_reading (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    {C : OpenPartialHomeomorph M E4} {a : ℝ}
    (hC : C ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (hball : closedBall (0 : E4) 128 ⊆ C.target)
    (hcut : ∀ x ∈ C.source, N.cut x = a * Cerf.birthFlat (C x))
    (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hd : Disjoint K.toFramedLink.image F.toFramedLink.image)
    (hread : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (K.toFramedLink.band i t) = T i t)
    (hT : ∀ i t, j (T i t).proj ∉ C.source) :
    ∃ (ψ' : SphereThree → Y.carrier) (σ' : Fin F.numComponents → ℝ × ℂ → Y.carrier)
      (D : SpatialFramedLink) (τD : Fin D.numComponents → ℝ × ℂ → E3) (G : E3 → E3) (V : Set E3)
      (d : ℂ → E3),
      F.toLink.IsSurgeryGluing Y.orientation τ ψ' σ' ∧
      (∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) (K.toFramedLink.band i t) = T i t) ∧
      D.numComponents = 1 ∧ (∀ i, D.framingNumber i = 0) ∧
      D.toLink.HasTubeFramings τD D.framingNumber ∧ IsOpen V ∧ closedBall 0 8 ⊆ V ∧
      ContDiffOn ℝ ∞ G V ∧ InjOn G V ∧ (∀ x ∈ V, Bijective (fderiv ℝ G x)) ∧
      Disjoint (G '' closedBall 0 8) (K.toFramedLink.image ∪ F.toFramedLink.image) ∧
      (∀ i p, τD i p = G (ringCoord p)) ∧
      (∀ i p, j (ψ' (toSphereThree (τD i p))) = C.symm (ringTube p)) ∧
      ContDiff ℝ ∞ d ∧ (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧ InjOn d (closedBall 0 1) ∧
      (∀ i, range (D.curve i) = d '' sphere 0 1) ∧ ∀ z, d z ∈ G '' closedBall 0 8 := by
  obtain ⟨E, hE, hEs, hEd, hjE⟩ := exists_flat_embedding hN hj hC hball hcut
  set b := OpenPartialHomeomorph.univBall (0 : E3) (100 : ℝ)
  have hbt : b.target = ball (0 : E3) 100 :=
    OpenPartialHomeomorph.univBall_target _ (by norm_num)
  have hbc : ContinuousOn b.symm (ball (0 : E3) 100) := hbt ▸ b.continuousOn_symm
  have hbs : ContDiffOn ℝ ∞ b.symm (ball (0 : E3) 100) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm
  have h80 : closedBall (0 : E3) 80 ⊆ ball 0 100 := closedBall_subset_ball (by norm_num)
  have hTE : ∀ i t, (T i t).proj ∉ range E := by
    rintro i t ⟨x, hx⟩
    refine hT i t (hx ▸ ?_)
    rw [hjE]
    refine C.map_target (hball (mem_closedBall_zero_iff.2 (norm_flatPoint_lt ?_).le))
    have h := b.map_source (x := x)
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rw [hbt] at h
    exact mem_ball_zero_iff.1 h
  obtain ⟨ψ', σ', g', hread', G, U, hU, hBU, hG, hGi, hGd, hGx⟩ :=
    exists_gluing_reading g hd hread hE hEs hEd hTE
      ((isCompact_closedBall (0 : E3) 80).image_of_continuousOn (hbc.mono h80))
  -- the reading in the coordinates of the graph
  set V : Set E3 := ball 0 100 ∩ b.symm ⁻¹' U
  have hV : IsOpen V := hbc.isOpen_inter_preimage isOpen_ball hU
  have h8 : closedBall (0 : E3) 8 ⊆ V := fun x hx =>
    have h : x ∈ closedBall (0 : E3) 80 := closedBall_subset_closedBall (by norm_num) hx
    ⟨h80 h, hBU (mem_image_of_mem _ h)⟩
  have hbd : ∀ x ∈ V, HasFDerivAt b.symm (fderiv ℝ b.symm x) x := fun x hx =>
    ((hbs.contDiffAt (isOpen_ball.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt
  have hbi : ∀ x ∈ V, Injective (fderiv ℝ b.symm x) := fun x hx u v e => by
    have hc := (((OpenPartialHomeomorph.contDiff_univBall (c := (0 : E3)) (r := 100) (n := ⊤)
      ).differentiable (by simp) (b.symm x)).hasFDerivAt.comp x (hbd x hx))
    have he : HasFDerivAt (fun y => b (b.symm y)) (ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hx.1)
        fun y hy => b.right_inv (hbt ▸ hy))
    have hu := DFunLike.congr_fun (he.unique hc) u
    have hv := DFunLike.congr_fun (he.unique hc) v
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, e] at hu hv
    exact hu.trans hv.symm
  set G₀ : E3 → E3 := G ∘ b.symm
  have hG₀ : ContDiffOn ℝ ∞ G₀ V := hG.comp (hbs.mono fun x hx => hx.1) fun x hx => hx.2
  have hG₀i : InjOn G₀ V := fun x hx y hy e =>
    b.symm.injOn (show x ∈ b.target by rw [hbt]; exact hx.1)
      (show y ∈ b.target by rw [hbt]; exact hy.1) (hGi hx.2 hy.2 e)
  have hG₀d : ∀ x ∈ V, Bijective (fderiv ℝ G₀ x) := fun x hx => by
    have hi : Injective (fderiv ℝ G₀ x) := by
      rw [(((hG.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by simp)).hasFDerivAt.comp x
        (hbd x hx)).fderiv]
      exact (hGd _ hx.2).1.comp (hbi x hx)
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ G₀ x).toLinearMap)).1 hi⟩
  obtain ⟨D, τD, hD, hf, hτD, hτG, d, hdc, hdi, hdj, hdr, hdG⟩ :=
    exists_ring_in_space hV h8 hG₀ hG₀i hG₀d
  have hS : ∀ x ∈ closedBall (0 : E3) 8,
      G₀ x ∉ K.toFramedLink.image ∪ F.toFramedLink.image ∧
        j (ψ' (toSphereThree (G₀ x))) = C.symm (flatPoint x) := fun x hx => by
    obtain ⟨hF, hK, hr⟩ := hGx _ (h8 hx).2
    refine ⟨fun h => h.elim hK hF, ?_⟩
    show j (ψ' (toSphereThree (G (b.symm x)))) = _
    rw [hr, hjE, b.right_inv (hbt ▸ (h8 hx).1)]
  refine ⟨ψ', σ', D, τD, G₀, V, d, g', hread', hD, hf, hτD, hV, h8, hG₀, hG₀i, hG₀d, ?_, hτG,
    fun i p => ?_, hdc, hdi, hdj, hdr, hdG⟩
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact (hS x hx).1
  · rw [hτG, (hS _ (mem_closedBall_zero_iff.2 (norm_ringCoord_le p))).2, flatPoint_ringCoord]

end HandleCalculus

end
