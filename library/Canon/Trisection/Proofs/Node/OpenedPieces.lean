/-
The pieces of a diagram with the corner of the first piece opened.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.HandleCalculus.Corner.PieceMap
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Trisection.Proofs.DiagramPieces
import Canon.Trisection.Proofs.Node.Radial

/-!
# The opened pieces of a diagram

One bending of the tube opens the first piece of a diagram to a half plane along the surface, the
other two pieces to quadrants.  The maps of the models onto the pieces become maps onto the opened
pieces; the one onto the first extends near every point to a local diffeomorphism.

## Main definitions

* `HandleCalculus.openedPart`: an opened piece.
* `HandleCalculus.openedMap`: the map of a model onto it.
* `HandleCalculus.openedAngle`: the angle in the opened tube of an angle of the half disc.
* `HandleCalculus.IsPieceData`: the map of the model onto a piece with its corner chart.

## Main results

* `HandleCalculus.IsPieceData.openedMap_ray`: the opened map on the rays of the corner chart.
* `HandleCalculus.IsPieceData.exists_height_radial`: the height grows radially near the corner.
* `HandleCalculus.IsPieceData.exists_localDiffeomorph`: the local extensions on the first piece.
-/

open Set Filter Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- The bending which closes the first piece takes the downward ray to the angle `4π/3`. -/
theorem sectorProfile_zero_three_halves : sectorProfile 0 (3 * π / 2) = 4 * π / 3 := by
  have hπ := Real.pi_pos
  have hs : stairs (π, π, 3 * π / 2) = 1 / 2 := by
    have hf : ⌊(3 * π / 2 - π) / (2 * π)⌋ = 0 := by
      rw [Int.floor_eq_zero_iff, mem_Ico, le_div_iff₀ (by positivity),
        div_lt_iff₀ (by positivity)]
      constructor <;> linarith
    simp only [stairs, hf, Int.cast_zero, mul_zero, sub_zero, zero_add]
    rw [show (3 * π / 2 - π) / π = 1 / 2 by field_simp; ring, Real.smoothTransition_half]
  rw [sectorProfile, hs]
  simp
  ring

/-- The angle in the opened tube of the angle `θ` of the half disc of the piece `c`. -/
def openedAngle (c : Fin 3) (θ : ℝ) : ℝ :=
  (sectorFamily 0).symm (0, 2 * π * (c : ℝ) / 3 + 2 * θ / 3)

/-- Within the unit disc the opened angle does not depend on the radius. -/
theorem symm_sectorFamily_apply {s : ℝ} (hs : s ≤ 0) (a : ℝ) :
    (sectorFamily 0).symm (s, a) = (sectorFamily 0).symm (0, a) := by
  refine ((sectorFamily 0).strictMono s).injective ?_
  have h : ∀ t ≤ (0 : ℝ), ∀ θ, sectorFamily 0 (t, θ) = sectorProfile 0 θ := fun t ht θ =>
    AngleFamily.ofProfile_of_le _ ht θ
  have h0 : sectorFamily 0 (0, (sectorFamily 0).symm (0, a)) = a := (sectorFamily 0).apply_inv 0 a
  rw [h _ le_rfl] at h0
  show sectorFamily 0 (s, (sectorFamily 0).symm (s, a)) =
    sectorFamily 0 (s, (sectorFamily 0).symm (0, a))
  rw [h s hs ((sectorFamily 0).symm (0, a)), h0]
  exact (sectorFamily 0).apply_inv s a

/-- The opened angle is the one which the bending takes to the angle in the diagram. -/
theorem sectorProfile_openedAngle (c : Fin 3) (θ : ℝ) :
    sectorProfile 0 (openedAngle c θ) = 2 * π * (c : ℝ) / 3 + 2 * θ / 3 := by
  rw [← AngleFamily.ofProfile_of_le (isProfile_sectorProfile 0) (a := 0) le_rfl]
  exact (sectorFamily 0).apply_inv 0 _

/-- The first piece keeps its angles. -/
theorem openedAngle_zero {θ : ℝ} (hθ : θ ∈ Icc 0 π) : openedAngle 0 θ = θ := by
  refine ((sectorFamily 0).strictMono 0).injective ?_
  show sectorFamily 0 (0, openedAngle 0 θ) = sectorFamily 0 (0, θ)
  rw [sectorFamily, AngleFamily.ofProfile_of_le _ le_rfl, AngleFamily.ofProfile_of_le _ le_rfl,
    sectorProfile_openedAngle, sectorProfile_eq 0 hθ]

/-- The common face of the second and the third piece is opened to the downward ray. -/
theorem openedAngle_one_pi : openedAngle 1 π = 3 * π / 2 := by
  refine ((sectorFamily 0).strictMono 0).injective ?_
  show sectorFamily 0 (0, openedAngle 1 π) = sectorFamily 0 (0, 3 * π / 2)
  rw [sectorFamily, AngleFamily.ofProfile_of_le _ le_rfl, AngleFamily.ofProfile_of_le _ le_rfl,
    sectorProfile_openedAngle, sectorProfile_zero_three_halves]
  simp
  ring

variable {S X : Type*}

/-- The piece `c` in the opened coordinates. -/
def openedPart (Φ : S × EuclideanSpace ℝ (Fin 2) → X) (piece : Fin 3 → Set X) (c : Fin 3) :
    Set X :=
  tubeBend Φ (sectorFamily 0) ⁻¹' piece c

/-- A map onto a piece followed by the opening. -/
def openedMap (Φ : S × EuclideanSpace ℝ (Fin 2) → X) (f : EuclideanSpace ℝ (Fin 4) → X)
    (q : EuclideanSpace ℝ (Fin 4)) : X :=
  tubeBend Φ (sectorFamily 0).symm (f q)

/-- The map `f` carries the model onto the piece `c` and `e` is its corner chart at the
surface. -/
structure IsPieceData (T : Trisection.Diagram) {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier)
    (piece : Fin 3 → Set X.carrier) (c : Fin 3) (f : EuclideanSpace ℝ (Fin 4) → X.carrier)
    (e : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)) : Prop where
  /-- The map is continuous on the model. -/
  continuousOn : ContinuousOn f (Trisection.model (T.k c))
  /-- It is injective there. -/
  injOn : InjOn f (Trisection.model (T.k c))
  /-- It covers the piece. -/
  image_eq : f '' Trisection.model (T.k c) = piece c
  /-- Off the axis it is a local diffeomorphism. -/
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f
    (Trisection.model (T.k c) \ e '' (univ ×ˢ {0}))
  /-- The corner chart is a local diffeomorphism. -/
  isLocalDiffeomorphOn_chart :
    IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (univ ×ˢ Trisection.halfDisc)
  /-- It is injective. -/
  injOn_chart : InjOn e (univ ×ˢ Trisection.halfDisc)
  /-- Its axis lies on the frontier of the model. -/
  mem_iff : ∀ x w, w ∈ Trisection.halfDisc → e (x, w) ∈ Trisection.model (T.k c) ∧
    (e (x, w) ∈ frontier (Trisection.model (T.k c)) ↔ w 1 = 0)
  /-- In it the map closes the straight angle to the sector. -/
  apply_polar : ∀ x r θ, 0 ≤ r → r < 1 → 0 ≤ θ → θ ≤ π → f (e (x, Trisection.polar r θ)) =
    Φ (x, Trisection.polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3))

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}
  {c : Fin 3} {f : EuclideanSpace ℝ (Fin 4) → X.carrier}
  {e : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}

namespace IsDiagramTube

/-- Every piece has its map and chart. -/
theorem exists_pieceData (h : IsDiagramTube T X Φ piece) (c : Fin 3) :
    ∃ f e, IsPieceData T Φ piece c f e := by
  obtain ⟨f, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.pieceMap c
  exact ⟨f, e, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- In the tube, within the unit disc, the first opened piece is the upper half. -/
theorem mem_openedPart_zero_iff (h : IsDiagramTube T X Φ piece) (x : T.surface.carrier)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ ≤ 1) :
    Φ (x, w) ∈ openedPart Φ piece 0 ↔ 0 ≤ w 1 :=
  mem_openedPiece_iff h.preimage_eq h.isOpenEmbedding.injective 0 hw

/-- The opened pieces cover. -/
theorem iUnion_openedPart (h : IsDiagramTube T X Φ piece) :
    ⋃ c, openedPart Φ piece c = univ := by
  simp only [openedPart, ← preimage_iUnion, h.iUnion_eq, preimage_univ]

/-- The common part of the opened pieces is the surface. -/
theorem iInter_openedPart (h : IsDiagramTube T X Φ piece) :
    openedPart Φ piece 0 ∩ openedPart Φ piece 1 ∩ openedPart Φ piece 2 =
      Φ '' (univ ×ˢ {0}) := by
  ext y
  rw [← tubeBend_mem_core_iff (sectorFamily 0) h.isOpenEmbedding.injective (x := y), ← h.inter_eq]
  rfl

/-- The opened pieces are closed. -/
theorem isClosed_openedPart (h : IsDiagramTube T X Φ piece) (c : Fin 3) :
    IsClosed (openedPart Φ piece c) := by
  have := h.compactSpace_surface
  exact (h.isClosed_piece c).preimage (continuous_tubeBend _ h.isOpenEmbedding)

/-- The interior of an opened piece meets no other. -/
theorem disjoint_interior_openedPart (h : IsDiagramTube T X Φ piece) {c d : Fin 3} (hcd : c ≠ d) :
    Disjoint (interior (openedPart Φ piece c)) (openedPart Φ piece d) := by
  have := h.compactSpace_surface
  show Disjoint (interior (tubeBendHomeomorph (sectorFamily 0) h.isOpenEmbedding ⁻¹' piece c))
    (tubeBend Φ (sectorFamily 0) ⁻¹' piece d)
  rw [← (tubeBendHomeomorph (sectorFamily 0) h.isOpenEmbedding).preimage_interior]
  exact (h.disjoint_interior hcd).preimage _

end IsDiagramTube

namespace IsPieceData

variable (hd : IsPieceData T Φ piece c f e) (h : IsDiagramTube T X Φ piece)
include hd h

omit h in
/-- The axis goes to the surface. -/
theorem apply_axis (x : T.surface.carrier) : f (e (x, 0)) = Φ (x, 0) := by
  have hp : ∀ θ, Trisection.polar 0 θ = (0 : EuclideanSpace ℝ (Fin 2)) := fun θ => by
    ext i; fin_cases i <;> simp [Trisection.polar]
  simpa [hp] using hd.apply_polar x 0 0 le_rfl one_pos le_rfl Real.pi_pos.le

/-- The opened map on a ray of the corner chart. -/
theorem openedMap_polar (x : T.surface.carrier) {r θ : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hθ : θ ∈ Icc 0 π) : openedMap Φ f (e (x, Trisection.polar r θ)) =
      Φ (x, Trisection.polar r (openedAngle c θ)) := by
  rw [openedMap, hd.apply_polar x r θ hr.1 hr.2 hθ.1 hθ.2,
    tubeBend_apply _ h.isOpenEmbedding.injective, AngleFamily.bendPlane_polar _ hr.1]
  refine congrArg (fun a => Φ (x, Trisection.polar r a)) ?_
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp [openedAngle]
  · exact symm_sectorFamily_apply (Real.log_nonpos hr.1 hr.2.le) _

/-- A point of the opened piece near the surface comes from a ray of the corner chart, with the
same norm, along the whole ray. -/
theorem openedMap_ray (x : T.surface.carrier) {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ < 1)
    (hm : Φ (x, w) ∈ openedPart Φ piece c) :
    ∃ v ∈ Trisection.halfDisc, ‖v‖ = ‖w‖ ∧
      ∀ t : ℝ, 0 ≤ t → t * ‖w‖ < 1 → openedMap Φ f (e (x, t • v)) = Φ (x, t • w) := by
  rw [openedPart, mem_preimage, tubeBend_apply _ h.isOpenEmbedding.injective] at hm
  have hsec : (sectorFamily 0).bendPlane w ∈ Trisection.sector c := by
    simpa using (h.preimage_eq c).subset hm
  obtain ⟨r, φ, hr, h1, h2, hp⟩ := hsec
  have hrw : r = ‖w‖ := by
    rw [← (sectorFamily 0).norm_bendPlane w, hp, norm_polar hr]
  subst hrw
  set θ : ℝ := 3 / 2 * (φ - 2 * π * (c : ℝ) / 3) with hθ
  have hθ' : θ ∈ Icc 0 π := ⟨by rw [hθ]; linarith, by rw [hθ]; linarith⟩
  have hwp : w = Trisection.polar ‖w‖ (openedAngle c θ) := by
    have h3 := congrArg (sectorFamily 0).symm.bendPlane hp
    rw [AngleFamily.symm_bendPlane_bendPlane, AngleFamily.bendPlane_polar _ hr] at h3
    refine h3.trans ?_
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0]
      ext i; fin_cases i <;> simp [Trisection.polar]
    · rw [symm_sectorFamily_apply (Real.log_nonpos hr hw.le), openedAngle, hθ]
      ring_nf
  refine ⟨Trisection.polar ‖w‖ θ, ⟨?_, ?_⟩, norm_polar hr θ, fun t ht htw => ?_⟩
  · rwa [norm_polar hr]
  · simpa [Trisection.polar] using mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 hθ'.2)
  · rw [smul_polar, hd.openedMap_polar h x ⟨by positivity, htw⟩ hθ', ← smul_polar, ← hwp]

/-- The opened map is continuous on the model. -/
theorem continuousOn_openedMap : ContinuousOn (openedMap Φ f) (Trisection.model (T.k c)) := by
  have := h.compactSpace_surface
  exact (continuous_tubeBend _ h.isOpenEmbedding).comp_continuousOn hd.continuousOn

/-- The opened map is injective on the model. -/
theorem injOn_openedMap : InjOn (openedMap Φ f) (Trisection.model (T.k c)) := fun p hp q hq e' =>
  hd.injOn hp hq ((Function.LeftInverse.injective
    (tubeBend_symm_tubeBend (sectorFamily 0) h.isOpenEmbedding.injective)) e')

/-- The opened map covers the opened piece. -/
theorem image_openedMap : openedMap Φ f '' Trisection.model (T.k c) = openedPart Φ piece c := by
  rw [openedPart, ← hd.image_eq]
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, (tubeBend_symm_tubeBend _ h.isOpenEmbedding.injective _).symm⟩
  · rintro ⟨q, hq, hy⟩
    exact ⟨q, hq, by
      rw [openedMap, hy, symm_tubeBend_tubeBend _ h.isOpenEmbedding.injective]⟩

/-- A point of the model is inside exactly when its image is. -/
theorem mem_interior_iff {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ Trisection.model (T.k c)) :
    openedMap Φ f q ∈ interior (openedPart Φ piece c) ↔ q ∈ interior (Trisection.model (T.k c)) :=
  hd.image_openedMap h ▸ mem_interior_image_iff (Model.isCompact_model _)
    (hd.continuousOn_openedMap h) (hd.injOn_openedMap h) hq

/-- Off the axis the opened map is a local diffeomorphism. -/
theorem isLocalDiffeomorphOn_openedMap : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (openedMap Φ f)
    (Trisection.model (T.k c) \ e '' (univ ×ˢ {0})) := by
  have := h.compactSpace_surface
  rintro ⟨q, hq, hax⟩
  refine IsLocalDiffeomorphAt.comp (𝓡 4) X.carrier (hd.isLocalDiffeomorphOn ⟨q, hq, hax⟩)
    (isLocalDiffeomorphAt_tubeBend _ h.isOpenEmbedding h.isLocalDiffeomorph ?_)
  rintro ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, hx⟩
  refine hax ⟨(x, 0), ⟨mem_univ _, rfl⟩, hd.injOn (hd.mem_iff x 0 ?_).1 hq ?_⟩
  · exact ⟨by simp, by simp⟩
  · rw [hd.apply_axis, hx]

/-- Near the axis of the corner chart the height has the sign opposite to the second coordinate
and falls along the rays above the axis. -/
theorem exists_height_radial : ∃ ρ ∈ Ioc (0 : ℝ) 1, ∀ x w, ‖w‖ < ρ →
    (w 1 < 0 → 0 < Model.height (T.k c) (e (x, w))) ∧
      (0 < w 1 → Model.height (T.k c) (e (x, w)) < 0 ∧
        Canon.differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) (Model.height (T.k c) ∘ e) (x, w)
          (0, w) < 0) := by
  have := h.compactSpace_surface
  have h0 : ∀ x : T.surface.carrier,
      IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (x, 0) := fun x =>
    hd.isLocalDiffeomorphOn_chart ⟨(x, 0), mem_univ x, ⟨by simp, by simp⟩⟩
  have hfront : ∀ x w, ‖w‖ < 1 → w 1 = 0 → Model.height (T.k c) (e (x, w)) = 0 := fun x w h1 h2 => by
    have hq := ((hd.mem_iff x w ⟨h1, h2.ge⟩).2).2 h2
    rwa [Model.frontier_model] at hq
  refine exists_radial_neg (G := Model.height (T.k c) ∘ e)
    (fun x => ((Model.contDiff_height _).contMDiff.contMDiffAt).comp _ (h0 x).contMDiffAt)
    hfront (fun x w h1 h2 => Model.mem_model_iff.1 (hd.mem_iff x w ⟨h1, h2.le⟩).1) fun x hx => ?_
  have hne := Model.fderiv_height_ne_zero (hfront x 0 (by simp) (by simp))
  rw [mfderiv_comp (x, (0 : EuclideanSpace ℝ (Fin 2)))
    ((Model.contDiff_height _).contMDiff.mdifferentiableAt (by simp))
    ((h0 x).contMDiffAt.mdifferentiableAt (by simp))] at hx
  refine hne (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨u, hu⟩ := ((h0 x).mfderivToContinuousLinearEquiv (by simp)).surjective v
  replace hu : mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) e (x, 0) u = v := hu
  have := DFunLike.congr_fun hx u
  rw [ContinuousLinearMap.comp_apply, hu, mfderiv_eq_fderiv] at this
  exact this

end IsPieceData

/-- Near every point of the model the opened map of the first piece agrees on the model with a
local diffeomorphism. -/
theorem IsPieceData.exists_localDiffeomorph (hd : IsPieceData T Φ piece 0 f e)
    (h : IsDiagramTube T X Φ piece) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ Trisection.model (T.k 0)) :
    ∃ G, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ G q ∧
      openedMap Φ f =ᶠ[𝓝[Trisection.model (T.k 0)] q] G := by
  by_cases hax : q ∈ e '' (univ ×ˢ {0})
  swap
  · exact ⟨openedMap Φ f, hd.isLocalDiffeomorphOn_openedMap h ⟨q, hq, hax⟩, EventuallyEq.rfl⟩
  obtain ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩ := hax
  obtain ⟨ρ, hρ, hrad⟩ := hd.exists_height_radial h
  obtain ⟨Ψ, hΨ, heq⟩ := hd.isLocalDiffeomorphOn_chart ⟨(x, 0), mem_univ x, ⟨by simp, by simp⟩⟩
  have hx : Ψ.toPartialEquiv (x, 0) = e (x, 0) := (heq hΨ).symm
  refine ⟨Φ ∘ Ψ.symm, IsLocalDiffeomorphAt.comp (𝓡 4) X.carrier
    ⟨Ψ.symm, hx ▸ Ψ.map_source hΨ, fun _ _ => rfl⟩ (h.isLocalDiffeomorph _), ?_⟩
  have hU : Ψ.toPartialEquiv '' (Ψ.source ∩ (univ ×ˢ ball 0 ρ)) ∈ 𝓝 (e (x, 0)) :=
    hx ▸ (Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Ψ.open_source.inter (isOpen_univ.prod isOpen_ball)) inter_subset_left).mem_nhds
        ⟨(x, 0), ⟨hΨ, mem_univ _, mem_ball_self hρ.1⟩, rfl⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with y hy hym
  obtain ⟨⟨x', w⟩, ⟨hs, -, hw⟩, rfl⟩ := hy
  rw [mem_ball_zero_iff] at hw
  have he : e (x', w) = Ψ.toPartialEquiv (x', w) := heq hs
  show openedMap Φ f _ = Φ (Ψ.toPartialEquiv.symm _)
  rw [Ψ.left_inv hs]
  have hw1 : 0 ≤ w 1 := not_lt.1 fun hlt =>
    ((hrad x' w hw).1 hlt).not_ge (he ▸ Model.mem_model_iff.1 hym)
  obtain ⟨θ, hθ, hθw⟩ := exists_eq_polar w 0
  have hθπ : θ ∈ Icc 0 π ∨ ‖w‖ = 0 := by
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · exact Or.inr h0.symm
    refine Or.inl ⟨hθ.1, not_lt.1 fun hlt => ?_⟩
    rw [hθw] at hw1
    have hs : 0 ≤ Real.sin θ := nonneg_of_mul_nonneg_right (by simpa [Trisection.polar] using hw1) h0
    exact hs.not_gt (Real.sin_sub_two_pi θ ▸
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.2]) (by linarith))
  rw [← he]
  rcases hθπ with hθπ | h0
  · rw [hθw, hd.openedMap_polar h x' ⟨norm_nonneg _, hw.trans_le hρ.2⟩ hθπ, openedAngle_zero hθπ]
  · rw [norm_eq_zero.1 h0, openedMap, hd.apply_axis, tubeBend_core _ h.isOpenEmbedding.injective]

end HandleCalculus

end
