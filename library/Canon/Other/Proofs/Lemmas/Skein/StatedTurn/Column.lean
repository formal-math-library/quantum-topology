import Canon.Other.Proofs.Lemmas.Skein.LineKink.Turn
import Canon.Other.Proofs.Lemmas.Skein.StatedTurn.Track
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Splice

/-!
# Replacing a straight segment of a stated tangle in a column

Where a stated tangle runs through part of a column along one framed curve that is straight and
vertical near the two faces, the segment may be replaced by the stages of a local family of framed
curves of that part, by isotopy as the stage moves.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open LineKink (Space axis framed IsLocalFamily)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The framed point of a column with the coordinates and vector `q`. -/
def columnFramed (χ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) (q : Space × Space) :
    FramedPoint F :=
  framed thickeningModel (windowMap χ (fun _ => c) r) q

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A framed point of a column lies over its coordinates. -/
@[simp] lemma proj_columnFramed (χ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) (q : Space × Space) :
    (columnFramed χ c r q).proj = windowMap χ (fun _ => c) r q.1 := rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The vertical vector gives the framed points of the column. -/
lemma columnFramed_vertical {χ : EuclideanSpace ℝ (Fin 2) → F} (hχ : IsPlaneChartMap χ) (c r : ℝ)
    (p : Space) : columnFramed χ c r (p, vertical) = columnPoint χ c r p :=
  framed_windowMap_vertical hχ contDiff_const p

/-- The tangle runs through the part `B` of a column along the framed curve `a`, read by the second
coordinate, and has no other point there. -/
structure IsColumnTrack (χ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) (B : Set Space)
    (a : ℝ → Space × Space) (T : Tangle F) : Prop where
  chart : IsPlaneChartMap χ
  pos : 0 < r
  bottom : 0 ≤ c - r
  top : c + r ≤ 1
  isOpen : IsOpen B
  subset : B ⊆ modelBox
  smooth : ContDiff ℝ ∞ a
  coord : ∀ σ, (a σ).1 1 = σ
  standard : ∀ σ, 1 / 2 ≤ |σ| → a σ = (axis σ, vertical)
  mem_box : ∀ σ, |σ| < 1 → (a σ).1 ∈ B
  mem : ∀ σ, |σ| < 1 → columnFramed χ c r (a σ) ∈ T.support
  only : ∀ p ∈ T.support, p.proj ∈ windowMap χ (fun _ => c) r '' B →
    ∃ σ, |σ| < 1 ∧ p = columnFramed χ c r (a σ)

namespace IsColumnTrack

variable {χ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ} {B : Set Space} {a : ℝ → Space × Space}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A column is an open embedding. -/
lemma isOpenEmbedding_windowMap (hχ : IsPlaneChartMap χ) (hr : r ≠ 0) :
    Topology.IsOpenEmbedding (windowMap χ (fun _ => c) r) := by
  let e : Space ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => (planePoint p, r * p 2)
        map_add' := fun p q => Prod.ext
          (by ext i; fin_cases i <;> simp [planePoint]) (by simp [mul_add])
        map_smul' := fun s p => Prod.ext
          (by ext i; fin_cases i <;> simp [planePoint]) (by simp; ring)
        invFun := fun q => !₂[q.1 0, q.1 1, q.2 / r]
        left_inv := fun p => by ext i; fin_cases i <;> simp [planePoint, hr]
        right_inv := fun q => Prod.ext
          (by ext i; fin_cases i <;> simp [planePoint]) (by simp; field_simp) }
  exact (hχ.isOpenEmbedding.prodMap (Homeomorph.addLeft c).isOpenEmbedding).comp
    e.toHomeomorph.isOpenEmbedding

/-- The coordinate along a column. -/
def coordinate (χ : EuclideanSpace ℝ (Fin 2) → F) (x : F × ℝ) : ℝ := Function.invFun χ x.1 1

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The coordinate along a column reads the second coordinate. -/
lemma coordinate_windowMap (hχ : IsPlaneChartMap χ) (p : Space) :
    coordinate χ (windowMap χ (fun _ => c) r p) = p 1 := by
  simp [coordinate, windowMap, Function.leftInverse_invFun hχ.isOpenEmbedding.injective _,
    planePoint]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The coordinate along a column is smooth over it. -/
lemma contMDiffAt_coordinate (hχ : IsPlaneChartMap χ) (p : Space) :
    ContMDiffAt thickeningModel 𝓘(ℝ) ∞ (coordinate χ) (windowMap χ (fun _ => c) r p) := by
  have hi : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (Function.invFun χ) (χ (planePoint p)) :=
    contMDiffAt_invFun hχ.smooth hχ.isOpenEmbedding (hχ.bijective _)
  exact ContMDiffAt.comp (f := Prod.fst) (g := fun x => Function.invFun χ x 1)
    (windowMap χ (fun _ => c) r p)
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contMDiff.contMDiffAt.comp _ hi) contMDiffAt_fst

variable {T : StatedTangle F} (W : IsColumnTrack χ c r B a T.toTangle)
    {β β' : ℝ × ℝ → Space × Space}
include W

/-- The part of the column is a set in which the tangle runs along a track. -/
lemma isTrack : IsTrack T.toTangle (windowMap χ (fun _ => c) r '' B) (coordinate χ) (Ioo (-1) 1)
    fun σ => columnFramed χ c r (a σ) where
  isOpen := (isOpenEmbedding_windowMap W.chart W.pos.ne').isOpenMap _ W.isOpen
  smooth_coord := by
    rintro _ ⟨p, -, rfl⟩
    exact contMDiffAt_coordinate W.chart p
  smooth σ _ := ((LineKink.contMDiff_framed (contMDiff_windowMap W.chart contDiff_const)).comp
    W.smooth.contMDiff σ).contMDiffWithinAt
  mem σ hσ := by
    have h : |σ| < 1 := abs_lt.2 hσ
    exact ⟨W.mem σ h, ⟨_, W.mem_box σ h, rfl⟩,
      (coordinate_windowMap W.chart _).trans (W.coord σ)⟩
  cases p hp hU := by
    obtain ⟨σ, hσ, rfl⟩ := W.only p hp hU
    have e : coordinate χ (columnFramed χ c r (a σ)).proj = σ :=
      (coordinate_windowMap W.chart _).trans (W.coord σ)
    rw [e]
    exact ⟨abs_lt.1 hσ, rfl⟩

variable (hβ : IsLocalFamily β) (hB : ∀ s σ, |σ| < 1 → (β (s, σ)).1 ∈ B)
include hβ hB

/-- A local family in the part of the column is a family of tracks there. -/
lemma isTrackFamily [T2Space F] : IsTrackFamily (windowMap χ (fun _ => c) r '' B) (Ioo (-1) 1)
    (fun σ => columnFramed χ c r (a σ)) fun p => columnFramed χ c r (β p) := by
  have hφ := contMDiff_windowMap W.chart (contDiff_const (c := c)) (δ := r)
  have hfr := LineKink.contMDiff_framed hφ
  refine ⟨(hfr.comp hβ.smooth.contMDiff).contMDiffOn,
    ⟨(fun σ => windowMap χ (fun _ => c) r (a σ).1) '' Icc (-(1 / 2)) (1 / 2),
      (isCompact_Icc.image (hφ.continuous.comp W.smooth.continuous.fst)).isClosed, ?_,
      fun s σ _ hC => ?_⟩,
    fun s σ hσ => ⟨_, hB s σ (abs_lt.2 hσ), rfl⟩, fun s σ hσ => ?_, fun s x hx y hy e => ?_,
    fun s σ _ => ?_, fun s σ _ _ => W.chart.isInteriorPoint _, fun s σ _ h => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨_, W.mem_box σ (abs_lt.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩), rfl⟩
  · have h : 1 / 2 ≤ |σ| := by
      by_contra hn
      exact hC ⟨σ, ⟨(abs_lt.1 (not_le.1 hn)).1.le, (abs_lt.1 (not_le.1 hn)).2.le⟩, rfl⟩
    simp only [hβ.standard s σ h, W.standard σ h]
  · have hz := abs_lt.1 (W.subset (hB s σ (abs_lt.2 hσ)) 2)
    have := W.pos
    have := W.bottom
    have := W.top
    constructor <;> simp only [FramedPoint.height, proj_columnFramed, windowMap] <;> nlinarith
  · simp only [proj_columnFramed] at e
    exact hβ.injective s x y (windowMap_injective W.chart W.pos.ne' e)
  · have hd : HasDerivAt (fun u => (β (s, u)).1) (deriv (fun u => (β (s, u)).1) σ) σ :=
      ((contDiff_fst.comp (hβ.smooth.comp (contDiff_const.prodMk contDiff_id))).differentiable
        (by simp) _).hasDerivAt
    have hs : ContMDiffAt 𝓘(ℝ) thickeningModel.tangent ∞
        (fun u => columnFramed χ c r (β (s, u))) σ :=
      (hfr.comp (hβ.smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff) σ
    exact IsBandWithinAt.mono ⟨hs.contMDiffWithinAt, _,
      (((Bundle.contMDiff_proj _).contMDiffAt.comp σ hs).mdifferentiableAt (by simp)
        ).hasMFDerivAt.hasMFDerivWithinAt,
      LineKink.linearIndependent_framed hφ
        (mfderiv_windowMap_injective W.chart contDiff_const W.pos.ne') hd (hβ.independent s σ)⟩
      (subset_univ _)
  · exact absurd h ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (W.chart.isInteriorPoint _))

variable [T2Space F]

/-- The tangle with the segment replaced by a stage of a local family. -/
def moved (s : ℝ) : StatedTangle F := W.isTrack.moved (W.isTrackFamily hβ hB) s

/-- The framed points after a replacement. -/
theorem support_moved (s : ℝ) : (W.moved hβ hB s).support =
    {p ∈ T.support | p.proj ∉ windowMap χ (fun _ => c) r '' B} ∪
      columnFramed χ c r '' {q ∈ range fun σ => β (s, σ) | q.1 ∈ modelBox} := by
  rw [moved, IsTrack.support_moved]
  congr 1
  ext x
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨_, ⟨⟨σ, rfl⟩, (hβ.mem_box_iff s σ).2 (abs_lt.2 hσ)⟩, rfl⟩
  · rintro ⟨_, ⟨⟨σ, rfl⟩, hσ⟩, rfl⟩
    exact ⟨σ, abs_lt.1 ((hβ.mem_box_iff s σ).1 hσ), rfl⟩

/-- A replacement keeps the signed ends. -/
theorem statedEnds_moved (s : ℝ) : (W.moved hβ hB s).statedEnds = T.statedEnds :=
  W.isTrack.statedEnds_moved _ s

/-- The members of one family give isotopic tangles. -/
theorem isIsotopic_moved : (W.moved hβ hB 0).IsIsotopic (W.moved hβ hB 1) :=
  W.isTrack.isIsotopic_moved _

/-- A member that is the curve of the tangle gives back the tangle up to isotopy. -/
theorem moved_isIsotopic_self {s : ℝ} (h : ∀ σ, |σ| < 1 → β (s, σ) = a σ) :
    (W.moved hβ hB s).IsIsotopic T :=
  W.isTrack.moved_isIsotopic_self _ fun σ hσ => congrArg (columnFramed χ c r) (h σ (abs_lt.2 hσ))

/-- Equal stages of two families give isotopic tangles. -/
theorem moved_congr (hβ' : IsLocalFamily β') (hB' : ∀ s σ, |σ| < 1 → (β' (s, σ)).1 ∈ B)
    {s s' : ℝ} (e : ∀ σ, β (s, σ) = β' (s', σ)) :
    (W.moved hβ hB s).IsIsotopic (W.moved hβ' hB' s') := by
  refine StatedTangle.isIsotopic_of_statedEnds_eq ?_
    ((W.statedEnds_moved hβ hB s).trans (W.statedEnds_moved hβ' hB' s').symm)
  rw [W.support_moved hβ hB, W.support_moved hβ' hB', funext e]

end IsColumnTrack

end Canon.Skein

end
