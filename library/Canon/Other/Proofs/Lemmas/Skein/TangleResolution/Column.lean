import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Columns
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.BandWithin
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothingPoint
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Skein.Stated.Relations

/-!
# The column over a plane chart

The column over a chart of the plane, of either orientation, at given height and half height
carries points of space to vertically framed points. An arc of a smoothing becomes a band there,
and a tangle that is a crossing in the column has only the crossing's points in it.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A smooth open embedding of the plane with bijective differentials. -/
structure IsPlaneChartMap (ψ : EuclideanSpace ℝ (Fin 2) → F) : Prop where
  isOpenEmbedding : Topology.IsOpenEmbedding ψ
  smooth : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ
  bijective : ∀ w, Bijective (mfderiv (𝓡 2) (𝓡∂ 2) ψ w)

variable [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}
  {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ}

/-- A positive plane chart is a chart map. -/
lemma IsPositivePlaneChart.isPlaneChartMap (h : IsPositivePlaneChart o ψ) : IsPlaneChartMap ψ :=
  ⟨h.1, h.2.1, fun w => StatedClosed.IsPositivePlaneChart.bijective_differential h w⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A chart lies in the interior of the surface. -/
lemma IsPlaneChartMap.isInteriorPoint (h : IsPlaneChartMap ψ) (w : EuclideanSpace ℝ (Fin 2)) :
    (𝓡∂ 2).IsInteriorPoint (ψ w) :=
  StatedClosed.isInteriorPoint_of_bijective_mfderiv (h.smooth.of_le (by simp)) (h.bijective w)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The chart read in a linear change of coordinates. -/
lemma IsPlaneChartMap.comp_linear (h : IsPlaneChartMap ψ)
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsPlaneChartMap (ψ ∘ L) := by
  refine ⟨h.isOpenEmbedding.comp L.toHomeomorph.isOpenEmbedding,
    h.smooth.comp L.contDiff.contMDiff, fun w => ?_⟩
  rw [mfderiv_comp w (h.smooth.mdifferentiableAt (by simp)) L.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, L.fderiv]
  exact (h.bijective (L w)).comp L.bijective

/-- The framed point of a column over a point of space. -/
def columnPoint (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    FramedPoint F :=
  vertPoint (ψ (planePoint p)) (c + r * p 2) r

/-- An arc of the A-smoothing in a column. -/
def columnArc (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r σ w : ℝ) : FramedPoint F :=
  columnPoint ψ c r (smoothingPoint σ w)

/-- The upper strand of the model crossing over its first coordinate. -/
def upperModel (a : ℝ) : EuclideanSpace ℝ (Fin 3) := modelPoint a 0 (bend (a ^ 2))

/-- The lower strand of the model crossing over its second coordinate. -/
def lowerModel (a : ℝ) : EuclideanSpace ℝ (Fin 3) := modelPoint 0 a 0

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A model in a column is the set of its framed points. -/
lemma columnPiece_eq (S : Set (EuclideanSpace ℝ (Fin 3))) :
    columnPiece (ψ ∘ planePoint) c r S = columnPoint ψ c r '' S := rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The place of a framed point of a column. -/
lemma proj_columnPoint (p : EuclideanSpace ℝ (Fin 3)) :
    (columnPoint ψ c r p).proj = column (ψ ∘ planePoint) c r p := rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Different points of space have different places in the column. -/
lemma column_injective (hψ : IsPlaneChartMap ψ) (hr : r ≠ 0) :
    Injective (column (ψ ∘ planePoint) c r) := fun p q h => by
  have h1 : planePoint p = planePoint q := hψ.isOpenEmbedding.injective (congrArg Prod.fst h)
  have h2 : c + r * p 2 = c + r * q 2 := congrArg Prod.snd h
  ext i
  fin_cases i
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  · exact mul_left_cancel₀ hr (add_left_cancel h2)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The height of a point of the column over the cube is in the thickening. -/
lemma height_columnPoint_mem {K : Set (FramedPoint F)}
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ modelBox) : (columnPoint ψ c r p).height ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hr, h0, h1, -⟩ := hK
  obtain ⟨ha, hb⟩ := abs_lt.1 (hp 2)
  constructor <;> simp only [columnPoint, height_vertPoint] <;> nlinarith

/-- An arc of the smoothing is a band in the column. -/
lemma isBandWithinAt_columnArc (hψ : IsPlaneChartMap ψ) (hr : r ≠ 0) (σ w : ℝ) :
    IsBandWithinAt (columnArc ψ c r σ) univ w := by
  set q : ℝ → EuclideanSpace ℝ (Fin 2) := fun v => planePoint (smoothingPoint σ v) with hq
  have hqs : ContDiff ℝ ∞ q := by
    refine contDiff_euclidean.2 fun i => ?_
    have := contDiff_smoothingWidth
    fin_cases i <;> simp [q, planePoint] <;> fun_prop
  have hx : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (ψ ∘ q) := hψ.smooth.comp hqs.contMDiff
  have heq : columnArc ψ c r σ = fun v => vertPoint (ψ (q v)) (c + r * 0) r := by
    funext v; simp [columnArc, columnPoint, q]
  rw [heq]
  have hP := (contMDiff_vertPoint hx (h := fun _ => c + r * 0) (c := fun _ => r)
    contMDiff_const contMDiff_const).contMDiffAt (x := w)
  refine ⟨hP.contMDiffWithinAt, _,
    (((Bundle.contMDiff_proj _).contMDiffAt.comp w hP).mdifferentiableAt (by simp)
      ).hasMFDerivAt.hasMFDerivWithinAt, ?_⟩
  refine linearIndependent_vertical ?_ hr
  intro hfst
  have h0 := (curveVelocity_prodMk_fst (x := ψ ∘ q) (h := fun _ => c + r * 0) (t := w)
    (hx.mdifferentiableAt (by simp)) mdifferentiableAt_const).symm.trans hfst
  rw [curveVelocity, mfderiv_comp w (hψ.smooth.mdifferentiableAt (by simp))
    (hqs.contMDiff.mdifferentiableAt (by simp))] at h0
  have h1 : mfderiv (𝓡 2) (𝓡∂ 2) ψ (q w) (mfderiv 𝓘(ℝ) (𝓡 2) q w (1 : ℝ)) = 0 := h0
  have h2 := (hψ.bijective (q w)).1 (h1.trans (map_zero _).symm)
  rw [mfderiv_eq_fderiv] at h2
  have h3 : deriv q w = 0 := (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := q) (x := w)).symm.trans h2
  have hd := (hqs.differentiable (by simp) w).hasDerivAt
  rw [h3] at hd
  have hsum := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt w hd).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt w hd)
  have hid : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ q +
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ q) = id := by
    funext v; simp [q, planePoint]; ring
  rw [hid] at hsum
  simpa using hsum.unique (hasDerivAt_id w)

/-- Over the cube of a column in which a tangle is a crossing lie only points of the crossing. -/
lemma eq_columnPoint_of_agrees (hψ : IsPlaneChartMap ψ) {K : Set (FramedPoint F)}
    {E : Set ((F × ℝ) × ℤˣ)} {α : StatedTangle F} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E S ∅ α) {z : FramedPoint F}
    (hz : z ∈ α.support) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox)
    (h : z.proj = column (ψ ∘ planePoint) c r p) : p ∈ S ∧ z = columnPoint ψ c r p := by
  rcases hα.1.subset hz with hzK | ⟨q, hq, rfl⟩
  · exact absurd (mem_image_of_mem _ hp)
      (hK.2.2.2.notMem_of_mem_left ⟨z, hzK, h⟩)
  · obtain rfl : q = p := column_injective hψ hK.1.ne' h
    exact ⟨hq.1, rfl⟩

/-- The band property is kept by a regular change of parameter. -/
lemma IsBandWithinAt.comp {P : ℝ → FramedPoint F} {u : ℝ → ℝ} {t : ℝ}
    (h : IsBandWithinAt P univ (u t)) (hu : ContDiffAt ℝ ∞ u t) (hd : deriv u t ≠ 0) :
    IsBandWithinAt (P ∘ u) univ t := by
  obtain ⟨v, hv, hi⟩ := h.2
  have hv' := hasMFDerivWithinAt_univ.1 hv
  have hcomp : HasMFDerivAt 𝓘(ℝ) thickeningModel ((fun y => (P y).proj) ∘ u) t
      (v.comp (fderiv ℝ u t)) :=
    hv'.comp t (hasMFDerivAt_iff_hasFDerivAt.2 (hu.differentiableAt (by simp)).hasFDerivAt)
  refine ⟨((contMDiffWithinAt_univ.1 h.1).comp t
    (contMDiffAt_iff_contDiffAt.2 hu)).contMDiffWithinAt, v.comp (fderiv ℝ u t),
    hcomp.hasMFDerivWithinAt, ?_⟩
  have h2 := hi.units_smul ![Units.mk0 _ hd, 1]
  have e : (![(v.comp (fderiv ℝ u t)) 1, ((P ∘ u) t).vector] :
      Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ) =
      ![Units.mk0 (deriv u t) hd, 1] • ![v 1, (P (u t)).vector] := by
    funext j
    fin_cases j
    · show v (fderiv ℝ u t 1) = deriv u t • v 1
      rw [fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
    · simp
  exact e ▸ h2

end Canon.Skein

end
