import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Faces
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.CubeVariation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSphere
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSplit.Clock
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSplit.Column

/-!
# Variations of the cylinder over a row with a straight slab

A variation of the identity cylinder of the sphere of a row in the image of a column may show
there a picture that is straight lines in a slab round the middle height. Over the middle heights
of the slab its graph then consists of these lines, each over one point of a second row on the
sphere.

## Main definitions

* `Canon.RowSplit.levelHeight`: the time of the middle plane over a point of the sphere.
* `Canon.RowSplit.IsSlab`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.RowSplit

open Skein (RibbonPicture SpacePicture ShowsInCube closedBox columnBox)
open Skein.RibbonLevel (lineRibbons lineFraming)
open Skein.RibbonExamples (framedPoint)
open SpherePlane (axisPoint slopePlace)

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {R R' : SphereRow r}
  {s t : List (TangleEnd (UnrolledWeightModule r))}

/-- The time of the middle plane of the column over a point of the sphere. -/
def levelHeight (Y : UnitSphere 2) : Icc (0 : ℝ) 1 :=
  clock levelTime ((Y : EuclideanSpace ℝ (Fin 3)) 2)

lemma coe_levelHeight (Y : UnitSphere 2) :
    (levelHeight Y : ℝ) = levelTime ((Y : EuclideanSpace ℝ (Fin 3)) 2) :=
  coe_clock (fun Z => Ioo_subset_Icc_self (levelTime_mem Z)) _

lemma coe_levelHeight_mem (Y : UnitSphere 2) : (levelHeight Y : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rw [coe_levelHeight]
  exact levelTime_mem _

lemma contMDiff_levelHeight : ContMDiff (𝓡 2) (𝓡∂ 1) ∞ levelHeight := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (contMDiff_clock (fun Z => Ioo_subset_Icc_self (levelTime_mem Z)) contDiff_levelTime).comp
    ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contMDiff.comp contMDiff_coe_sphere)

/-- The data of a variation of the cylinder with a straight slab seen in the column. -/
structure IsSlab (R R' : SphereRow r) (M : DecoratedCobordism R.sphere R.sphere)
    (ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ R.sphere.identityCylinder.Carrier)
    (χ : EuclideanSpace ℝ (Fin 3) → UnitSphere 2 × Icc (0 : ℝ) 1)
    (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t)
    (c δ μ : ℝ) (x : Fin s.length → ℝ) (x' : Fin t.length → ℝ) (y : Fin R'.ends.length → ℝ)
    (P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) : Prop where
  variation : R.sphere.identityCylinder.IsVariation M ψ (χ '' closedBox)
  isOpenEmbedding : Topology.IsOpenEmbedding χ
  smooth : ContMDiff (𝓡 3) (collarModel 2) ∞ χ
  width : c ∈ Ioc (0 : ℝ) (1 / 20)
  delta_pos : 0 < δ
  delta_le : δ ≤ 1
  fst_eq : ∀ z ∈ columnBox (-(1 + δ)) (1 + δ),
    ((χ z).1 : EuclideanSpace ℝ (Fin 3)) = ‖columnPoint c z‖⁻¹ • columnPoint c z
  snd_eq : ∀ z ∈ columnBox (-(1 + δ)) (1 + δ),
    ((χ z).2 : ℝ) = 4 / (121 / 25 * ‖columnPoint c z‖ ^ 2 + 4)
  mu_pos : 0 < μ
  mu_lt : μ < 1
  shows : ShowsInCube (ψ.symm ∘ χ) M.graph d δ x x' P
  slab : P.restrict {z | z 1 ∈ Icc (-μ) μ} = (lineRibbons R'.ends y (Icc (-μ) μ), ∅)
  abs_lt : ∀ j, |y j| < 1
  place_eq : ∀ j, R'.place j = slopePlace (c * y j)
  exists_place : ∀ m, ∃ a, |a| ≤ 1 ∧ R.place m = slopePlace (c * a)

namespace IsSlab

variable {M : DecoratedCobordism R.sphere R.sphere}
  {ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ R.sphere.identityCylinder.Carrier}
  {χ : EuclideanSpace ℝ (Fin 3) → UnitSphere 2 × Icc (0 : ℝ) 1}
  {d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
  {c δ μ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} {y : Fin R'.ends.length → ℝ}
  {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

variable (ψ) in
/-- The inverse of the identification, as a map of the sphere times the interval. -/
def back : UnitSphere 2 × Icc (0 : ℝ) 1 → M.Carrier := ψ.symm

variable (ψ χ) in
/-- The chart of the slab in the variation. -/
abbrev chart : EuclideanSpace ℝ (Fin 3) → M.Carrier := back ψ ∘ χ

lemma contMDiff_back : ContMDiff (collarModel 2) (collarModel 2) ∞ (back ψ) := ψ.symm.contMDiff

lemma back_injective : Injective (back ψ) := ψ.symm.injective

lemma bijective_differential_back (q : UnitSphere 2 × Icc (0 : ℝ) 1) :
    Bijective (differential (collarModel 2) (collarModel 2) (back ψ) q) :=
  bijective_differential (ψ.symm.isLocalDiffeomorph q) (by simp)

lemma isLocalDiffeomorph_back : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (back ψ) :=
  ψ.symm.isLocalDiffeomorph

variable (h : IsSlab R R' M ψ χ d c δ μ x x' y P)
include h

lemma chart_injective : Injective (chart ψ χ) := back_injective.comp h.isOpenEmbedding.injective

lemma isOrientationPreserving_back :
    IsOrientationPreserving SphereCurves.sphere₂.cylinderOrientation M.bordism.orientation
      (back ψ) :=
  h.variation.isOrientationPreserving.symm_diffeomorph

lemma mem_column {z : EuclideanSpace ℝ (Fin 3)} (h0 : |z 0| ≤ 1) (h2 : |z 2| ≤ 1)
    (h1 : z 1 ∈ Icc (-μ) μ) : z ∈ columnBox (-(1 + δ)) (1 + δ) :=
  ⟨h0, h2, by linarith [h.mu_lt, h.delta_pos, h1.1], by linarith [h.mu_lt, h.delta_pos, h1.2]⟩

/-- In the slab the picture is one of the lines. -/
lemma ribbon_mem_slab {e : Skein.RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3}
    (he : e ∈ P.ribbons) (h1 : e.framed.proj 1 ∈ Icc (-μ) μ) :
    ∃ j, ∃ q : ℝ, 0 < q ∧ ∃ u,
      e = (framedPoint !₂[y j, u, 0] (lineFraming (R'.ends.get j).2),
        framedPoint !₂[y j, u, 0]
          ((bif (R'.ends.get j).2 then q else -q) • EuclideanSpace.single 1 1),
        (R'.ends.get j).1) := by
  obtain ⟨j, u, -, q, hq, rfl⟩ := (congrArg RibbonPicture.ribbons h.slab).subset ⟨he, h1⟩
  exact ⟨j, q, hq, u, rfl⟩

/-- No coupon of the picture meets the slab. -/
lemma coupon_notMem_slab {b : (Icc (0 : ℝ × ℝ) 1 → E3) ×
      CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hb : b ∈ P.coupons) (q : Icc (0 : ℝ × ℝ) 1) : b.1 q 1 ∉ Icc (-μ) μ := fun hq =>
  notMem_empty b ((congrArg RibbonPicture.coupons h.slab).subset ⟨hb, q, hq⟩)

/-- Over the middle heights the graph is in the lines. -/
lemma mem_lines {z : EuclideanSpace ℝ (Fin 3)} (h0 : |z 0| ≤ 1) (h2 : |z 2| ≤ 1)
    (h1 : z 1 ∈ Icc (-μ) μ) (hz : chart ψ χ z ∈ M.graph.image) :
    ∃ j, z = !₂[y j, z 1, 0] := by
  rcases h.shows.mem_points h.chart_injective (h.mem_column h0 h2 h1) hz with ⟨e, he, rfl⟩ | hz'
  · obtain ⟨j, -, -, u, rfl⟩ := h.ribbon_mem_slab he h1
    exact ⟨j, by simp [framedPoint]⟩
  · obtain ⟨b, hb, q, rfl⟩ := mem_iUnion₂.1 hz'
    exact (h.coupon_notMem_slab hb q h1).elim

/-- A point of a strand over a line has its colour, framing and direction. -/
lemma strand_data {e : M.graph.Strand} {u : ℝ} (hu : u ∈ M.graph.domain e)
    {z : EuclideanSpace ℝ (Fin 3)} (h0 : |z 0| ≤ 1) (h2 : |z 2| ≤ 1) (h1 : z 1 ∈ Icc (-μ) μ)
    (hz : M.graph.curve e u = chart ψ χ z) :
    ∃ j, ∃ q : ℝ, 0 < q ∧ z = !₂[y j, z 1, 0] ∧
      M.graph.strandColour e = (R'.ends.get j).1 ∧
      ((M.graph.band e u).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        differential (𝓡 3) (collarModel 2) (chart ψ χ) z (lineFraming (R'.ends.get j).2) ∧
      (M.graph.velocity e u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        differential (𝓡 3) (collarModel 2) (chart ψ χ) z
          ((bif (R'.ends.get j).2 then q else -q) • EuclideanSpace.single 1 1) := by
  obtain ⟨p, hp, hpe⟩ := (congrArg RibbonPicture.ribbons h.shows.restrict_eq).subset
    (show ((M.graph.band e u, ⟨M.graph.curve e u, (1 : ℝ) • M.graph.velocity e u⟩,
        M.graph.strandColour e) : Skein.RibbonPoint _ (collarModel 2) M.Carrier) ∈ _ from
      ⟨⟨e, u, hu, 1, one_pos, rfl⟩, z, h.mem_column h0 h2 h1, hz.symm⟩)
  have hpz : p.framed.proj = z := h.chart_injective
    ((congrArg (fun v : Skein.RibbonPoint _ (collarModel 2) M.Carrier => v.framed.proj) hpe).trans
      hz)
  obtain ⟨j, q, hq, a, rfl⟩ := h.ribbon_mem_slab hp (hpz.symm ▸ h1)
  obtain ⟨e1, e2⟩ := Prod.mk.inj hpe
  obtain ⟨e2, e3⟩ := Prod.mk.inj e2
  change !₂[y j, a, 0] = z at hpz
  refine ⟨j, q, hq, by rw [← hpz]; simp, e3.symm, ?_, ?_⟩
  · rw [← hpz]
    exact (congrArg (fun v : TangentBundle (collarModel 2) M.Carrier =>
      (v.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) e1).symm
  · rw [← hpz]
    exact (one_smul ℝ (M.graph.velocity e u :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))).symm.trans
        (congrArg (fun v : TangentBundle (collarModel 2) M.Carrier =>
          (v.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) e2).symm

/-- Every point of a line in the slab is on a strand. -/
lemma exists_strand (j : Fin R'.ends.length) {u : ℝ} (hu : u ∈ Icc (-μ) μ) :
    ∃ (e : M.graph.Strand) (v : ℝ), v ∈ M.graph.domain e ∧
      M.graph.curve e v = chart ψ χ !₂[y j, u, 0] := by
  have hl : ((framedPoint !₂[y j, u, 0] (lineFraming (R'.ends.get j).2),
      framedPoint !₂[y j, u, 0]
        ((bif (R'.ends.get j).2 then (1 : ℝ) else -1) • EuclideanSpace.single 1 1),
      (R'.ends.get j).1) : Skein.RibbonPoint _ (𝓡 3) E3) ∈ P.ribbons :=
    ((congrArg RibbonPicture.ribbons h.slab).symm.subset ⟨j, u, hu, 1, one_pos, rfl⟩).1
  obtain ⟨⟨e, v, hv, q, hq, he⟩, -⟩ :=
    (congrArg RibbonPicture.ribbons h.shows.restrict_eq).symm.subset (mem_image_of_mem _ hl)
  exact ⟨e, v, hv, (congrArg (fun w : Skein.RibbonPoint _ (collarModel 2) M.Carrier =>
    w.framed.proj) he).symm⟩

/-- A coupon meets no middle height of the slab. -/
lemma coupon_ne_chart (k : Fin M.graph.numCoupons) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1)
    {z : EuclideanSpace ℝ (Fin 3)} (h0 : |z 0| ≤ 1) (h2 : |z 2| ≤ 1) (h1 : z 1 ∈ Icc (-μ) μ) :
    M.graph.coupon k q ≠ chart ψ χ z := fun e => by
  obtain ⟨b, hb, hbe⟩ := (congrArg RibbonPicture.coupons h.shows.restrict_eq).subset
    (show ((fun p : Icc (0 : ℝ × ℝ) 1 => M.graph.coupon k p, M.graph.label k) :
        (Icc (0 : ℝ × ℝ) 1 → M.Carrier) × _) ∈ _ from
      ⟨⟨k, rfl⟩, ⟨q, hq⟩, z, h.mem_column h0 h2 h1, e.symm⟩)
  refine h.coupon_notMem_slab hb ⟨q, hq⟩ ?_
  rw [h.chart_injective ((congrFun (congrArg Prod.fst hbe) ⟨q, hq⟩).trans e)]
  exact h1

/-- The column sends a vertical line in its middle plane to one point of the great circle. -/
lemma fst_line {a u : ℝ} (ha : |a| ≤ 1) (hu : |u| ≤ 1 + δ) :
    (χ !₂[a, u, 0]).1 = axisPoint (slopePlace (c * a)) := by
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  refine Subtype.ext ((h.fst_eq _
    ⟨by simpa using ha, by simp, by simp; linarith, by simp; linarith⟩).trans ?_)
  exact inv_norm_smul_columnPoint c a (by linarith [h.delta_le])

/-- The time along such a line. -/
lemma snd_line {a u : ℝ} (ha : |a| ≤ 1) (hu : |u| ≤ 1 + δ) :
    (χ !₂[a, u, 0]).2 = clock (lineTime c a) u := by
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  refine Subtype.ext ?_
  rw [coe_clock (lineTime_mem c a),
    h.snd_eq _ ⟨by simpa using ha, by simp, by simp; linarith, by simp; linarith⟩, columnTime_line]

lemma abs_le_of_mem {u : ℝ} (hu : u ∈ Icc (-μ) μ) : |u| < 1 + δ := by
  rw [_root_.abs_lt]
  constructor <;> linarith [hu.1, hu.2, h.mu_lt, h.delta_pos]

/-- In the column exactly the middle plane is at the level. -/
lemma snd_eq_levelHeight_iff {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ columnBox (-(1 + δ)) (1 + δ)) : (χ z).2 = levelHeight (χ z).1 ↔ z 1 = 0 := by
  rw [Subtype.ext_iff, coe_levelHeight, h.snd_eq z hz, h.fst_eq z hz]
  exact columnTime_eq_levelTime_iff (Ioc_subset_Icc_self h.width) hz.1 hz.2.1
    (abs_le.2 ⟨by linarith [hz.2.2.1, h.delta_le], by linarith [hz.2.2.2, h.delta_le]⟩)

/-- The column sends the middle of the great circle to the level. -/
lemma chart_middle {a : ℝ} (ha : |a| ≤ 1) :
    χ !₂[a, 0, 0] = (axisPoint (slopePlace (c * a)), levelHeight
      (axisPoint (slopePlace (c * a)))) := by
  have h1 := h.fst_line ha (show |(0 : ℝ)| ≤ 1 + δ by linarith [abs_zero (α := ℝ), h.delta_pos])
  refine Prod.ext h1 ?_
  rw [← h1]
  exact (h.snd_eq_levelHeight_iff ⟨by simpa using ha, by simp, by simp; linarith [h.delta_pos],
    by simp; linarith [h.delta_pos]⟩).2 (by simp)

/-- The lines lie over the points of the second row. -/
lemma fst_chart_line (j : Fin R'.ends.length) {u : ℝ} (hu : u ∈ Icc (-μ) μ) :
    (χ !₂[y j, u, 0]).1 = (R'.point j).proj :=
  (h.fst_line (h.abs_lt j).le (h.abs_le_of_mem hu).le).trans
    (congrArg axisPoint (h.place_eq j).symm)

/-- In the slab the graph is over the points of the second row, and all over them is graph. -/
lemma chart_mem_image_iff {z : EuclideanSpace ℝ (Fin 3)} (h0 : |z 0| ≤ 1) (h2 : |z 2| ≤ 1)
    (h1 : z 1 ∈ Icc (-μ) μ) : chart ψ χ z ∈ M.graph.image ↔ (χ z).1 ∈ R'.pointSet := by
  constructor
  · intro hz
    obtain ⟨j, hj⟩ := h.mem_lines h0 h2 h1 hz
    rw [hj]
    exact ⟨j, (h.fst_chart_line j h1).symm⟩
  · rintro ⟨j, hj⟩
    have hj' : R'.place j = slopePlace (c * y j) := h.place_eq j
    obtain ⟨e0, e2⟩ := eq_of_inv_norm_smul_columnPoint (y := y j) h.width.1.ne'
      (show z 1 < 52 by linarith [h1.2, h.mu_lt]) (by
        rw [← h.fst_eq z (h.mem_column h0 h2 h1), ← hj']
        exact congrArg Subtype.val hj.symm)
    obtain ⟨e, v, hv, he⟩ := h.exists_strand j h1
    rw [show z = !₂[y j, z 1, 0] by ext i; fin_cases i <;> simp [e0, e2], ← he]
    exact Or.inl (mem_iUnion.2 ⟨e, v, hv, rfl⟩)

/-- The derivative of the column map along a straight line is that of a curve it follows there. -/
lemma differential_line {z v : EuclideanSpace ℝ (Fin 3)} {u : ℝ}
    {g : ℝ → UnitSphere 2 × Icc (0 : ℝ) 1} (hg : (fun a => χ (z + a • v)) =ᶠ[𝓝 u] g) :
    differential (𝓡 3) (collarModel 2) χ (z + u • v) v =
      differential 𝓘(ℝ) (collarModel 2) g u (1 : ℝ) := by
  have hl : HasFDerivAt (fun a : ℝ => z + a • v) (ContinuousLinearMap.toSpanSingleton ℝ v) u :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.const_add z
  have hc := (((h.smooth (z + u • v)).mdifferentiableAt (by simp)).hasMFDerivAt.comp u
    hl.hasMFDerivAt).mfderiv
  rw [differential, differential, ← hg.mfderiv_eq]
  refine Eq.trans ?_ (DFunLike.congr_fun hc (1 : ℝ)).symm
  show _ = mfderiv (𝓡 3) (collarModel 2) χ (z + u • v) ((1 : ℝ) • v)
  rw [one_smul]
  rfl

/-- Upwards the chart moves a point of a line only in time. -/
lemma differential_up (j : Fin R'.ends.length) {u : ℝ} (hu : u ∈ Icc (-μ) μ) :
    differential (𝓡 3) (collarModel 2) χ !₂[y j, u, 0] (EuclideanSpace.single 1 1) =
      (show E2 × E1 from (0, differential 𝓘(ℝ) (𝓡∂ 1) (clock (lineTime c (y j))) u (1 : ℝ))) := by
  have hz : (!₂[y j, u, 0] : E3) = !₂[y j, 0, 0] + u • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hg : (fun a => χ (!₂[y j, 0, 0] + a • EuclideanSpace.single 1 1)) =ᶠ[𝓝 u]
      fun a => ((R'.point j).proj, clock (lineTime c (y j)) a) := by
    filter_upwards [(continuous_abs.tendsto u).eventually (gt_mem_nhds (h.abs_le_of_mem hu))]
      with a ha
    rw [show (!₂[y j, 0, 0] : E3) + a • EuclideanSpace.single 1 1 = !₂[y j, a, 0] by
      ext i; fin_cases i <;> simp]
    exact Prod.ext ((h.fst_line (h.abs_lt j).le ha.le).trans
      (congrArg axisPoint (h.place_eq j).symm)) (h.snd_line (h.abs_lt j).le ha.le)
  rw [hz, h.differential_line hg, differential,
    mfderiv_prodMk (f := fun _ : ℝ => (R'.point j).proj) mdifferentiableAt_const
      ((contMDiff_clock (lineTime_mem c _) (contDiff_lineTime c _) u).mdifferentiableAt (by simp)),
    mfderiv_const]
  rfl

end IsSlab

end Canon.RowSplit

end
