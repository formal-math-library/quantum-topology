import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Canon.Other.Proofs.Lemmas.Skein.Bigon.PairTangle
import Canon.Other.Proofs.Lemmas.Skein.HalfPlaneArch
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.BoundaryChart
import Canon.Other.Proofs.Lemmas.Skein.TangleMap
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint

/-!
# Slots at a boundary edge and their coordinates

A slot is a half plane chart at a boundary edge together with an interval of heights of length `r`
about `c`. The point with coordinates `(x, y, z)`, where `x` is the distance from the edge, is the
point `(x, y)` of the chart at height `c + r (z - 1/2)`, framed upwards with length `r / 4`; so the
heights `1/4 < z < 3/4` are a column of the radius `r / 4`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}

/-- The inverse of a half plane chart is smooth on its range. -/
lemma IsPositiveHalfPlaneChart.contMDiffAt_invFun (hψ : IsPositiveHalfPlaneChart o ψ)
    (p : EuclideanHalfSpace 2) : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (invFun ψ) (ψ p) := by
  have hne : Nonempty (EuclideanHalfSpace 2) := ⟨p⟩
  let U : TopologicalSpace.Opens F := ⟨range ψ, hψ.1.isOpen_range⟩
  let φ : EuclideanHalfSpace 2 ≃ₜ U := hψ.1.isEmbedding.toHomeomorph
  have hφ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ := (ContMDiff.subtypeVal_comp_iff U φ).1 hψ.2.1
  have hbij : ∀ q, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ q) := fun q => by
    have hc := mfderiv_comp q (contMDiff_subtype_val (n := ∞) |>.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp) (x := q))
    have hi : Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ q) := fun v w h =>
      (hψ.bijective_differential q).1 (by
        show mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val ∘ φ) q v =
          mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val ∘ φ) q w
        rw [hc]
        exact congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) Subtype.val (φ q)) h)
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) (𝓡∂ 2) φ q
    exact ⟨hi, LinearMap.surjective_of_injective (f := D.toLinearMap) hi⟩
  have h := Canon.contMDiff_symm_of_bijective_mfderiv φ hφ hbij
  have he : ∀ z : U, invFun ψ z.1 = φ.symm z := fun z => by
    obtain ⟨q, rfl⟩ := φ.surjective z
    rw [φ.symm_apply_apply]
    exact leftInverse_invFun hψ.1.injective q
  refine (contMDiffAt_subtype_iff (U := U) (f := invFun ψ) (x := ⟨ψ p, p, rfl⟩)).1 ?_
  exact (h _).congr_of_eventuallyEq (.of_forall he)

/-- A half plane chart takes a vector across the edge to a vector across the boundary. -/
lemma IsPositiveHalfPlaneChart.differential_ne_zero (hψ : IsPositiveHalfPlaneChart o ψ)
    {p : EuclideanHalfSpace 2} (hp : p.1 0 = 0) {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 ≠ 0) :
    differential (𝓡∂ 2) (𝓡∂ 2) ψ p v 0 ≠ 0 := by
  intro h
  let e : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    differential (𝓡∂ 2) (𝓡∂ 2) ψ p
  have he : D e 0 = 0 := mfderiv_apply_zero_of_isBoundaryPoint
    (hψ.2.1.mdifferentiableAt (by simp)) ((isBoundaryPoint_halfPlane p).2 hp)
    (hψ.isBoundaryPoint hp) e (by simp [e])
  have hb := hψ.bijective_differential p
  have he1 : D e 1 ≠ 0 := fun h1 => by
    have h0 : e = 0 := hb.1 (show D e = D 0 by
      rw [map_zero]
      refine PiLp.ext fun i => ?_
      fin_cases i
      exacts [he, h1])
    simpa [e] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h0
  have hve : D v = D ((D v 1 / D e 1) • e) := by
    rw [map_smul]
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simpa [he] using h
    · simp [he1]
  exact hv (by simpa [e] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) (hb.1 hve))

namespace Splitting

/-- A half plane chart at a boundary edge with an interval of heights inside the unit interval. -/
structure Slot (o : ManifoldOrientation (𝓡∂ 2) F) where
  /-- The chart. -/
  chart : EuclideanHalfSpace 2 → F
  /-- The middle height. -/
  center : ℝ
  /-- The length of the interval of heights. -/
  size : ℝ
  positive : IsPositiveHalfPlaneChart o chart
  size_pos : 0 < size
  bottom : 0 ≤ center - size / 2
  top : center + size / 2 ≤ 1

namespace Slot

variable (W : Slot o)

/-- The height with coordinate `z`. -/
def height (z : ℝ) : ℝ := W.center + W.size * (z - 1 / 2)

/-- The point of the surface with coordinates `(x, y)`. -/
def surf (x y : ℝ) : F := W.chart (planeCoords x y)

/-- The point of the thickening with given coordinates. -/
def point (q : ℝ × ℝ × ℝ) : F × ℝ := (W.surf q.1 q.2.1, W.height q.2.2)

/-- The framed point with given coordinates. -/
def frame (q : ℝ × ℝ × ℝ) : FramedPoint F :=
  vertPoint (W.surf q.1 q.2.1) (W.height q.2.2) (W.size / 4)

/-- The coordinates of a point over the chart. -/
def coord (x : F × ℝ) : ℝ × ℝ × ℝ :=
  ((invFun W.chart x.1).1 0, (invFun W.chart x.1).1 1, 1 / 2 + (x.2 - W.center) / W.size)

/-- The framed points of a slot lie over its points. -/
@[simp] lemma proj_frame (q : ℝ × ℝ × ℝ) : (W.frame q).proj = W.point q := rfl

/-- The heights of a slot are strictly inside the unit interval. -/
lemma height_mem {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : W.height z ∈ Ioo (0 : ℝ) 1 := by
  have := mul_pos W.size_pos hz.1
  have := mul_pos W.size_pos (sub_pos.2 hz.2)
  have := W.bottom
  have := W.top
  simp only [height, mem_Ioo]
  constructor <;> linarith

/-- The height determines its coordinate. -/
lemma height_injective : Injective W.height := fun a b h => by
  have : W.size * (a - 1 / 2) = W.size * (b - 1 / 2) := add_left_cancel h
  linarith [mul_left_cancel₀ W.size_pos.ne' this]

/-- A point with non-negative first coordinate determines its coordinates. -/
lemma point_injOn : InjOn W.point {q | 0 ≤ q.1} := by
  rintro ⟨x, y, z⟩ hq ⟨x', y', z'⟩ hq' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨rfl, rfl⟩ := planeCoords_inj hq hq' (W.positive.1.injective h1)
  exact Prod.ext rfl (Prod.ext rfl (W.height_injective h2))

/-- The coordinates of the point with given coordinates. -/
lemma coord_point {q : ℝ × ℝ × ℝ} (hq : 0 ≤ q.1) : W.coord (W.point q) = q := by
  have : Nonempty (EuclideanHalfSpace 2) := ⟨planeCoords 0 0⟩
  simp only [coord, point, surf, height, leftInverse_invFun W.positive.1.injective _,
    planeCoords_zero hq, planeCoords_one hq]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show 1 / 2 + (W.center + W.size * (q.2.2 - 1 / 2) - W.center) / W.size = q.2.2
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ W.size_pos.ne']
  ring

/-- A point over the chart has the coordinates that give it back. -/
lemma point_coord {x : F × ℝ} (hx : x.1 ∈ range W.chart) :
    W.point (W.coord x) = x ∧ 0 ≤ (W.coord x).1 := by
  obtain ⟨p, hp⟩ := hx
  have : Nonempty (EuclideanHalfSpace 2) := ⟨p⟩
  have hc : (invFun W.chart x.1) = p := hp ▸ leftInverse_invFun W.positive.1.injective p
  refine ⟨Prod.ext ?_ ?_, by simp only [coord, hc]; exact p.2⟩
  · simp only [point, surf, coord, hc]
    rw [← hp]
    congr 1
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [planeCoords_zero p.2, planeCoords_one p.2]
  · simp only [point, height, coord]
    rw [show 1 / 2 + (x.2 - W.center) / W.size - 1 / 2 = (x.2 - W.center) / W.size by ring,
      mul_div_cancel₀ _ W.size_pos.ne']
    ring

/-- The coordinates are smooth over the chart. -/
lemma contMDiffAt_coord {x : F × ℝ} (hx : x.1 ∈ range W.chart) :
    ContMDiffAt thickeningModel 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ W.coord x := by
  obtain ⟨p, hp⟩ := hx
  have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun w : EuclideanHalfSpace 2 => w.1) := (𝓡∂ 2).contMDiff
  have h1 : ContMDiffAt thickeningModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : F × ℝ => (invFun W.chart z.1).1) x :=
    hv.contMDiffAt.comp x ((hp ▸ W.positive.contMDiffAt_invFun p).comp x contMDiffAt_fst)
  have hi : ∀ i, ContMDiffAt thickeningModel 𝓘(ℝ) ∞
      (fun z : F × ℝ => (invFun W.chart z.1).1 i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.contMDiffAt.comp x h1
  have h2 : ContMDiffAt thickeningModel 𝓘(ℝ) ∞
      (fun z : F × ℝ => 1 / 2 + (z.2 - W.center) / W.size) x :=
    (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const W.size)).contMDiff.contMDiffAt
      |>.comp x contMDiffAt_snd
  exact (hi 0).prodMk_space ((hi 1).prodMk_space h2)

/-- A point with first coordinate zero lies over the boundary. -/
lemma isBoundaryPoint_surf_zero (y : ℝ) : (𝓡∂ 2).IsBoundaryPoint (W.surf 0 y) :=
  W.positive.isBoundaryPoint (planeCoords_zero le_rfl)

/-- A point with positive first coordinate lies over the interior. -/
lemma isInteriorPoint_surf {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (𝓡∂ 2).IsInteriorPoint (W.surf x y) :=
  (W.positive.2.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (W.positive.bijective_differential _).2
    ((isInteriorPoint_halfPlane _).2 (by rwa [planeCoords_zero hx.le]))

/-- The part of the slot with first coordinate below `1`. -/
def inner : Set (F × ℝ) := W.point '' {q | q.1 ∈ Ico (0 : ℝ) 1 ∧ q.2.2 ∈ Ioo (0 : ℝ) 1}

/-- The part of a slot short of a given distance from the edge is open. -/
lemma isOpen_image_point (a : ℝ) :
    IsOpen (W.point '' {q | q.1 ∈ Ico (0 : ℝ) a ∧ q.2.2 ∈ Ioo (0 : ℝ) 1}) := by
  have h : W.point '' {q | q.1 ∈ Ico (0 : ℝ) a ∧ q.2.2 ∈ Ioo (0 : ℝ) 1} =
      {x : F × ℝ | x.1 ∈ range W.chart ∧
        (W.coord x).1 < a ∧ (W.coord x).2.2 ∈ Ioo (0 : ℝ) 1} := by
    ext x
    refine ⟨?_, fun ⟨hx, h1, h2⟩ => ⟨_, ⟨⟨(W.point_coord hx).2, h1⟩, h2⟩, (W.point_coord hx).1⟩⟩
    rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨_, rfl⟩, by rw [W.coord_point h1.1]; exact h1.2, by rw [W.coord_point h1.1]; exact h2⟩
  rw [h]
  refine isOpen_iff_mem_nhds.2 fun x ⟨hx, h1, h2⟩ => ?_
  have hc : ContinuousAt W.coord x := (W.contMDiffAt_coord hx).continuousAt
  filter_upwards [(W.positive.1.isOpen_range.preimage continuous_fst).mem_nhds hx,
    (hc.fst).preimage_mem_nhds (Iio_mem_nhds h1),
    (hc.snd.snd).preimage_mem_nhds (isOpen_Ioo.mem_nhds h2)] with z a b d
  exact ⟨a, b, d⟩

/-- The inner part of a slot is open. -/
lemma isOpen_inner : IsOpen W.inner := W.isOpen_image_point 1

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {c : P → ℝ × ℝ × ℝ} {s : Set P}

/-- A smooth family of coordinates with non-negative first coordinate gives a smooth family of
framed points. -/
lemma contMDiffWithinAt_frame {t : P} (ht : t ∈ s) (hc : ContDiffWithinAt ℝ ∞ c s t)
    (h0 : ∀ u ∈ s, 0 ≤ (c u).1) :
    ContMDiffWithinAt 𝓘(ℝ, P) thickeningModel.tangent ∞ (fun u => W.frame (c u)) s t := by
  have hh : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ) ∞ (fun u => W.height (c u).2.2) s t :=
    (contDiffWithinAt_const.add
      (contDiffWithinAt_const.mul (hc.snd.snd.sub contDiffWithinAt_const))).contMDiffWithinAt
  refine contMDiffWithinAt_vertPoint ?_ hh contMDiffWithinAt_const
  have hp : ContMDiffWithinAt 𝓘(ℝ, P) (𝓡∂ 2) ∞ (fun u => planeCoords (c u).1 (c u).2.1) s t := by
    have hv : ContDiffWithinAt ℝ ∞
        (fun u => (!₂[(c u).1, (c u).2.1] : EuclideanSpace ℝ (Fin 2))) s t :=
      contDiffWithinAt_euclidean.2 fun i => by
        fin_cases i
        exacts [hc.fst, hc.snd.fst]
    have he : ∀ u ∈ s, (planeCoords (c u).1 (c u).2.1).1 =
        (!₂[(c u).1, (c u).2.1] : EuclideanSpace ℝ (Fin 2)) := fun u hu => by
      rw [planeCoords, val_halfPlanePoint (by simpa using h0 u hu)]
      simp
    refine contMDiffWithinAt_iff_target.2 ⟨?_, ?_⟩
    · exact Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2
        (hv.continuousWithinAt.congr he (he t ht))
    · simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
      exact (hv.congr he (he t ht)).contMDiffWithinAt
  exact W.positive.2.1.contMDiffAt.comp_contMDiffWithinAt t hp

/-- The velocity of a curve given by coordinates. -/
lemma hasMFDerivWithinAt_point {g : ℝ → ℝ × ℝ × ℝ} {g' : ℝ × ℝ × ℝ} {J : Set ℝ} {t : ℝ}
    (ht : t ∈ J) (hg : HasDerivWithinAt g g' J t) (h0 : ∀ u ∈ J, 0 ≤ (g u).1) :
    ∃ v : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ,
      HasMFDerivWithinAt 𝓘(ℝ) thickeningModel (fun u => W.point (g u)) J t v ∧
        v 1 = (differential (𝓡∂ 2) (𝓡∂ 2) W.chart (planeCoords (g t).1 (g t).2.1)
          (!₂[g'.1, g'.2.1] : EuclideanSpace ℝ (Fin 2)), W.size * g'.2.2) := by
  have hg1 : HasDerivWithinAt (fun u => (g u).1) g'.1 J t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hg
  have hg2 : HasDerivWithinAt (fun u => (g u).2.1) g'.2.1 J t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hg
  have hg3 : HasDerivWithinAt (fun u => (g u).2.2) g'.2.2 J t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hg
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.toSpanSingleton ℝ (!₂[g'.1, g'.2.1] : EuclideanSpace ℝ (Fin 2))
  have hv : HasFDerivWithinAt (fun u => (planeCoords (g u).1 (g u).2.1).1) L J t := by
    have h : HasFDerivWithinAt (fun u => (!₂[(g u).1, (g u).2.1] : EuclideanSpace ℝ (Fin 2)))
        L J t := by
      refine hasFDerivWithinAt_euclidean.2 fun i => ?_
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
      · exact hg1.hasFDerivWithinAt.congr_fderiv (by ext; simp [L])
      · exact hg2.hasFDerivWithinAt.congr_fderiv (by ext; simp [L])
    refine h.congr' (fun u hu => ?_) ht
    rw [planeCoords, val_halfPlanePoint (by simpa using h0 u hu)]
    simp
  have hp : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun u => planeCoords (g u).1 (g u).2.1) J t L := by
    refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hv.continuousWithinAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      mfld_simps]
    exact hv
  have hψ := HasMFDerivAt.comp_hasMFDerivWithinAt t
    ((W.positive.2.1.mdifferentiableAt (by simp)).hasMFDerivAt) hp
  have hh : HasDerivWithinAt (fun u => W.height (g u).2.2) (W.size * g'.2.2) J t :=
    ((hg3.sub_const _).const_mul _).const_add _
  refine ⟨_, hψ.prodMk hh.hasFDerivWithinAt.hasMFDerivWithinAt, Prod.ext ?_ ?_⟩
  · show mfderiv (𝓡∂ 2) (𝓡∂ 2) W.chart _ (L 1) = _
    simp [L]
    rfl
  · show (1 : ℝ) * (W.size * g'.2.2) = W.size * g'.2.2
    ring

end Slot

end Splitting

end Canon.Skein

end
