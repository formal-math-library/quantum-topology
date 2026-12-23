import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Skein.StatedSign.Value
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.BoundaryChart
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.LayeredMap
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Sliding the ends of a tangle along the boundary

An isotopy moves any one end of a stated tangle, at its height, to any other point of its boundary
edge, and keeps the other ends. So all ends can be moved at once to given points of their edges.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- A bump on the line, one on `[-1,1]` and zero off `(-2,2)`. -/
def slideBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The displacement by `a` along the edge of the half plane, cut off outside a square. -/
def slideMap (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  v + (a * (slideBump (v 0) * slideBump (v 1))) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

@[simp] lemma slideMap_apply_zero (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    slideMap a v 0 = v 0 := by
  simp [slideMap]

@[simp] lemma slideMap_apply_one (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    slideMap a v 1 = v 1 + a * (slideBump (v 0) * slideBump (v 1)) := by
  simp [slideMap]

lemma mapsTo_slideMap (a : ℝ) : MapsTo (slideMap a) (range (𝓡∂ 2)) (range (𝓡∂ 2)) :=
  fun v hv => by
    rw [range_modelWithCornersEuclideanHalfSpace] at hv ⊢
    simpa using hv

lemma slideMap_zero : slideMap 0 = id := funext fun v => by simp [slideMap]

lemma slideMap_eq_self (a : ℝ) {v : EuclideanSpace ℝ (Fin 2)} (hv : 2 ≤ |v 0| ∨ 2 ≤ |v 1|) :
    slideMap a v = v := by
  have h : ∀ x : ℝ, 2 ≤ |x| → slideBump x = 0 := fun x hx =>
    slideBump.zero_of_le_dist (by simpa [slideBump, Real.dist_eq] using hx)
  rcases hv with hv | hv <;> simp [slideMap, h _ hv]

lemma contDiff_slideMap :
    ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => slideMap z.1 z.2 := by
  have hc : ∀ i, ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => slideBump (z.2 i) :=
    fun i =>
    slideBump.contDiff.comp ((contDiff_piLp_apply 2).comp contDiff_snd)
  exact contDiff_snd.add ((contDiff_fst.mul ((hc 0).mul (hc 1))).smul contDiff_const)

/-- For small displacements the slide is a diffeomorphism of the plane. -/
lemma exists_slideMap_bijective : ∃ δ > 0, δ ≤ 1 ∧ ∀ a : ℝ, |a| ≤ 2 * δ →
    Bijective (slideMap a) ∧ ∀ v, Bijective (fderiv ℝ (slideMap a) v) := by
  obtain ⟨M, hM⟩ := slideBump.hasCompactSupport.deriv.exists_bound_of_continuous
    ((slideBump.contDiff (n := 1)).continuous_deriv le_rfl)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨1 / (2 * (M + 1)), by positivity, ?_, fun a ha => ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  have hk : ∀ x y : ℝ, |a * slideBump x * deriv slideBump y| < 1 := fun x y => by
    have h1 : |slideBump x| ≤ 1 := by
      rw [abs_of_nonneg slideBump.nonneg]
      exact slideBump.le_one
    have h2 : |deriv slideBump y| ≤ M := hM y
    rw [abs_mul, abs_mul]
    calc |a| * |slideBump x| * |deriv slideBump y|
        ≤ 2 * (1 / (2 * (M + 1))) * 1 * M := by gcongr
      _ = M / (M + 1) := by field_simp
      _ < 1 := (div_lt_one (by positivity)).2 (lt_add_one M)
  have hd : ∀ x : ℝ, Differentiable ℝ fun y => y + a * slideBump x * slideBump y := fun x =>
    differentiable_id.add (((slideBump.contDiff (n := 1)).differentiable one_ne_zero).const_mul _)
  have hmono : ∀ x : ℝ, StrictMono fun y => y + a * slideBump x * slideBump y := fun x => by
    refine strictMono_of_deriv_pos fun y => ?_
    have h1 : HasDerivAt slideBump (deriv slideBump y) y :=
      ((slideBump.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
    rw [((hasDerivAt_id' y).fun_add (h1.const_mul (a * slideBump x))).deriv]
    linarith [neg_abs_le (a * slideBump x * deriv slideBump y), hk x y]
  have hsurj : ∀ x : ℝ, Surjective fun y => y + a * slideBump x * slideBump y := fun x => by
    have hb : ∀ y, |a * slideBump x * slideBump y| ≤ |a| := fun y => by
      rw [abs_mul, abs_mul, abs_of_nonneg (slideBump.nonneg (x := x)),
        abs_of_nonneg (slideBump.nonneg (x := y)), mul_assoc]
      exact mul_le_of_le_one_right (abs_nonneg a)
        (mul_le_one₀ slideBump.le_one slideBump.nonneg slideBump.le_one)
    refine (hd x).continuous.surjective ?_ ?_
    · exact tendsto_atTop_mono
        (fun y => by
          simp only [id_eq]
          linarith [neg_abs_le (a * slideBump x * slideBump y), hb y])
        (tendsto_atTop_add_const_right atTop (-|a|) tendsto_id)
    · exact tendsto_atBot_mono
        (fun y => by
          simp only [id_eq]
          linarith [le_abs_self (a * slideBump x * slideBump y), hb y])
        (tendsto_atBot_add_const_right atBot |a| tendsto_id)
  refine ⟨⟨fun v w h => ?_, fun w => ?_⟩, fun v => ?_⟩
  · have h0 : v 0 = w 0 := by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h
    simp only [slideMap_apply_one, h0, ← mul_assoc] at h1
    ext i
    fin_cases i
    exacts [h0, (hmono (w 0)).injective h1]
  · obtain ⟨y, hy⟩ := hsurj (w 0) (w 1)
    refine ⟨!₂[w 0, y], ?_⟩
    ext i
    fin_cases i
    · simp
    · simpa [mul_assoc] using hy
  · have hp : ∀ i, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => slideBump (u i))
        (deriv slideBump (v i) • (EuclideanSpace.proj (𝕜 := ℝ) i :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) v := fun i =>
      HasDerivAt.comp_hasFDerivAt (h₂ := ⇑slideBump)
        (f := fun u : EuclideanSpace ℝ (Fin 2) => u i) v
        ((slideBump.contDiff (n := 1)).differentiable one_ne_zero (v i)).hasDerivAt
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hD := (hasFDerivAt_id v).add ((((hp 0).mul (hp 1)).const_mul a).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hinj : Injective (fderiv ℝ (slideMap a) v) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      rw [show slideMap a = id + fun u : EuclideanSpace ℝ (Fin 2) =>
        (a * ((fun x : EuclideanSpace ℝ (Fin 2) => slideBump (x 0)) *
          fun x : EuclideanSpace ℝ (Fin 2) => slideBump (x 1)) u) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from rfl,
        hD.fderiv] at hw
      have e0 : w 0 = 0 := by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hw
      have e1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hw
      simp [e0] at e1
      have e1' : w 1 * (1 + a * slideBump (v 0) * deriv slideBump (v 1)) = 0 := by linarith
      ext i
      fin_cases i
      · simpa using e0
      · exact (mul_eq_zero.1 e1').resolve_right fun h => by
          linarith [neg_abs_le (a * slideBump (v 0) * deriv slideBump (v 1)), hk (v 0) (v 1)]
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ (slideMap a) v).toLinearMap)
      hinj⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F}

omit [T2Space F] in
lemma IsPositiveHalfPlaneChart.zero_of_isBoundaryPoint {ψ : EuclideanHalfSpace 2 → F}
    (hψ : IsPositiveHalfPlaneChart o ψ) {p : EuclideanHalfSpace 2}
    (h : (𝓡∂ 2).IsBoundaryPoint (ψ p)) : p.1 0 = 0 := by
  by_contra hp
  exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 h
    ((hψ.2.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hψ.bijective_differential p).2 ((isInteriorPoint_halfPlane p).2
        (lt_of_le_of_ne p.2 (Ne.symm hp))))

/-- The point of the edge of the half plane at a parameter. -/
def edgePoint (a : ℝ) : EuclideanHalfSpace 2 := planeCoords 0 a

lemma edgePoint_val (a : ℝ) : (edgePoint a).1 = !₂[0, a] := by
  rw [edgePoint, planeCoords, val_halfPlanePoint (by simp)]
  simp

/-- An end in the middle part of the edge of a chart slides to another point there. -/
lemma exists_slide_edgePoint {δ : ℝ} (hδ : δ ≤ 1) (hbij : ∀ a : ℝ, |a| ≤ 2 * δ →
    Bijective (slideMap a) ∧ ∀ v, Bijective (fderiv ℝ (slideMap a) v))
    {ψ : EuclideanHalfSpace 2 → F} (hψ : IsPositiveHalfPlaneChart o ψ) (α : StatedTangle F)
    {a b h : ℝ} (ha : |a| < δ) (hb : |b| < δ) (hz : (ψ (edgePoint a), h) ∈ α.endPoints) :
    ∃ β, α.IsIsotopic β ∧
      β.endPoints = insert (ψ (edgePoint b), h) (α.endPoints \ {(ψ (edgePoint a), h)}) := by
  set c : ℝ → ℝ := fun s => (b - a) * Real.smoothTransition s with hc
  have hc2 : ∀ s, |c s| ≤ 2 * δ := fun s => by
    rw [hc, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one s)).trans ?_
    linarith [abs_sub b a]
  have hcs : ContDiff ℝ ∞ c := contDiff_const.mul Real.smoothTransition.contDiff
  have hgs : ∀ s, ContDiff ℝ ∞ (slideMap (c s)) := fun s =>
    contDiff_slideMap.comp ((contDiff_const (c := c s)).prodMk contDiff_id)
  set g : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
    fun s => halfPlaneMap (slideMap (c s)) with hg
  have hgv : ∀ s p, (𝓡∂ 2) (g s p) = slideMap (c s) ((𝓡∂ 2) p) := fun s p =>
    coe_halfPlaneMap (mapsTo_slideMap _) p
  have hgbij : ∀ s, Bijective (g s) := fun s => by
    refine ⟨fun x y e => (𝓡∂ 2).injective ((hbij _ (hc2 s)).1.1 ?_), fun y => ?_⟩
    · rw [← hgv, e, hgv]
    · obtain ⟨v, hv⟩ := (hbij _ (hc2 s)).1.2 ((𝓡∂ 2) y)
      have hv0 : 0 ≤ v 0 := by
        have : v 0 = y.1 0 :=
          (slideMap_apply_zero (c s) v).symm.trans (congrArg (fun u => u 0) hv)
        rw [this]
        exact y.2
      exact ⟨⟨v, hv0⟩, (𝓡∂ 2).injective ((hgv s _).trans hv)⟩
  set C : Set (EuclideanHalfSpace 2) := (𝓡∂ 2) ⁻¹' Metric.closedBall 0 4
  have hgC : ∀ s p, p ∉ C → g s p = p := fun s p hp => by
    refine (𝓡∂ 2).injective ((hgv s p).trans (slideMap_eq_self _ ?_))
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right, not_le] at hp
    by_contra hn
    push Not at hn
    have := EuclideanSpace.norm_sq_eq ((𝓡∂ 2) p)
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at this
    nlinarith [abs_lt.1 hn.1, abs_lt.1 hn.2]
  have : Nonempty (EuclideanHalfSpace 2) := ⟨edgePoint a⟩
  obtain ⟨Φ, hΦ, hΦψ, hΦid, hΦout⟩ := exists_diffeomorph_extend hψ.1 hψ.2.1
    hψ.bijective_differential (g := g)
    (contMDiff_halfPlaneMap (γ := fun s => slideMap (c s))
      (contDiff_slideMap.comp ((hcs.comp contDiff_fst).prodMk contDiff_snd))
      fun s => mapsTo_slideMap _) hgbij
    (fun s x => by
      rw [hg, mfderiv_halfPlaneMap (hgs s) (mapsTo_slideMap _)]
      exact (hbij _ (hc2 s)).2 _)
    ((𝓡∂ 2).isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 4)) hgC
  have h0 : ∀ x, Φ 0 x = x := hΦid 0 <| by
    funext p
    refine (𝓡∂ 2).injective ((hgv 0 p).trans ?_)
    simp [hc, Real.smoothTransition.zero_of_nonpos le_rfl, slideMap_zero]
  have hfin : (α.endPoints.image Prod.snd \ {h}).Finite :=
    ((finite_range _).image _).subset sdiff_subset
  obtain ⟨χ, hχ, hχ1, -, hχO⟩ := exists_contDiff_bump (isCompact_singleton (x := h))
    hfin.isClosed.isOpen_compl (singleton_subset_iff.2 fun hh => hh.2 rfl)
  rw [nhdsSet_singleton] at hχ1
  have hχ0 : ∀ w ∈ α.endPoints, w.2 ≠ h → ∀ᶠ u in 𝓝 w.2, χ u = 0 := fun w hw hne =>
    notMem_tsupport_iff_eventuallyEq.1 fun hm => hχO hm ⟨mem_image_of_mem _ hw, hne⟩
  have hfix : ∀ w ∈ α.endPoints, w.2 = h → w ≠ (ψ (edgePoint a), h) → w.1 ∉ ψ '' C := by
    rintro w hw hwh hne ⟨q, -, hq⟩
    obtain ⟨p, rfl⟩ := hw
    obtain ⟨p₀, hp₀⟩ := hz
    have hne' : p ≠ p₀ := fun e => hne (e ▸ hp₀)
    refine α.isTangleBand.heights_ne p p₀ hne' ?_ (hwh.trans (congrArg Prod.snd hp₀).symm)
    show SameBoundaryEdge (α.endPoint p).proj.1 (α.endPoint p₀).proj.1
    rw [← hq, show (α.endPoint p₀).proj.1 = ψ (edgePoint a) from congrArg Prod.fst hp₀]
    exact hψ.sameBoundaryEdge
      (hψ.zero_of_isBoundaryPoint (hq ▸ α.isTangleBand.end_boundary p.1 p.2))
      (by simp [edgePoint_val])
  have hT : ∀ p : α.End, IsLayerPoint Φ χ (α.endPoint p).proj := fun p => by
    by_cases hh : (α.endPoint p).proj.2 = h
    · exact .inl (by rw [hh, hχ1.self_of_nhds]; exact hχ1)
    · refine .inl ?_
      have := hχ0 _ (mem_range_self p) hh
      rw [this.self_of_nhds]
      exact this
  refine ⟨⟨layerTangle hΦ hχ h0 α.toTangle hT, α.state⟩,
    isIsotopic_layerTangle hΦ hχ h0 α.toTangle hT α.state, ?_⟩
  classical
  have key : ∀ w ∈ α.endPoints, layerMap Φ χ w =
      if w = (ψ (edgePoint a), h) then (ψ (edgePoint b), h) else w := fun w hw => by
    split_ifs with e
    · subst e
      refine Prod.ext ?_ rfl
      show Φ (χ h) (ψ (edgePoint a)) = ψ (edgePoint b)
      rw [hχ1.self_of_nhds, hΦψ]
      refine congrArg ψ ((𝓡∂ 2).injective ((hgv 1 _).trans ?_))
      show slideMap (c 1) (edgePoint a).1 = (edgePoint b).1
      have h1 : slideBump a = 1 := slideBump.one_of_mem_closedBall
        (by simpa [slideBump] using (ha.trans_le hδ).le)
      have h2 : slideBump (0 : ℝ) = 1 := slideBump.one_of_mem_closedBall (by simp [slideBump])
      ext i
      fin_cases i <;> simp [edgePoint_val, hc, h1, h2, Real.smoothTransition.one_of_one_le le_rfl]
    · refine Prod.ext ?_ rfl
      show Φ (χ w.2) w.1 = w.1
      by_cases hh : w.2 = h
      · exact hΦout _ _ (hfix w hw hh e)
      · rw [(hχ0 w hw hh).self_of_nhds, h0]
  have hrange : StatedTangle.endPoints ⟨layerTangle hΦ hχ h0 α.toTangle hT, α.state⟩ =
      layerMap Φ χ '' α.endPoints := by
    rw [StatedTangle.endPoints, StatedTangle.endPoints, ← range_comp]
    rfl
  rw [hrange]
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [key u hu]
    split_ifs with e
    exacts [mem_insert _ _, mem_insert_of_mem _ ⟨hu, e⟩]
  · rintro (rfl | ⟨hw, hne⟩)
    · exact ⟨_, hz, (key _ hz).trans (if_pos rfl)⟩
    · exact ⟨w, hw, (key w hw).trans (if_neg hne)⟩

/-- An end slides to any point of its boundary edge. -/
theorem exists_slide (o : ManifoldOrientation (𝓡∂ 2) F) (α : StatedTangle F) {z : F × ℝ}
    (hz : z ∈ α.endPoints) {y : F} (hy : SameBoundaryEdge z.1 y) :
    ∃ β, α.IsIsotopic β ∧ β.endPoints = insert (y, z.2) (α.endPoints \ {z}) := by
  obtain ⟨δ, hδ0, hδ1, hbij⟩ := exists_slideMap_bijective
  set P : F → Prop := fun w =>
    ∃ β, α.IsIsotopic β ∧ β.endPoints = insert (w, z.2) (α.endPoints \ {z})
  set E := connectedComponentIn ((𝓡∂ 2).boundary F) z.1
  have hPz : P z.1 := ⟨α, .refl _, by
    rw [insert_sdiff_singleton, insert_eq_of_mem hz]⟩
  have hloc : ∀ w ∈ E, ∀ᶠ w' in 𝓝[E] w, P w ↔ P w' := by
    intro w hw
    have hwb := connectedComponentIn_subset _ _ hw
    obtain ⟨ψ, hψ, hψw, -⟩ := exists_isPositiveHalfPlaneChart (o := o) hwb univ_mem
    have hU : ψ '' {p | |p.1 1| < δ} ∈ 𝓝 w := by
      refine (hψ.1.isOpenMap _ ((isOpen_lt ((PiLp.continuous_apply 2 _ 1).comp
        continuous_subtype_val).abs continuous_const))).mem_nhds ⟨_, ?_, hψw⟩
      show |(halfPlanePoint 0).1 1| < δ
      rw [val_halfPlanePoint (by simp)]
      simpa using hδ0
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hU] with w' ⟨p, hp, hpw⟩ hw'
    have hp' : p = edgePoint (p.1 1) := by
      refine Subtype.ext ?_
      rw [edgePoint_val]
      ext i
      fin_cases i
      · exact hψ.zero_of_isBoundaryPoint
          (by rw [hpw]; exact (connectedComponentIn_subset _ _ hw' :))
      · rfl
    have hw0 : w = ψ (edgePoint 0) := hψw.symm.trans (congrArg ψ <| Subtype.ext <| by
      rw [edgePoint_val, val_halfPlanePoint (by simp)]
      simp)
    have step : ∀ a b : ℝ, |a| < δ → |b| < δ → P (ψ (edgePoint a)) → P (ψ (edgePoint b)) := by
      rintro a b ha hb ⟨β, hαβ, hβ⟩
      obtain ⟨γ, hβγ, hγ⟩ := exists_slide_edgePoint hδ1 hbij hψ β ha hb
        (hβ ▸ mem_insert _ _)
      refine ⟨γ, hαβ.trans _ _ _ hβγ, ?_⟩
      rw [hγ, hβ, insert_sdiff_of_mem _ (mem_singleton _), sdiff_singleton_eq_self]
      rintro ⟨hm, hne⟩
      obtain ⟨q, hq⟩ := hm
      obtain ⟨q₀, hq₀⟩ := hz
      have : (ψ (edgePoint a), z.2) ∈ β.endPoints := hβ ▸ mem_insert _ _
      refine α.isTangleBand.heights_ne q q₀ 
        (fun e => hne (by rw [mem_singleton_iff, ← hq, e]; exact hq₀)) ?_
        ((congrArg Prod.snd hq).trans (congrArg Prod.snd hq₀).symm)
      show SameBoundaryEdge (α.endPoint q).proj.1 (α.endPoint q₀).proj.1
      rw [show (α.endPoint q).proj.1 = ψ (edgePoint a) from congrArg Prod.fst hq,
        show (α.endPoint q₀).proj.1 = z.1 from congrArg Prod.fst hq₀]
      refine SameBoundaryEdge.trans (hψ.sameBoundaryEdge (q := edgePoint 0)
        (by simp [edgePoint_val]) (by simp [edgePoint_val])) ?_
      rw [← hw0]
      exact SameBoundaryEdge.symm hw
    have hp1 : |p.1 1| < δ := hp
    rw [hw0, ← hpw, hp']
    exact ⟨step 0 _ (by simpa) hp1, step _ 0 hp1 (by simpa)⟩
  have hE : IsPreconnected E := isPreconnected_connectedComponentIn
  exact (hE.induction₂' (fun u v => P u → P v) (fun w hw => (hloc w hw).mono fun w' h =>
    ⟨h.1, h.2⟩) (fun u v w _ _ _ h h' hu => h' (h hu))
    (mem_connectedComponentIn hy.mem_boundary) hy) hPz

/-- All ends move at once to chosen points of their edges, one for each edge and height. -/
theorem exists_endPoints_eq (o : ManifoldOrientation (𝓡∂ 2) F) (α : StatedTangle F)
    (τ : F × ℝ → F) (hτ : ∀ z : F × ℝ, (𝓡∂ 2).IsBoundaryPoint z.1 → SameBoundaryEdge z.1 (τ z))
    (hττ : ∀ z : F × ℝ, (𝓡∂ 2).IsBoundaryPoint z.1 → τ (τ z, z.2) = τ z) :
    ∃ β, α.IsIsotopic β ∧ ∀ z ∈ β.endPoints, τ z = z.1 := by
  induction h : {z ∈ α.endPoints | τ z ≠ z.1}.ncard using Nat.strong_induction_on generalizing α
    with
  | _ n ih =>
    by_cases he : ∀ z ∈ α.endPoints, τ z = z.1
    · exact ⟨α, .refl _, he⟩
    push Not at he
    obtain ⟨z, hz, hne⟩ := he
    have hb := StatedTangle.isBoundaryPoint_of_mem_endPoints hz
    obtain ⟨β, hαβ, hβ⟩ := exists_slide o α hz (hτ z hb)
    have hf : {w ∈ α.endPoints | τ w ≠ w.1}.Finite := (finite_range _).subset (sep_subset _ _)
    have hlt : {w ∈ β.endPoints | τ w ≠ w.1}.ncard < n := by
      rw [← h]
      refine ncard_lt_ncard ((ssubset_iff_of_subset fun w hw => ?_).2
        ⟨z, ⟨hz, hne⟩, fun hm => ?_⟩) hf
      · obtain ⟨hw, hw'⟩ := hw
        rw [hβ] at hw
        rcases hw with rfl | hw
        exacts [absurd (hττ z hb) hw', ⟨hw.1, hw'⟩]
      · obtain ⟨hm, -⟩ := hm
        rw [hβ] at hm
        rcases hm with e | hm
        exacts [hne (congrArg Prod.fst e).symm, hm.2 rfl]
    obtain ⟨γ, hβγ, hγ⟩ := ih _ hlt β rfl
    exact ⟨γ, hαβ.trans _ _ _ hβγ, hγ⟩

end Canon.Skein

end
