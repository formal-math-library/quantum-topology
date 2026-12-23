import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Split
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Outward
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSplit.Meridian

/-!
# Splitting a variation of the cylinder at a straight row

A variation of the identity cylinder over the sphere of a row which shows in the column a picture
with straight lines round the middle height is split along the sphere of the second row by the
level through the middle plane of the column, a graph over the sphere. So it is a composite through
that sphere, once the colours of the second row have only their degrees and homomorphisms on the
first homology of its punctured sphere are determined by meridians of the points.

## Main results

* `Canon.RowSplit.IsSlab.isSplit`
* `Canon.RowSplit.IsSlab.exists_isComposite`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RowSplit

open Skein.RibbonLevel (lineFraming)
open SphereCurves (sphere₂)
open SpherePlane (axisPoint slopePlace hasDerivAt_slopePlace sqrt_one_add_sq_pos)

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace IsSlab

variable {r : ℕ} [r.AtLeastTwo] {R R' : SphereRow r}
  {s t : List (TangleEnd (UnrolledWeightModule r))}
  {M : DecoratedCobordism R.sphere R.sphere}
  {ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ R.sphere.identityCylinder.Carrier}
  {χ : EuclideanSpace ℝ (Fin 3) → UnitSphere 2 × Icc (0 : ℝ) 1}
  {d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
  {c δ μ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} {y : Fin R'.ends.length → ℝ}
  {P : Skein.SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

variable (ψ) in
/-- The time of the identification, less the time of the middle plane over the point. -/
def levelFun (p : M.Carrier) : ℝ := ((ψ p).2 : ℝ) - levelHeight (ψ p).1

variable (ψ) in
/-- The sphere at the middle plane in the variation. -/
def levelMap (Y : UnitSphere 2) : M.Carrier := back ψ (Y, levelHeight Y)

variable (h : IsSlab R R' M ψ χ d c δ μ x x' y P)
include h

omit h in
lemma back_apply_eq (p : M.Carrier) : back ψ (ψ p) = p := ψ.symm_apply_apply p

omit h in
lemma apply_back (q : UnitSphere 2 × Icc (0 : ℝ) 1) : ψ (back ψ q) = q := ψ.apply_symm_apply q

omit h in
lemma levelFun_back (q : UnitSphere 2 × Icc (0 : ℝ) 1) :
    levelFun ψ (back ψ q) = (q.2 : ℝ) - levelHeight q.1 :=
  congrArg (fun q : UnitSphere 2 × Icc (0 : ℝ) 1 => (q.2 : ℝ) - levelHeight q.1) (apply_back q)

omit h in
lemma levelFun_levelMap (Y : UnitSphere 2) : levelFun ψ (levelMap ψ Y) = 0 := by
  rw [levelMap, levelFun_back, sub_self]

omit h in
lemma contMDiff_levelFun : ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ (levelFun ψ) :=
  ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp
    (contMDiff_snd.comp ψ.contMDiff)).sub ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp
      (contMDiff_levelHeight.comp (contMDiff_fst.comp ψ.contMDiff)))

omit h in
lemma differential_levelFun_back (q : UnitSphere 2 × Icc (0 : ℝ) 1) (w : E2 × E1) :
    differential (collarModel 2) 𝓘(ℝ, ℝ) (levelFun ψ) (back ψ q)
      (differential (collarModel 2) (collarModel 2) (back ψ) q w) =
      differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) q.2 w.2 -
        differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (levelHeight q.1)
          (differential (𝓡 2) (𝓡∂ 1) levelHeight q.1 w.1) := by
  refine (DFunLike.congr_fun (differential_comp
    (contMDiff_levelFun.mdifferentiableAt (by simp))
    (contMDiff_back.mdifferentiableAt (by simp))) w).symm.trans ?_
  rw [show levelFun ψ ∘ back ψ = fun q => (q.2 : ℝ) - levelHeight q.1 from funext levelFun_back]
  have hv : ∀ p : Icc (0 : ℝ) 1, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) Subtype.val p :=
    fun p => contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero
  have hd := ((hv q.2).hasMFDerivAt.comp q (hasMFDerivAt_snd q)).sub
    ((hv (levelHeight q.1)).hasMFDerivAt.comp q
      (((contMDiff_levelHeight q.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
        (hasMFDerivAt_fst q)))
  exact DFunLike.congr_fun hd.mfderiv w

omit h in
lemma contMDiff_levelMap : ContMDiff (𝓡 2) (collarModel 2) ∞ (levelMap ψ) :=
  contMDiff_back.comp (contMDiff_id.prodMk contMDiff_levelHeight)

omit h in
lemma differential_levelPair (Y : UnitSphere 2) (u : E2) :
    differential (𝓡 2) (collarModel 2) (fun Y => (Y, levelHeight Y)) Y u =
      (show E2 × E1 from (u, differential (𝓡 2) (𝓡∂ 1) levelHeight Y u)) := by
  rw [differential, mfderiv_prodMk (f := fun Y : UnitSphere 2 => Y) mdifferentiableAt_id
    ((contMDiff_levelHeight Y).mdifferentiableAt (by simp))]
  show (mfderiv (𝓡 2) (𝓡 2) id Y u, _) = _
  rw [mfderiv_id]
  rfl

omit h in
lemma differential_levelMap (Y : UnitSphere 2) (u : E2) :
    differential (𝓡 2) (collarModel 2) (levelMap ψ) Y u =
      differential (collarModel 2) (collarModel 2) (back ψ) (Y, levelHeight Y)
        (show E2 × E1 from (u, differential (𝓡 2) (𝓡∂ 1) levelHeight Y u)) := by
  refine (DFunLike.congr_fun (differential_comp (I := 𝓡 2) (J := collarModel 2)
    (K := collarModel 2) (g := back ψ) (f := fun Y : UnitSphere 2 => (Y, levelHeight Y)) (x := Y)
    (contMDiff_back.mdifferentiableAt (by simp))
    ((contMDiff_id.prodMk contMDiff_levelHeight).mdifferentiableAt (n := ∞) (by simp))) u).trans ?_
  exact congrArg _ (differential_levelPair Y u)

lemma chart_point (i : Fin R'.ends.length) :
    chart ψ χ !₂[y i, 0, 0] = levelMap ψ (R'.point i).proj := by
  show back ψ (χ !₂[y i, 0, 0]) = _
  rw [h.chart_middle (h.abs_lt i).le, ← h.place_eq i]
  rfl

/-- On the level the graph is at the points of the second row. -/
lemma eq_point_of_mem {p : M.Carrier} (hp : p ∈ M.graph.image) (h0 : levelFun ψ p = 0) :
    ∃ i, p = levelMap ψ (R'.point i).proj := by
  have ht : (ψ p).2 = levelHeight (ψ p).1 := Subtype.ext (sub_eq_zero.1 h0)
  by_cases hc : ψ p ∈ χ '' Skein.columnBox (-(1 + δ)) (1 + δ)
  · obtain ⟨z, hz, hzp⟩ := hc
    have hp' : p = chart ψ χ z := (back_apply_eq p).symm.trans (congrArg (back ψ) hzp.symm)
    have h1 : z 1 = 0 := (h.snd_eq_levelHeight_iff hz).1 (by rw [hzp]; exact ht)
    obtain ⟨i, hi⟩ := h.mem_lines hz.1 hz.2.1 (show z 1 ∈ Icc (-μ) μ by
      rw [h1]; constructor <;> linarith [h.mu_pos]) (hp' ▸ hp)
    refine ⟨i, ?_⟩
    rw [hp', hi, h1, h.chart_point]
  · exfalso
    have hK : ψ p ∉ χ '' Skein.closedBox :=
      fun hk => hc (image_mono (Skein.closedBox_subset_columnBox h.delta_pos.le) hk)
    obtain ⟨m, hm⟩ := R.sphere.mem_image_verticalGraph.1
      ((h.variation.apply_mem_image_iff hK).2 hp)
    obtain ⟨a, ha, hpl⟩ := h.exists_place m
    refine hc ⟨!₂[a, 0, 0], h.mem_column (by simpa using ha) (by simp)
      (by simp [h.mu_pos.le]), ?_⟩
    rw [h.chart_middle ha, ← hpl]
    refine Prod.ext hm ?_
    show levelHeight (axisPoint (R.place m)) = _
    rw [ht, show axisPoint (R.place m) = (ψ p).1 from hm]

lemma exists_strand_point (i : Fin R'.ends.length) :
    levelMap ψ (R'.point i).proj ∈ M.graph.image := by
  obtain ⟨e, u, hu, he⟩ := h.exists_strand i (u := 0) (by simp [h.mu_pos.le])
  rw [← h.chart_point i, ← he]
  exact Or.inl (mem_iUnion.2 ⟨e, u, hu, rfl⟩)

omit h in
lemma injective_differential_levelMap (Y : UnitSphere 2) :
    Injective (differential (𝓡 2) (collarModel 2) (levelMap ψ) Y) := fun a b e => by
  rw [differential_levelMap, differential_levelMap] at e
  exact congrArg Prod.fst ((bijective_differential_back (ψ := ψ) _).1 e)

omit h in
/-- A vector upwards in time at a point of the level. -/
lemma exists_upward (p : Icc (0 : ℝ) 1) :
    ∃ e : E1, differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p e = (1 : ℝ) :=
  (isOrientationPreserving_intervalVal p).bijective.2 _

/-- Vectors in which the function grows complete the level to positive frames. -/
lemma preservesOrientation_level (Y : UnitSphere 2) (v : E2 × E1)
    (hv : 0 < differential (collarModel 2) 𝓘(ℝ, ℝ) (levelFun ψ) (levelMap ψ Y) v) :
    PreservesOrientation
      ((differential (𝓡 2) (collarModel 2) (levelMap ψ) Y).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
      (prodOrientation (sphere₂.orientation.orient Y) realOrientation)
      (M.bordism.orientation.orient (levelMap ψ Y)) := by
  have hde := injective_differential_levelMap (ψ := ψ) Y
  obtain ⟨e, he⟩ := exists_upward (levelHeight Y)
  set dv := differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (levelHeight Y)
  set dh := differential (𝓡 2) (𝓡∂ 1) levelHeight Y
  have hdh : ∀ u : E2, (dh u : E1) = (dv (dh u) : ℝ) • e := fun u =>
    injective_differential_val _ (by
      show dv (dh u) = dv ((dv (dh u) : ℝ) • e)
      rw [map_smul, he, smul_eq_mul, mul_one])
  set v₀ : E2 × E1 := differential (collarModel 2) (collarModel 2) (back ψ) (Y, levelHeight Y)
    (show E2 × E1 from (0, e))
  have hpos : 0 < differential (collarModel 2) 𝓘(ℝ, ℝ) (levelFun ψ) (levelMap ψ Y) v₀ := by
    show (0 : ℝ) < differential (collarModel 2) 𝓘(ℝ, ℝ) (levelFun ψ)
      (back ψ (Y, levelHeight Y)) v₀
    rw [differential_levelFun_back]
    show (0 : ℝ) < dv e - dv (dh 0)
    rw [map_zero, map_zero, sub_zero, he]
    exact one_pos
  refine SphereHandle.preservesOrientation_coprod_of_pos hde (fun u => ?_) hpos hv ?_
  · rw [differential_levelMap]
    exact (differential_levelFun_back _ _).trans (sub_self _)
  · have hse : PreservesOrientation (LinearMap.toSpanSingleton ℝ E1 e) realOrientation
        ((ManifoldOrientation.Icc 0 1).orient (levelHeight Y)) := by
      refine (isOrientationPreserving_intervalVal (levelHeight Y)).of_comp_left ?_
      rw [show dv.toLinearMap ∘ₗ LinearMap.toSpanSingleton ℝ E1 e = LinearMap.id from
        LinearMap.ext_ring (by simpa using he)]
      exact preservesOrientation_id _
    set f : E2 × E1 →ₗ[ℝ] ℝ := dv.toLinearMap ∘ₗ dh.toLinearMap ∘ₗ LinearMap.fst ℝ E2 E1
    set T := LinearMap.transvection f ((0 : E2), e)
    have hT : PreservesOrientation T
        (prodOrientation (sphere₂.orientation.orient Y)
          ((ManifoldOrientation.Icc 0 1).orient (levelHeight Y)))
        (prodOrientation (sphere₂.orientation.orient Y)
          ((ManifoldOrientation.Icc 0 1).orient (levelHeight Y))) := by
      rw [preservesOrientation_self_iff_det_pos, LinearMap.transvection.det]
      simp [f]
    have key := (((preservesOrientation_id (sphere₂.orientation.orient Y)).prodMap hse).comp
      hT).comp (h.isOrientationPreserving_back (Y, levelHeight Y))
    refine (congrArg (fun A : E2 × ℝ →ₗ[ℝ] E2 × E1 => PreservesOrientation A
      (prodOrientation (sphere₂.orientation.orient Y) realOrientation)
        (M.bordism.orientation.orient (levelMap ψ Y))) ?_).mpr key
    refine LinearMap.ext fun w => ?_
    show differential (𝓡 2) (collarModel 2) (levelMap ψ) Y w.1 + w.2 • v₀ =
      differential (collarModel 2) (collarModel 2) (back ψ) (Y, levelHeight Y)
        (show E2 × E1 from ((w.1, w.2 • e) + (dv (dh w.1) : ℝ) • ((0 : E2), e)))
    rw [differential_levelMap, ← map_smul, ← map_add]
    refine congrArg _ (Prod.ext ?_ ?_)
    · show w.1 + w.2 • (0 : E2) = w.1 + (dv (dh w.1) : ℝ) • (0 : E2)
      rw [smul_zero, smul_zero]
    · show dh w.1 + w.2 • e = w.2 • e + (dv (dh w.1) : ℝ) • e
      rw [← hdh w.1, add_comm]

/-- A vertical step of a line raises the function. -/
lemma differential_levelFun_up (i : Fin R'.ends.length) (q : ℝ) :
    differential (collarModel 2) 𝓘(ℝ, ℝ) (levelFun ψ) (levelMap ψ (R'.point i).proj)
      (differential (𝓡 3) (collarModel 2) (chart ψ χ) !₂[y i, 0, 0]
        (q • EuclideanSpace.single 1 1)) = q * deriv (lineTime c (y i)) 0 := by
  have hm : χ !₂[y i, 0, 0] = ((R'.point i).proj, levelHeight (R'.point i).proj) :=
    back_injective (ψ := ψ) (h.chart_point i)
  have ht : levelHeight (R'.point i).proj = clock (lineTime c (y i)) 0 :=
    (congrArg Prod.snd hm).symm.trans (h.snd_line (h.abs_lt i).le
      (h.abs_le_of_mem (show (0 : ℝ) ∈ Icc (-μ) μ by simp [h.mu_pos.le])).le)
  rw [h.differential_chart_up i (by simp [h.mu_pos.le]), hm, map_smul, levelMap,
    differential_levelFun_back]
  dsimp only
  rw [map_zero, map_zero, sub_zero, ht,
    val_differential_clock (lineTime_mem c _) (contDiff_lineTime c _), mul_one, smul_eq_mul]

/-- Along the great circle the column moves in the level. -/
lemma differential_chart_along (i : Fin R'.ends.length) :
    ∃ k : ℝ, 0 < k ∧
      differential (𝓡 3) (collarModel 2) (chart ψ χ) !₂[y i, 0, 0] (EuclideanSpace.single 0 1) =
        k • differential (𝓡 2) (collarModel 2) (levelMap ψ) (R'.point i).proj (R'.point i).2 := by
  set s := √(1 + (c * y i) ^ 2)
  have hs : 0 < s := sqrt_one_add_sq_pos _
  have hk : HasDerivAt (fun a => slopePlace (c * a) • (EuclideanSpace.single 0 1 : E2))
      ((1 / (s * (1 + s)) * c) • EuclideanSpace.single 0 1) (y i) :=
    ((hasDerivAt_slopePlace (c * y i)).comp (y i) (((hasDerivAt_id' (y i)).const_mul c).congr_deriv
      (mul_one c))).smul_const _
  refine ⟨1 / (s * (1 + s)) * c, mul_pos (by positivity) h.width.1, ?_⟩
  have hv : ∀ a : ℝ,
      (slopePlace (c * a) • EuclideanSpace.single 0 1 : E2) = !₂[slopePlace (c * a), 0] :=
    fun a => by ext m; fin_cases m <;> simp
  have hlev : ContMDiff (𝓡 2) (collarModel 2) ∞ fun Y : UnitSphere 2 => (Y, levelHeight Y) :=
    contMDiff_id.prodMk contMDiff_levelHeight
  set g : ℝ → UnitSphere 2 × Icc (0 : ℝ) 1 := (fun Y => (Y, levelHeight Y)) ∘ SpherePlane.point ∘
    fun a => slopePlace (c * a) • EuclideanSpace.single 0 1
  have hg : (fun a => χ ((0 : E3) + a • EuclideanSpace.single 0 1)) =ᶠ[𝓝 (y i)] g := by
    filter_upwards [(continuous_abs.tendsto (y i)).eventually (gt_mem_nhds (h.abs_lt i))] with a ha
    rw [show (0 : E3) + a • EuclideanSpace.single 0 1 = !₂[a, 0, 0] by
      ext m; fin_cases m <;> simp, h.chart_middle ha.le]
    simp only [g, comp_apply, hv]
    rfl
  have hgd : differential 𝓘(ℝ) (collarModel 2) g (y i) (1 : ℝ) =
      (1 / (s * (1 + s)) * c) • differential (𝓡 2) (collarModel 2)
        (fun Y => (Y, levelHeight Y)) (R'.point i).proj (R'.point i).2 := by
    have hd := (((hlev _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (y i)
      (((SpherePlane.contMDiff_point _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (y i)
        hk.hasFDerivAt.hasMFDerivAt)).mfderiv
    refine (DFunLike.congr_fun hd (1 : ℝ)).trans ?_
    show differential (𝓡 2) (collarModel 2) _ _ (differential (𝓡 2) (𝓡 2) SpherePlane.point _
      ((1 : ℝ) • (1 / (s * (1 + s)) * c) • EuclideanSpace.single 0 1)) = _
    rw [one_smul, map_smul, map_smul]
    refine congrArg (_ • ·) ?_
    show differential (𝓡 2) (collarModel 2) (fun Y => (Y, levelHeight Y))
        (SpherePlane.point (slopePlace (c * y i) • EuclideanSpace.single 0 1))
        (differential (𝓡 2) (𝓡 2) SpherePlane.point (slopePlace
          (c * y i) • EuclideanSpace.single 0 1)
          (EuclideanSpace.single 0 1)) =
      differential (𝓡 2) (collarModel 2) (fun Y => (Y, levelHeight Y))
        (SpherePlane.point !₂[R'.place i, 0])
        (differential (𝓡 2) (𝓡 2) SpherePlane.point !₂[R'.place i, 0] (EuclideanSpace.single 0 1))
    rw [hv, h.place_eq i]
  have hz : (!₂[y i, 0, 0] : E3) = 0 + y i • EuclideanSpace.single 0 1 := by
    ext m; fin_cases m <;> simp
  rw [chart, differential_comp (contMDiff_back.mdifferentiableAt (by simp))
    ((h.smooth _).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    hz, h.differential_line hg, hgd, ← hz,
    show χ !₂[y i, 0, 0] = ((R'.point i).proj, levelHeight (R'.point i).proj) from
      back_injective (ψ := ψ) (h.chart_point i), map_smul]
  exact congrArg (_ • ·) ((congrArg _ (differential_levelPair _ _)).trans
    (differential_levelMap _ _).symm)

/-- **The middle level splits the variation** along the sphere of the second row. -/
theorem isSplit
    (hdeg : ∀ j g, UnrolledWeightModule.weightDegree g (R'.ends.get j).1 → g = R'.degree j)
    (hext : ∀ F₁ F₂ : singularHomology 1 ↥R'.pointSetᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∀ i γ, IsPointMeridian sphere₂ R'.pointSet (R'.point i).proj γ →
        F₁ (loopHomologyClass γ) = F₂ (loopHomologyClass γ)) → F₁ = F₂) :
    M.IsSplit R'.sphere (levelFun ψ) (levelMap ψ) where
  contMDiff_fun := contMDiff_levelFun
  contMDiff_param := contMDiff_levelMap
  injective_param := fun a b e => congrArg Prod.fst (back_injective e)
  injective_differential := injective_differential_levelMap
  range_param := by
    refine subset_antisymm (range_subset_iff.2 fun Y => levelFun_levelMap Y) fun p hp => ?_
    refine ⟨(ψ p).1, ?_⟩
    have ht : levelHeight (ψ p).1 = (ψ p).2 := Subtype.ext (sub_eq_zero.1 hp).symm
    show back ψ ((ψ p).1, levelHeight (ψ p).1) = p
    rw [ht]
    exact back_apply_eq p
  differential_ne_zero Y h0 := by
    obtain ⟨e, he⟩ := exists_upward (levelHeight Y)
    have := (differential_levelFun_back (ψ := ψ) (Y, levelHeight Y)
      (show E2 × E1 from (0, e))).symm.trans (DFunLike.congr_fun h0
        (differential (collarModel 2) (collarModel 2) (back ψ) (Y, levelHeight Y)
          (show E2 × E1 from (0, e))))
    dsimp only at this
    rw [map_zero, map_zero, sub_zero, he] at this
    exact one_ne_zero this
  outward Y v hv := h.preservesOrientation_level Y v hv
  inFace_neg x := by
    show ((ψ (M.bordism.inFace x)).2 : ℝ) - levelHeight (ψ (M.bordism.inFace x)).1 < 0
    rw [h.variation.inFace x]
    show ((R.sphere.identityBordism.inFace x).2 : ℝ) - _ < 0
    rw [R.sphere.identityBordism_inFace]
    exact sub_neg.2 (coe_levelHeight_mem _).1
  outFace_pos x := by
    show 0 < ((ψ (M.bordism.outFace x)).2 : ℝ) - levelHeight (ψ (M.bordism.outFace x)).1
    rw [h.variation.outFace x]
    show 0 < ((R.sphere.identityBordism.outFace x).2 : ℝ) - _
    rw [R.sphere.identityBordism_outFace]
    exact sub_pos.2 (coe_levelHeight_mem _).2
  image_inter := by
    refine subset_antisymm (fun p hp => ?_) ?_
    · obtain ⟨i, hi⟩ := h.eq_point_of_mem hp.1 hp.2
      exact ⟨_, ⟨i, rfl⟩, hi.symm⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨h.exists_strand_point i, levelFun_levelMap _⟩
  coupon_ne_zero k q hq h0 := by
    obtain ⟨i, hi⟩ := h.eq_point_of_mem (Or.inr (mem_iUnion.2 ⟨k, q, hq, rfl⟩)) h0
    rw [← h.chart_point] at hi
    exact h.coupon_ne_chart k hq (by simpa using (h.abs_lt i).le) (by simp)
      (by simp [h.mu_pos.le]) hi
  crossing i e u hu he := by
    have he' : M.graph.curve e u = chart ψ χ !₂[y i, 0, 0] := he.trans (h.chart_point i).symm
    obtain ⟨m, q, hq, hm, hcol, hband, hvel⟩ := h.strand_data hu
      (by simpa using (h.abs_lt i).le) (by simp) (by simp [h.mu_pos.le]) he'
    obtain rfl : i = m := R'.strictMono_place.injective <| (h.place_eq _).trans <| Eq.trans
      (congrArg (fun a => slopePlace (c * a))
        (show y i = y m by simpa using congrArg (fun w : E3 => w 0) hm)) (h.place_eq m).symm
    obtain ⟨k, hk, hkd⟩ := h.differential_chart_along i
    refine ⟨hcol, ?_, k, hk, ?_⟩
    · show (0 : ℝ) < _ * differential (collarModel 2) 𝓘(ℝ, ℝ) (levelFun ψ)
        (levelMap ψ (R'.point i).proj) (M.graph.velocity e u)
      rw [hvel, h.differential_levelFun_up i]
      show (0 : ℝ) < (if (!(R'.ends.get i).2) = true then (-1 : ℝ) else 1) * _
      have := deriv_lineTime_pos c (y i) (t := 0) (by norm_num)
      cases (R'.ends.get i).2 <;> simp <;> exact mul_pos hq this
    · rw [hband, lineFraming, map_smul, hkd]
      show (bif (R'.ends.get i).2 then -1 else 1 : ℝ) • k • _ = k •
        differential (𝓡 2) (collarModel 2) (levelMap ψ) (R'.point i).proj
          ((if (!(R'.ends.get i).2) = true then (1 : ℝ) else -1) • (R'.point i).2)
      refine (smul_comm _ k _).trans (congrArg (k • ·) ?_)
      refine (map_smul _ _ _).symm.trans (congrArg _ (congrArg (· • _) ?_))
      cases (R'.ends.get i).2 <;> simp
  omega_param j hj z := by
    refine DFunLike.congr_fun (hext ((RelativeCohomologyOne.toHomologyHom M.omega).comp
      (singularHomologyMap 1 j)) (RelativeCohomologyOne.toHomologyHom R'.omega)
      fun i γ hγ => ?_) z
    let j' : C(↥R'.pointSetᶜ, M.Complement) := j
    refine (congrArg (RelativeCohomologyOne.toHomologyHom M.omega)
      (singularHomologyMap_loopHomologyClass j' γ)).trans ?_
    rw [R'.omega_meridian_eq i γ hγ, SphereRow.signedDegree]
    have hw := hdeg i _ (h.weightDegree_meridian i j' hj γ hγ)
    split_ifs at hw ⊢
    · exact hw
    · exact (neg_neg _).symm.trans (congrArg Neg.neg hw)
  admissible p hp hdis := by
    exfalso
    have := SpherePlane.connectedSpace
    set F : UnitSphere 2 × ℝ → M.Carrier := fun q =>
      back ψ (q.1, projIcc 0 1 zero_le_one (q.2 * levelHeight q.1))
    have hF : Continuous F := contMDiff_back.continuous.comp (continuous_fst.prodMk
      (continuous_projIcc.comp (continuous_snd.mul (continuous_subtype_val.comp
        (contMDiff_levelHeight.continuous.comp continuous_fst)))))
    set A : Set M.Carrier := F '' (univ ×ˢ Icc 0 1)
    have hA : IsPreconnected A := (isPreconnected_univ.prod isPreconnected_Icc).image _
      hF.continuousOn
    have hAN : A ⊆ {q | levelFun ψ q ≤ 0} := by
      rintro _ ⟨⟨Y, u⟩, ⟨-, hu⟩, rfl⟩
      show levelFun ψ (back ψ _) ≤ 0
      rw [levelFun_back, sub_nonpos]
      have h1 := coe_levelHeight_mem Y
      have h2 : u * (levelHeight Y : ℝ) ≤ levelHeight Y := mul_le_of_le_one_left h1.1.le hu.2
      dsimp only
      rw [projIcc_of_mem zero_le_one ⟨mul_nonneg hu.1 h1.1.le, h2.trans h1.2.le⟩]
      exact h2
    have hpA : p ∈ A := by
      have h1 := coe_levelHeight_mem (ψ p).1
      have h2 : ((ψ p).2 : ℝ) ≤ levelHeight (ψ p).1 := sub_nonpos.1 hp
      refine ⟨((ψ p).1, (ψ p).2 / levelHeight (ψ p).1), ⟨mem_univ _, div_nonneg (ψ p).2.2.1 h1.1.le,
        (div_le_one h1.1).2 h2⟩, ?_⟩
      show back ψ _ = p
      rw [div_mul_cancel₀ _ h1.1.ne', projIcc_val]
      exact back_apply_eq p
    refine disjoint_left.1 hdis (hA.subset_connectedComponentIn hpA hAN
      ⟨(SphereCurves.southPole, 0), ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩, ?_⟩)
      ⟨SphereCurves.southPole, rfl⟩
    show back ψ _ = _
    refine (congrArg (back ψ) ?_).trans (back_apply_eq _)
    refine Eq.trans ?_ ((h.variation.inFace _).trans (R.sphere.identityBordism_inFace _)).symm
    rw [zero_mul, projIcc_left]
    rfl

/-- **Splitting at a straight row.** The variation is a composite through the sphere of the second
row. -/
theorem exists_isComposite
    (hdeg : ∀ j g, UnrolledWeightModule.weightDegree g (R'.ends.get j).1 → g = R'.degree j)
    (hext : ∀ F₁ F₂ : singularHomology 1 ↥R'.pointSetᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∀ i γ, IsPointMeridian sphere₂ R'.pointSet (R'.point i).proj γ →
        F₁ (loopHomologyClass γ) = F₂ (loopHomologyClass γ)) → F₁ = F₂) :
    ∃ (A : DecoratedCobordism R.sphere R'.sphere) (G : DecoratedCobordism R'.sphere R.sphere),
      DecoratedCobordism.IsComposite A G M := by
  obtain ⟨A, G, -, hg⟩ := (h.isSplit hdeg hext).exists_isGluing
  exact ⟨A, G, A, G, M, DecoratedCobordism.isDiffeomorphic_refl _,
    DecoratedCobordism.isDiffeomorphic_refl _, DecoratedCobordism.isDiffeomorphic_refl _, hg⟩

end IsSlab

end Canon.RowSplit

end
