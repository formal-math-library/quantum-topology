import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Map
import Canon.Other.Proofs.Lemmas.Skein.StripModel.Frame

/-!
# The bigon as half of the model triangle

In strip coordinates `(x, y) ↦ (x, exp (-y))` is an orientation preserving open embedding of the
bigon onto the half `y > 0` of the model triangle. It carries the edge `x = 0` into the bottom and
the edge `x = 1` into one side of the top, so two boundary points with images on one edge lie on
one edge.

## Main definitions

* `Canon.Skein.Bigon.halfTriangle`: the embedding.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Bigon

open SmoothDisc
open StripModel (surface toBigon coordAt planeSwap discSwap)

/-- The embedding in the plane of the disc. -/
def halfTrianglePlane (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeSwap (stripPlane ((v 0 / √(1 - v 1 ^ 2) + 1) / 2) (Real.exp (-(v 1 / √(1 - v 1 ^ 2)))))

lemma halfTrianglePlane_stripPlane (x y : ℝ) :
    halfTrianglePlane (stripPlane x y) = planeSwap (stripPlane x (Real.exp (-y))) := by
  have hs := stripScale_pos y
  have e : √(1 - (y * stripScale y) ^ 2) = stripScale y := by
    rw [show 1 - (y * stripScale y) ^ 2 = stripScale y ^ 2 by
      linear_combination (-1 : ℝ) * stripScale_sq y, Real.sqrt_sq hs.le]
  have h0 : ((2 * x - 1) * stripScale y / stripScale y + 1) / 2 = x := by
    rw [mul_div_cancel_right₀ _ hs.ne']; ring
  have h1 : y * stripScale y / stripScale y = y := mul_div_cancel_right₀ _ hs.ne'
  simp only [halfTrianglePlane, stripPlane, Canon.planePoint_zero, Canon.planePoint_one, e, h0, h1]

lemma contDiffAt_halfTrianglePlane {v : EuclideanSpace ℝ (Fin 2)} (hv : v 1 ^ 2 < 1) :
    ContDiffAt ℝ ∞ halfTrianglePlane v := by
  have h : ∀ i, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v i) v := fun i =>
    (contDiff_piLp_apply 2 (i := i)).contDiffAt
  have hr := (contDiffAt_const.sub ((h 1).pow 2)).sqrt (sub_pos.2 hv).ne'
  have hne : √(1 - v 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hv)).ne'
  have hx := (((h 0).div hr hne).add (contDiffAt_const (c := (1 : ℝ)))).div_const 2
  have hy := ((h 1).div hr hne).neg.exp
  exact StripModel.contDiff_planeSwap.contDiffAt.comp v (contDiffAt_planePoint
    (((contDiffAt_const.mul hx).sub contDiffAt_const).mul
        (contDiff_stripScale.contDiffAt.comp v hy))
    (hy.mul (contDiff_stripScale.contDiffAt.comp v hy)))

lemma sq_stripPlane_one_lt (x y : ℝ) : stripPlane x y 1 ^ 2 < 1 := by
  simpa [stripPlane] using sq_mul_stripScale_lt y

/-- The Jacobian of the embedding in the plane is positive. -/
lemma det_fderiv_halfTrianglePlane_pos (x y : ℝ) :
    0 < LinearMap.det (fderiv ℝ halfTrianglePlane (stripPlane x y) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  set D := fderiv ℝ halfTrianglePlane (stripPlane x y)
  set e := Real.exp (-y)
  have hd : HasFDerivAt halfTrianglePlane D (stripPlane x y) :=
    ((contDiffAt_halfTrianglePlane (sq_stripPlane_one_lt x y)).differentiableAt
      (by simp)).hasFDerivAt
  have hswap : ∀ w, planeSwap w =
      w 1 • EuclideanSpace.single 0 (1 : ℝ) + w 0 • EuclideanSpace.single 1 (1 : ℝ) := fun w =>
    plane_ext (by simp [planeSwap]) (by simp [planeSwap])
  have key : ∀ a b : ℝ,
      D (stripVelocity x y a b) = planeSwap (stripVelocity x e a (-e * b)) := fun a b => by
    have hx : HasDerivAt (fun s : ℝ => x + s * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add x
    have hy : HasDerivAt (fun s : ℝ => y + s * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add y
    have h₁ := hasDerivAt_stripPlane hx hy
    simp only [zero_mul, add_zero] at h₁
    have h₂ := hasDerivAt_stripPlane hx hy.neg.exp
    simp only [Pi.neg_apply, zero_mul, add_zero, mul_neg] at h₂
    have h₃ : HasDerivAt (fun s => planeSwap (stripPlane (x + s * a) (Real.exp (-(y + s * b)))))
        (planeSwap (stripVelocity x e a (-e * b))) 0 := by
      simp only [hswap, neg_mul]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          h₂).smul_const _).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          h₂).smul_const _)
    exact ((hd.comp_hasDerivAt_of_eq (0 : ℝ) h₁ (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (halfTrianglePlane_stripPlane _ _).symm)).unique h₃
  have h : 0 < cross (D (stripVelocity x y 1 0)) (D (stripVelocity x y 0 1)) := by
    rw [key, key]
    have hs := stripScale_pos e
    have he : 0 < e := Real.exp_pos _
    simp [cross, planeSwap, stripVelocity]
    positivity
  rw [show cross (D (stripVelocity x y 1 0)) (D (stripVelocity x y 0 1)) = _ from
    cross_map (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) _ _] at h
  refine pos_of_mul_pos_left h ?_
  have hs := stripScale_pos y
  simp [cross, stripVelocity]
  positivity

open Classical in
/-- The embedding on the disc, the marked points going to one of the triangle. -/
def halfTriangleDisc (z : SmoothDisc) : SmoothDisc :=
  if h : z ∈ bigon.marked then clamp (Canon.planePoint 1 0)
  else discSwap
    (stripPoint (stripInv ⟨z, h⟩).1 (Real.exp (-(stripInv ⟨z, h⟩).2))).1

lemma halfTriangleDisc_of_notMem (z : bigon.punctured) : halfTriangleDisc z.1 =
    discSwap (stripPoint (stripInv z).1 (Real.exp (-(stripInv z).2))).1 :=
  dif_neg z.2

lemma halfTriangleDisc_mem_marked_iff (z : SmoothDisc) :
    halfTriangleDisc z ∈ (surface false).marked ↔ z ∈ bigon.marked := by
  by_cases h : z ∈ bigon.marked
  · refine iff_of_true ?_ h
    rw [halfTriangleDisc, dif_pos h]
    exact StripModel.mem_points_of_sq (by rw [val_clamp_planePoint (by norm_num)]; simp)
  · refine iff_of_false (fun hm => ?_) h
    rw [halfTriangleDisc_of_notMem ⟨z, h⟩] at hm
    refine (StripModel.discSwap_stripPoint_mem_iff
      (p := ((stripInv ⟨z, h⟩).1, Real.exp (-(stripInv ⟨z, h⟩).2), 0))
      (stripInv_mem ⟨z, h⟩)).1 hm ⟨stripInv_mem ⟨z, h⟩, fun _ => (Real.exp_pos _).ne', ?_⟩
    simp

lemma eventually_val_halfTriangleDisc (z : bigon.punctured) :
    ∀ᶠ w in 𝓝 z.1, (halfTriangleDisc w).val = halfTrianglePlane w.val := by
  filter_upwards [bigon.punctured.isOpen.mem_nhds z.2] with w hw
  rw [halfTriangleDisc_of_notMem ⟨w, hw⟩]
  exact (StripModel.val_discSwap _).trans
    (congrArg planeSwap (val_stripPoint (stripInv_mem ⟨w, hw⟩) _))

lemma contMDiffAt_halfTriangleDisc {z : SmoothDisc} (hz : z ∉ bigon.marked) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ halfTriangleDisc z :=
  (contMDiffAt_of_map (eventually_val_halfTriangleDisc ⟨z, hz⟩)
    (contDiffAt_halfTrianglePlane (sq_val_one_lt ⟨z, hz⟩))).1

/-- The bigon onto the half `y > 0` of the model triangle. -/
def halfTriangle : bigon.punctured → (surface false).punctured :=
  MarkedSurface.puncturedMap (f := halfTriangleDisc) halfTriangleDisc_mem_marked_iff

lemma contMDiff_halfTriangle : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ halfTriangle :=
  MarkedSurface.contMDiff_puncturedMap halfTriangleDisc_mem_marked_iff fun _ hz =>
    contMDiffAt_halfTriangleDisc hz

lemma isOrientationPreserving_halfTriangle :
    IsOrientationPreserving bigon.puncturedOrientation (surface false).puncturedOrientation
      halfTriangle :=
  MarkedSurface.isOrientationPreserving_puncturedMap halfTriangleDisc_mem_marked_iff
    (fun _ hz => contMDiffAt_halfTriangleDisc hz) fun z hz => by
      refine (preservesOrientation_of_map (eventually_val_halfTriangleDisc ⟨z, hz⟩)
        ((contDiffAt_halfTrianglePlane (sq_val_one_lt ⟨z, hz⟩)).of_le (by simp))).2 ?_
      have e := val_stripPoint (stripInv_mem ⟨z, hz⟩) (stripInv ⟨z, hz⟩).2
      rw [stripPoint_stripInv] at e
      rw [e]
      exact det_fderiv_halfTrianglePlane_pos _ _

lemma toBigon_halfTriangle (z : bigon.punctured) :
    toBigon false (halfTriangle z) = stripPoint (stripInv z).1 (Real.exp (-(stripInv z).2)) :=
  Subtype.ext ((congrArg discSwap (halfTriangleDisc_of_notMem z)).trans
    (StripModel.discSwap_discSwap _))

/-- The embedding in strip coordinates. -/
lemma coordAt_halfTriangle (q : bigon.punctured × ℝ) :
    coordAt false (halfTriangle q.1, q.2) =
      ((spotOf q).1, Real.exp (-(spotOf q).2.1), (spotOf q).2.2) := by
  show spotOf (toBigon false (halfTriangle q.1), q.2) = _
  rw [toBigon_halfTriangle]
  exact spotOf_spotPoint
    (p := ((spotOf q).1, Real.exp (-(spotOf q).2.1), q.2)) (spotOf_mem_slab q)

lemma isOpenEmbedding_halfTriangle : Topology.IsOpenEmbedding halfTriangle := by
  have hc : Topology.IsOpenEmbedding fun z =>
      stripPoint (stripInv z).1 (Real.exp (-(stripInv z).2)) := by
    have hi : LeftInverse (fun q : ℝ × ℝ => stripPoint q.1 q.2) stripInv := stripPoint_stripInv
    have hcont : Continuous fun q : ℝ × ℝ => stripPoint q.1 q.2 := by
      have h : Continuous fun q : ℝ × ℝ => stripPlane q.1 q.2 :=
        Canon.continuous_planePoint
          (((continuous_const.mul continuous_fst).sub continuous_const).mul
            (contDiff_stripScale.continuous.comp continuous_snd))
          (continuous_snd.mul (contDiff_stripScale.continuous.comp continuous_snd))
      exact (continuous_clamp.comp h).subtype_mk _
    refine isOpenEmbedding_stripPoint_comp
      (g := fun z => ((stripInv z).1, Real.exp (-(stripInv z).2)))
      ((Topology.IsEmbedding.id.prodMap (Real.isOpenEmbedding_exp.isEmbedding.comp
        (Homeomorph.neg ℝ).isEmbedding)).comp (hi.isEmbedding hcont continuous_stripInv))
      stripInv_mem (O := {q : ℝ × ℝ | 0 < q.2}) (isOpen_lt continuous_const continuous_snd)
      fun q hq => ⟨fun ⟨z, hz⟩ => hz ▸ Real.exp_pos _, fun hpos => ?_⟩
    refine ⟨stripPoint q.1 (-Real.log q.2), ?_⟩
    simp only [stripInv_stripPoint hq, neg_neg, Real.exp_log (show 0 < q.2 from hpos)]
  have e : toBigon false ∘ halfTriangle =
      fun z => stripPoint (stripInv z).1 (Real.exp (-(stripInv z).2)) :=
    funext toBigon_halfTriangle
  refine ⟨Topology.IsEmbedding.of_comp contMDiff_halfTriangle.continuous
    (StripModel.contMDiff_toBigon false).continuous (e ▸ hc.isEmbedding), ?_⟩
  rw [show range halfTriangle = toBigon false ⁻¹' range (toBigon false ∘ halfTriangle) by
    rw [range_comp, preimage_image_eq _ (StripModel.toBigon_injective false)], e]
  exact hc.isOpen_range.preimage (StripModel.contMDiff_toBigon false).continuous

/-- Points with images on one edge of the triangle lie on one edge of the bigon. -/
lemma sameBoundaryEdge_of_halfTriangle {x y : bigon.punctured}
    (h : SameBoundaryEdge (halfTriangle x) (halfTriangle y)) : SameBoundaryEdge x y := by
  have hlev := (StripModel.sameEdge_of_sameBoundaryEdge
    (q := (halfTriangle x, (0 : ℝ))) (q' := (halfTriangle y, (0 : ℝ))) h).1
  have hx : halfTriangle x ∈ (𝓡∂ 2).boundary (surface false).punctured :=
    connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  have hb := (StripModel.isBoundaryPoint_iff (q := (halfTriangle x, (0 : ℝ)))).1 hx
  rw [coordAt_halfTriangle (x, 0), coordAt_halfTriangle (y, 0)] at hlev
  rw [coordAt_halfTriangle (x, 0)] at hb
  exact sameBoundaryEdge_of_eq (p := (x, (0 : ℝ))) (q := (y, (0 : ℝ))) hb hlev

end Canon.Skein.Bigon

end
