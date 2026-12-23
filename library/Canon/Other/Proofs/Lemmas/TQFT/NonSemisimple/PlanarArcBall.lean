import Canon.Other.Proofs.Lemmas.Manifold.Relative.PathValue
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.InSpace
import Canon.Other.Proofs.Lemmas.Manifold.SliceMotion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Transport
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBallUnique

/-!
# Balls with one planar arc

An arc in the upper half of the plane `y = 0` that crosses the closed unit ball between the two
ends of the orthogonal arc and runs along the radii there, framed to its left by any positive
factor, is the graph of a ball with one arc.

## Main results

* `Canon.BallArc.exists_isUnitBall_of_planarArc`
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.BallArc

open DecoratedSurface (gradingSphere)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem point_zero_eq : point 0 = slicePoint ⟨-4 / 5, 3 / 5⟩ := by
  rw [point_zero]
  ext i
  fin_cases i <;> simp

private theorem point_one_eq : point 1 = slicePoint ⟨4 / 5, 3 / 5⟩ := by
  rw [point_one]
  ext i
  fin_cases i <;> simp

private theorem normal_zero_eq : normal 0 = -(4 / 3 : ℝ) • planeFraming (point 0) := by
  rw [point_zero]
  ext i
  fin_cases i <;> norm_num [planeFraming, normal, angle, sin_halfAngle, cos_halfAngle,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem normal_one_eq : normal 1 = (4 / 3 : ℝ) • planeFraming (point 1) := by
  rw [point_one]
  ext i
  fin_cases i <;> norm_num [planeFraming, normal, angle, sin_halfAngle, cos_halfAngle,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- A map that fixes the sphere fixes the framing of the plane there. -/
private theorem fderiv_planeFraming_of_fixed {Ψ : E3 → E3} {q : ℂ} (hq : ‖q‖ = 1)
    (hd : DifferentiableAt ℝ Ψ (slicePoint q)) (hfix : ∀ p, ‖p‖ = 1 → Ψ p = p) :
    fderiv ℝ Ψ (slicePoint q) (planeFraming (slicePoint q)) = planeFraming (slicePoint q) := by
  have hc : HasDerivAt (fun s : ℝ ↦ slicePoint (cexp (s * I) * q)) (slicePoint (I * q)) 0 := by
    have h := slicePoint.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const I).cexp).mul_const q)
    simpa [Function.comp_def] using h
  have h0 : slicePoint (cexp ((0 : ℝ) * I) * q) = slicePoint q := by simp
  have h := (h0.symm ▸ hd.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hc
  have he : HasDerivAt (Ψ ∘ fun s : ℝ ↦ slicePoint (cexp (s * I) * q)) (slicePoint (I * q)) 0 :=
    hc.congr_of_eventuallyEq (.of_forall fun s ↦ hfix _ (by simp [hq]))
  have hp : planeFraming (slicePoint q) = slicePoint (I * q) := by
    ext i; fin_cases i <;> simp [planeFraming]
  rw [hp]
  have e := h.unique he
  rwa [h0] at e

/-- An arc of the upper half plane across the ball, leaving the ends of the orthogonal arc along
their radii, with a positive multiple of its framing in the plane, is the graph of a ball with one
arc. -/
theorem exists_isUnitBall_of_planarArc (r : ℕ) [r.AtLeastTwo] {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (hγne : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (hγinj : InjOn γ (Icc 0 1)) (hy : ∀ t ∈ Icc (0 : ℝ) 1, γ t 1 = 0)
    (hdy : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t 1 = 0)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, 0 < γ t 2) (hγin : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ t‖ < 1)
    (h0 : γ 0 = point 0) (h1 : γ 1 = point 1) (hd0 : deriv γ 0 = -γ 0) (hd1 : deriv γ 1 = γ 1)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w t) :
    ∃ (X : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r 0))
      (ι : X.Carrier → EuclideanSpace ℝ (Fin 3)) (i : Fin X.graph.numEdges),
      X.IsUnitBall ∧ X.IsPlanarIn (closedBall 0 1) ι ∧
      (∀ y, ι (X.bordism.outFace y) = Subtype.val y) ∧
      (∀ p, ι (X.bordism.outCollar p) = Canon.Manifold.RadialCollar.halfCollar 0 (-1) 1 p) ∧
      (∀ e : X.graph.Strand, e = Sum.inr i) ∧ X.graph.edgeColour i = BallArc.colour r ∧
      ι '' X.graph.image = γ '' Icc 0 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ι (X.graph.curve (Sum.inr i) t) = γ t ∧
        differential (collarModel 2) (𝓡 3) ι (X.graph.curve (Sum.inr i) t)
          (X.graph.velocity (Sum.inr i) t) = deriv γ t ∧
        differential (collarModel 2) (𝓡 3) ι (X.graph.curve (Sum.inr i) t)
          (X.graph.band (Sum.inr i) t).2 = w t • planeFraming (deriv γ t) := by
  have hunit : ‖γ 0‖ = 1 ∧ ‖γ 1‖ = 1 := by
    rw [h0, h1, point_zero, point_one]
    constructor <;> norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1 := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | h
    · exact hunit.1.le
    rcases ht.2.eq_or_lt with rfl | h'
    · exact hunit.2.le
    exact (hγin t ⟨h, h'⟩).le
  have hneg : ∀ p : E3, planeFraming (-p) = -planeFraming p := fun p ↦ by
    ext i
    fin_cases i <;> simp [planeFraming]
  have hvcross : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < verticalCross (deriv γ t) (w t • planeFraming (deriv γ t)) := fun t ht ↦ by
    rw [show verticalCross (deriv γ t) (w t • planeFraming (deriv γ t)) =
      w t * verticalCross (deriv γ t) (planeFraming (deriv γ t)) by simp [verticalCross]; ring]
    exact mul_pos (hw0 t ht) (verticalCross_planeFraming_pos (hdy t ht) (hγne t ht))
  obtain ⟨Ψ, hfix, hball, hplane, hfar, himg⟩ := BallArc.exists_diffeomorph_planarArc hγ hγne
    hγinj hy hγin h0 h1
    (by rw [hd0, inner_neg_right, real_inner_self_eq_norm_sq, hunit.1]; norm_num)
    (by rw [hd1, real_inner_self_eq_norm_sq, hunit.2]; norm_num)
  let D := BallArc.domain
  let val := D.val
  have hvals : ContMDiff (collarModel 2) (𝓡 3) ∞ val := D.contMDiff_val
  have hΨs : ContDiff ℝ ∞ Ψ := Ψ.contMDiff.contDiff
  have hΨbij : ∀ p, Bijective (fderiv ℝ Ψ p) := fun p ↦ by
    have hb : Bijective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) Ψ p) :=
      (Ψ.mfderivToContinuousLinearEquiv (by simp) p).bijective
    rwa [mfderiv_eq_fderiv] at hb
  have hjd : ∀ x, differential (collarModel 2) (𝓡 3) (Ψ ∘ val) x =
      (fderiv ℝ Ψ (val x)).comp (differential (collarModel 2) (𝓡 3) val x) := fun x ↦ by
    have hc := mfderiv_comp x ((Ψ.contMDiff (val x)).mdifferentiableAt (by simp))
      ((hvals x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    exact hc
  have hjb : ∀ x, Bijective (mfderiv (collarModel 2) (𝓡 3) (Ψ ∘ val) x) := fun x ↦ by
    show Bijective (differential (collarModel 2) (𝓡 3) (Ψ ∘ val) x)
    rw [hjd]
    exact (hΨbij _).comp (D.bijective_differential_val x)
  have hjr : range (Ψ ∘ val) = range val := by
    rw [range_comp, BallArc.domain.range_val]
    refine Subset.antisymm ?_ fun q hq ↦ ⟨Ψ.symm q, ?_, Ψ.apply_symm_apply q⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact mem_closedBall_zero_iff.2 ((hball p).1 (mem_closedBall_zero_iff.1 hp))
    · refine mem_closedBall_zero_iff.2 ((hball _).2 ?_)
      rw [Ψ.apply_symm_apply]
      exact mem_closedBall_zero_iff.1 hq
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_range_eq_of_bijective_mfderiv (Ψ.contMDiff.comp hvals)
    (Ψ.injective.comp D.val_injective) hjb hvals D.val_injective D.bijective_differential_val hjr
  have hφd : ∀ x w, differential (collarModel 2) (𝓡 3) val (φ x)
      (differential (collarModel 2) (collarModel 2) φ x w) =
        fderiv ℝ Ψ (val x) (differential (collarModel 2) (𝓡 3) val x w) := fun x w ↦ by
    have hc := mfderiv_comp x ((hvals (φ x)).mdifferentiableAt (by simp))
      ((φ.contMDiff x).mdifferentiableAt (by simp))
    rw [show val ∘ φ = Ψ ∘ val from funext hφ] at hc
    have e : differential (collarModel 2) (𝓡 3) (Ψ ∘ val) x w = _ := DFunLike.congr_fun hc w
    rw [hjd] at e
    exact e.symm
  have hφout : ∀ y, φ (BallArc.bordism.outFace y) = BallArc.bordism.outFace y := fun y ↦
    D.val_injective ((hφ _).trans ((congrArg Ψ (BallArc.val_outFace y)).trans
      ((hfix _ (norm_eq_of_mem_sphere y)).trans (BallArc.val_outFace y).symm)))
  have hor : IsOrientationPreserving BallArc.bordism.orientation BallArc.bordism.orientation φ :=
    fun x ↦ by
      have h1 : PreservesOrientationAt BallArc.domain.orientation (standardOrientation 3)
          (val ∘ φ) x := by
        rw [show val ∘ φ = Ψ ∘ val from funext hφ]
        exact PreservesOrientationAt.comp (g := Ψ) (f := val)
          (isOrientationPreserving_of_eventually_eq_id hfar (val x))
          (D.isOrientationPreserving_val x) (Ψ.mdifferentiable (by simp) _)
          ((hvals x).mdifferentiableAt (by simp))
      exact PreservesOrientationAt.of_comp_left (D.isOrientationPreserving_val (φ x)) h1
        ((hvals _).mdifferentiableAt (by simp)) (φ.mdifferentiable (by simp) x)
  -- the arc with its framing in the plane
  set v : ℝ → E3 := fun t ↦ w t • planeFraming (deriv γ t) with hvdef
  have hv : ContDiff ℝ ∞ v := by
    have h : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
    rw [hvdef]
    refine hw.smul ?_
    exact contDiff_euclidean.2 fun i ↦ by
      fin_cases i <;> simp [planeFraming] <;>
        first
        | exact contDiff_const
        | exact (contDiff_euclidean.1 h _).neg
        | exact contDiff_euclidean.1 h _
  have hmemγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D.carrier := fun t ht ↦
    mem_closedBall_zero_iff.2 (hnorm t ht)
  set band : ℝ → TangentBundle (collarModel 2) D.Space := fun t ↦ D.lift (γ t) (v t)
  have hvband : ∀ t ∈ Icc (0 : ℝ) 1, val (band t).proj = γ t ∧
      differential (collarModel 2) (𝓡 3) val (band t).proj (band t).2 = v t := fun t ht ↦
    ⟨D.val_lift_proj (hmemγ t ht) _, D.differential_val_lift (hmemγ t ht) _⟩
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, differential (collarModel 2) (𝓡 3) val (band t).proj
      (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (band s).proj) (Icc 0 1) t (1 : ℝ)) =
        deriv γ t := fun t ht ↦
    (D.differential_val_mfderivWithin hγ.contDiffOn hmemγ (uniqueDiffOn_Icc one_pos) ht).trans
      ((hγ.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc one_pos t ht))
  let G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) D.Space :=
    { BallArc.graph r with
      edge := fun _ ↦ band
      smooth_edge := fun _ ↦ D.contMDiffOn_lift hγ.contDiffOn hv.contDiffOn hmemγ
      independent_edge := fun _ t ht ↦ LinearIndependent.pair_iff.2 fun a b hab ↦ by
        refine LinearIndependent.pair_iff.1 (linearIndependent_of_verticalCross_ne_zero
          (hvcross t ht).ne') a b ?_
        have h := congrArg (differential (collarModel 2) (𝓡 3) val (band t).proj) hab
        erw [map_add, map_smul, map_smul, map_zero, hvel t ht, (hvband t ht).2] at h
        exact h
      injOn_edge := by
        rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
        refine Prod.ext (Subsingleton.elim (α := Fin 1) i j) (hγinj hs ht ?_)
        rw [← (hvband s hs).1, ← (hvband t ht).1]
        exact congrArg val h
      loop_ne_edge := fun i ↦ i.elim0
      edge_notMem_coupon := fun _ _ _ c ↦ c.elim0
      end_notMem_coupon := fun _ _ _ _ c ↦ c.elim0
      attached := fun _ _ c ↦ c.elim0 }
  -- the carried graph
  have htan : ∀ t, BallArc.tangent t ≠ 0 := fun t ↦
    (BallArc.linearIndependent_tangent_normal t).ne_zero 0
  have hdΨ : ∀ t, HasDerivAt (Ψ ∘ BallArc.point)
      (fderiv ℝ Ψ (BallArc.point t) (BallArc.tangent t)) t := fun t ↦
    (hΨs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (BallArc.hasDerivAt_point t)
  obtain ⟨rev, g, hg⟩ := exists_intervalReparam (hΨs.comp BallArc.contDiff_point) hγ
    (fun t _ ↦ by
      rw [(hdΨ t).deriv]
      exact fun e ↦ htan t ((hΨbij _).1 (e.trans (map_zero _).symm)))
    hγne hγinj (by rw [image_comp, himg])
  have hgI : ∀ t ∈ Icc (0 : ℝ) 1, g.toFun t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ g.mem_Icc ht
  obtain rfl : rev = false := by
    cases rev
    · rfl
    have hz0 := hg 0 (left_mem_Icc.2 zero_le_one)
    simp only [↓reduceIte, sub_zero, comp_apply, g.map_zero] at hz0
    rw [hfix _ (by rw [← h1, hunit.2])] at hz0
    exact absurd (BallArc.injOn_point (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
      (hz0.trans h0)) one_ne_zero
  replace hg : ∀ t ∈ Icc (0 : ℝ) 1, Ψ (BallArc.point t) = γ (g.toFun t) := fun t ht ↦ by
    simpa using hg t ht
  have hgd : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ Ψ (BallArc.point t) (BallArc.tangent t) =
      deriv g.toFun t • deriv γ (g.toFun t) := fun t ht ↦ by
    have h2 : HasDerivAt (γ ∘ g.toFun) (deriv g.toFun t • deriv γ (g.toFun t)) t :=
      (hγ.differentiable (by simp) _).hasDerivAt.scomp t
        (g.smooth.differentiable (by simp) t).hasDerivAt
    have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht
    rw [← h2.hasDerivWithinAt.derivWithin hu, ← (hdΨ t).hasDerivWithinAt.derivWithin hu]
    exact derivWithin_congr (fun s hs ↦ hg s hs) (hg t ht)
  set n : ℝ → E3 := fun t ↦ fderiv ℝ Ψ (BallArc.point t) (BallArc.normal t) with hn
  set n' : ℝ → E3 := fun t ↦ v (g.toFun t) with hn'
  have hcross : ∀ t ∈ Icc (0 : ℝ) 1, 0 < verticalCross (deriv γ (g.toFun t)) (n t) :=
    fun t ht ↦ by
    have h' := verticalCross_planeFraming_pos (v := BallArc.tangent t)
      (by simp [BallArc.tangent]) (htan t)
    rw [BallArc.planeFraming_tangent, show verticalCross (BallArc.tangent t)
      ((2 * BallArc.halfAngle) • BallArc.normal t) =
        (2 * BallArc.halfAngle) * verticalCross (BallArc.tangent t) (BallArc.normal t) by
          simp [verticalCross]; ring] at h'
    have h := verticalCross_differential_pos hplane hfar (p := BallArc.point t)
      (by simp [BallArc.point]) (v := BallArc.tangent t) (w := BallArc.normal t)
      (by simp [BallArc.tangent]) (by simp [BallArc.normal])
      ((mul_pos_iff_of_pos_left (mul_pos two_pos BallArc.halfAngle_pos)).1 h')
    rw [hgd t ht, show verticalCross (deriv g.toFun t • deriv γ (g.toFun t)) (n t) =
      deriv g.toFun t * verticalCross (deriv γ (g.toFun t)) (n t) by
        simp [verticalCross]; ring] at h
    exact (mul_pos_iff_of_pos_left (g.deriv_pos t)).1 h
  have hhom : IsTransverselyHomotopic (Ψ ∘ BallArc.point) n n' := by
    refine IsTransverselyHomotopic.of_linear
      (((hΨs.fderiv_right (m := ∞) (by simp)).comp BallArc.contDiff_point).clm_apply
        BallArc.contDiff_normal).contDiffOn (hv.comp g.smooth).contDiffOn (fun u hu t ht ↦ ?_) ?_
    · refine linearIndependent_of_verticalCross_ne_zero (ne_of_gt ?_)
      have hpos := hvcross _ (hgI t ht)
      rw [(hdΨ t).deriv, hgd t ht, show verticalCross (deriv g.toFun t • deriv γ (g.toFun t))
        ((1 - u) • n t + u • n' t) = deriv g.toFun t *
          ((1 - u) * verticalCross (deriv γ (g.toFun t)) (n t) +
            u * verticalCross (deriv γ (g.toFun t)) (n' t)) by
          simp [verticalCross]; ring]
      refine mul_pos (g.deriv_pos t) ?_
      rcases hu.1.eq_or_lt with rfl | hu0
      · simpa using hcross t ht
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) (hcross t ht).le)
          (mul_pos hu0 hpos)
    · have hd : ∀ p, DifferentiableAt ℝ Ψ p := hΨs.differentiable (by simp)
      have e0 : fderiv ℝ Ψ (BallArc.point 0) (BallArc.normal 0) = BallArc.normal 0 := by
        have h := fderiv_planeFraming_of_fixed (q := ⟨-4 / 5, 3 / 5⟩) (by
          rw [← norm_slicePoint, ← point_zero_eq, ← h0, hunit.1]) (hd _) hfix
        rw [← point_zero_eq] at h
        rw [normal_zero_eq, map_smul, h]
      have e1 : fderiv ℝ Ψ (BallArc.point 1) (BallArc.normal 1) = BallArc.normal 1 := by
        have h := fderiv_planeFraming_of_fixed (q := ⟨4 / 5, 3 / 5⟩) (by
          rw [← norm_slicePoint, ← point_one_eq, ← h1, hunit.2]) (hd _) hfix
        rw [← point_one_eq] at h
        rw [normal_one_eq, map_smul, h]
      rintro t (rfl | rfl)
      · refine ⟨w 0 * (3 / 4), mul_pos (hw0 0 (left_mem_Icc.2 zero_le_one)) (by norm_num), ?_⟩
        simp only [hn, hn', hvdef, g.map_zero, e0, hd0, h0, mul_smul]
        rw [normal_zero_eq, smul_smul (3 / 4 : ℝ)]
        norm_num [hneg]
      · refine ⟨w 1 * (3 / 4), mul_pos (hw0 1 (right_mem_Icc.2 zero_le_one)) (by norm_num), ?_⟩
        simp only [hn, hn', hvdef, g.map_one, e1, hd1, h1, mul_smul]
        rw [normal_one_eq, smul_smul (3 / 4 : ℝ)]
        norm_num
  have hcur : ∀ t ∈ Icc (0 : ℝ) 1, φ (BallArc.band t).proj = (band (g.toFun t)).proj :=
    fun t ht ↦ D.val_injective ((hφ _).trans (((congrArg Ψ (BallArc.val_band ht)).trans
      (hg t ht)).trans (hvband _ (hgI t ht)).1.symm))
  obtain ⟨F, hF⟩ := EmbeddedRibbonGraph.exists_carriesStrand_of_isTransverselyHomotopic
    (T := BallArc.graph r) (T' := G) (f := φ) hvals D.bijective_differential_val (i := 0) (i' := 0)
    (h := g) (c := Ψ ∘ BallArc.point) (n := n) (n' := n') (hΨs.comp BallArc.contDiff_point)
    hcur (fun t ht ↦ (hvband _ (hgI t ht)).1.trans (hg t ht).symm)
    (fun t ht ↦ ⟨deriv g.toFun t, (g.deriv_pos t).ne', by
      rw [(hdΨ t).deriv, hgd t ht]
      exact congrArg (deriv g.toFun t • ·) (hvel _ (hgI t ht)).symm⟩)
    (fun t ht ↦ by
      refine Eq.trans ?_ (hφd _ _).symm
      show fderiv ℝ Ψ (BallArc.point t) (BallArc.normal t) = fderiv ℝ Ψ (val (BallArc.band t).proj)
        (differential (collarModel 2) (𝓡 3) val (BallArc.band t).proj (BallArc.band t).2)
      rw [BallArc.differential_val_band ht, show val (BallArc.band t).proj = _ from
        BallArc.val_band ht])
    (fun t ht ↦ (hvband _ (hgI t ht)).2.symm) hhom
  have hG : EmbeddedRibbonGraph.IsCarriedBy φ (BallArc.cobordism r).graph G :=
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, Fin.rec0, fun _ ↦ rfl, Fin.rec0, Fin.rec0, Fin.rec0,
      fun j ↦ ⟨g, F, (Subsingleton.elim (0 : Fin 1) j) ▸ hF⟩⟩
  let X := (BallArc.cobordism r).transport (B := BallArc.bordism) (G := G) hor
    (fun x ↦ isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x) hφout hG
  have hedge : ∀ e : X.graph.Strand, e = Sum.inr (0 : Fin 1) := by
    rintro (e | e)
    · exact e.elim0
    · exact congrArg Sum.inr (Subsingleton.elim (α := Fin 1) e 0)
  have himage : val '' X.graph.image = γ '' Icc 0 1 := by
    ext p
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
        rw [hedge e] at ht ⊢
        exact ⟨t, ht, ((hvband t ht).1).symm⟩
      · exact (mem_iUnion.1 hx).choose.elim0
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(band t).proj, Or.inl (mem_iUnion.2 ⟨Sum.inr (0 : Fin 1), t, ht, rfl⟩),
        (hvband t ht).1⟩
  have hgraph : ∀ x ∈ X.graph.image, val x 1 = 0 ∧ 0 < val x 2 := fun x hx ↦ by
    obtain ⟨t, ht, e⟩ := himage.subset (mem_image_of_mem val hx)
    rw [← e]
    exact ⟨hy t ht, hz t ht⟩
  have hplanar : X.IsPlanarIn (closedBall 0 1) val := by
    refine ⟨hvals, D.val_injective, fun x ↦ (D.bijective_differential_val x).1,
      D.isOrientationPreserving_val, D.range_val, hgraph, fun e t ht ↦ ?_, fun p q δ hp hq hδ ↦ ?_⟩
    · obtain rfl := hedge e
      exact ⟨w t, hw0 t ht, (hvband t ht).2.trans
        (congrArg (fun x ↦ w t • planeFraming x) (hvel t ht).symm)⟩
    obtain rfl : p = q := by
      rcases hp with ⟨a, -, -⟩ | ⟨a, ⟨_, rfl⟩, ha⟩
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) a
      rcases hq with ⟨b, -, -⟩ | ⟨b, ⟨_, rfl⟩, hb⟩
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) b
      exact Subtype.ext (ha.symm.trans hb)
    -- straight lines in the lower half contract the loop
    set w : unitInterval × unitInterval → E3 :=
      fun s ↦ (1 - (s.1 : ℝ)) • val (δ s.2).1 + (s.1 : ℝ) • val p.1
    have hw : ∀ s, w s ∈ D.carrier ∧ w s 2 ≤ 0 := fun s ↦ by
      refine ⟨(convex_closedBall (0 : E3) 1) (D.val_mem _) (D.val_mem _)
        (by linarith [s.1.2.2]) s.1.2.1 (by ring), ?_⟩
      have hp2 : val p.1 2 ≤ 0 := by simpa using hδ 0
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith [s.1.2.2]) (hδ _))
        (mul_nonpos_of_nonneg_of_nonpos s.1.2.1 hp2)
    have hwc : Continuous w :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (D.continuous_val.comp
          (continuous_subtype_val.comp (δ.continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    have hout : ∀ s, D.retract (w s) ∉ X.graph.image := fun s hs ↦ by
      have := (hgraph _ hs).2
      rw [show val (D.retract (w s)) = w s from D.val_retract (hw s).1] at this
      linarith [(hw s).2]
    have hH : δ.Homotopic (Path.refl p) := ⟨
      { toFun := fun s ↦ ⟨D.retract (w s), hout s⟩
        continuous_toFun := (D.contMDiffOn_retract.continuousOn.comp_continuous hwc
          fun s ↦ (hw s).1).subtype_mk _
        map_zero_left := fun t ↦ Subtype.ext (D.val_injective
          ((D.val_retract (hw _).1).trans (by simp [w, val])))
        map_one_left := fun t ↦ Subtype.ext (D.val_injective
          ((D.val_retract (hw _).1).trans (by simp [w, val])))
        prop' := fun s t ht ↦ by
          refine Subtype.ext (D.val_injective ((D.val_retract (hw _).1).trans ?_))
          rcases ht with rfl | rfl <;> simp [w, val, ← add_smul] }⟩
    have h0 := RelativeCohomologyOne.pathValue_trans (Path.refl p) (Path.refl p) hp hp hp X.omega
    rw [Path.refl_trans_refl] at h0
    rw [RelativeCohomologyOne.pathValue_eq_toHomologyHom δ hp,
      loopCycleClass_homotopic (q := Path.refl p) hH]
    refine (RelativeCohomologyOne.pathValue_eq_toHomologyHom (Path.refl p) hp X.omega).symm.trans ?_
    simpa using h0
  refine ⟨X, val, (0 : Fin 1), ⟨rfl, rfl, rfl, rfl, rfl, val, hplanar, BallArc.val_outFace,
      (0 : Fin 1), ?_, ?_⟩, hplanar, BallArc.val_outFace, BallArc.val_collar, hedge, rfl, himage,
    fun t ht ↦ ⟨(hvband t ht).1, hvel t ht, (hvband t ht).2⟩⟩
  · exact (hvband 0 (left_mem_Icc.2 zero_le_one)).1.trans (h0.trans BallArc.point_zero)
  · exact (hvband 1 (right_mem_Icc.2 zero_le_one)).1.trans (h1.trans BallArc.point_one)

end Canon.BallArc

end
