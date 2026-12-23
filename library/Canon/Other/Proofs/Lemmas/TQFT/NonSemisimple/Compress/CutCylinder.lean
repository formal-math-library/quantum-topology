import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.BandCobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.CutSurface
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.Level
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Split

/-!
# The surgered identity cylinder is split along the cut surface

In the identity cylinder surgered along a band, with the new core coloured, the middle level is the
surface cut along the band and capped. It carries the decorations of the cut surface, and below it
every point is joined to the incoming boundary, so the cylinder splits there.

## Main results

* `Canon.DecoratedSurface.BandSurgery.isSplit_cylinder`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon

open Link (tubeCover)
open SegmentMeridian

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane and the line as space, the line first, scaled, and the plane mirrored. -/
private def turnedFrame (a : ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[a * x 2, x 0, -x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add, add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

private theorem turnedFrame_apply (a : ℝ) (x : E3) : turnedFrame a x = !₂[a * x 2, x 0, -x 1] := rfl

private theorem det_turnedFrame (a : ℝ) : LinearMap.det (turnedFrame a).toLinearMap = -a := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, turnedFrame_apply]

/-- A disc which is the mirrored meridian disc of a positively oriented tube, read in a surface
through which a function increases along `a` times the core, is positive exactly when `a` is
negative. -/
private theorem preservesOrientationAt_meridianDisc_iff {F : ClosedOrientedManifold 2} {W : Type}
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel 2) ∞ W] {o : ManifoldOrientation (collarModel 2) W} {f : W → ℝ}
    {g : F.carrier → W} {d : E2 → F.carrier} {Θ : E3 → W} {φ a : ℝ}
    (hΘ : PreservesOrientationAt (standardOrientation 3) o Θ !₂[φ, 0, 0])
    (hΘd : MDifferentiableAt (𝓡 3) (collarModel 2) Θ !₂[φ, 0, 0])
    (hd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ d 0)
    (hg : MDifferentiableAt (𝓡 2) (collarModel 2) g (d 0))
    (hgd : ∀ p, g (d p) = Θ !₂[φ, p 0, -p 1])
    (hf : MDifferentiableAt (collarModel 2) 𝓘(ℝ, ℝ) f (g (d 0)))
    (hfd : HasDerivAt (fun θ => f (Θ !₂[θ, 0, 0])) a φ) (ha : a ≠ 0)
    (hout : ∀ v, 0 < differential (collarModel 2) 𝓘(ℝ, ℝ) f (g (d 0)) v →
      PreservesOrientation
        ((differential (𝓡 2) (collarModel 2) g (d 0)).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
        (prodOrientation (F.orientation.orient (d 0)) realOrientation) (o.orient (g (d 0)))) :
    PreservesOrientationAt (standardOrientation 2) F.orientation d 0 ↔ a < 0 := by
  set v₀ : E3 := !₂[φ, 0, 0]
  have hgd0 : g (d 0) = Θ v₀ := by simpa [v₀] using hgd 0
  set D : E3 →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    differential (𝓡 3) (collarModel 2) Θ v₀
  let J : E2 →L[ℝ] E3 := (turnedFrame a).comp (planeLine.comp (ContinuousLinearMap.inl ℝ E2 ℝ))
  have hJ : ∀ p : E2, J p = !₂[0, p 0, -p 1] := fun p => by
    simp [J, turnedFrame_apply, planeLine_apply]
  have hgdd : ∀ p : E2, differential (𝓡 2) (collarModel 2) g (d 0)
      (differential (𝓡 2) (𝓡 2) d 0 p) = D (J p) := fun p => by
    have hi : HasMFDerivAt (𝓡 2) (𝓡 3) (fun q : E2 => v₀ + J q) 0 J :=
      (J.hasFDerivAt.const_add v₀).hasMFDerivAt
    have h0 : v₀ + J 0 = v₀ := by rw [map_zero, add_zero]
    have h1 : HasMFDerivAt (𝓡 2) (collarModel 2) (Θ ∘ fun q : E2 => v₀ + J q) 0 (D.comp J) :=
      HasMFDerivAt.comp 0 (by rw [h0]; exact hΘd.hasMFDerivAt) hi
    have h2 : g ∘ d = Θ ∘ fun q : E2 => v₀ + J q := funext fun q => by
      refine (hgd q).trans (congrArg Θ ?_)
      show _ = v₀ + J q
      rw [hJ]
      ext i
      fin_cases i <;> simp [v₀]
    exact (DFunLike.congr_fun (differential_comp hg (hd.mdifferentiableAt (by simp))) p).symm.trans
      (by rw [show differential (𝓡 2) (collarModel 2) (g ∘ d) 0 = _ from h2 ▸ h1.mfderiv]; rfl)
  have hline : differential (collarModel 2) 𝓘(ℝ, ℝ) f (g (d 0))
      (D (EuclideanSpace.single 0 1)) = a := by
    have hi : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun θ : ℝ => v₀ + (θ - φ) • EuclideanSpace.single 0 1) φ
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1 : E3)) :=
      (((((hasDerivAt_id φ).sub_const φ).smul_const (EuclideanSpace.single 0 1 : E3)).const_add
        v₀).hasFDerivAt.congr_fderiv
        (by rw [one_smul]; rfl)).hasMFDerivAt
    have h0 : v₀ + (φ - φ) • EuclideanSpace.single 0 1 = v₀ := by simp
    have h1 := HasMFDerivAt.comp φ (f := fun θ : ℝ => v₀ + (θ - φ) • EuclideanSpace.single 0 1)
      (g := Θ) (by rw [h0]; exact hΘd.hasMFDerivAt) hi
    have h2 := HasMFDerivAt.comp φ (g := f)
      (by rw [comp_apply, h0, ← hgd0]; exact hf.hasMFDerivAt) h1
    have h3 : (f ∘ Θ ∘ fun θ : ℝ => v₀ + (θ - φ) • EuclideanSpace.single 0 1) =
        fun θ => f (Θ !₂[θ, 0, 0]) := funext fun θ => congrArg (fun x => f (Θ x)) (by
      ext i; fin_cases i <;> simp [v₀])
    rw [show (f ∘ Θ ∘ fun θ : ℝ => v₀ + (θ - φ) • EuclideanSpace.single 0 1) = _ from h3] at h2
    have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h2 hfd.hasFDerivAt.hasMFDerivAt) (1 : ℝ)
    refine Eq.trans ?_ (h4.trans (one_smul ℝ a))
    show _ = differential (collarModel 2) 𝓘(ℝ, ℝ) f _ (D ((1 : ℝ) • EuclideanSpace.single 0 1))
    rw [one_smul]
  set v := a • D (EuclideanSpace.single 0 1)
  have hv : (0 : ℝ) < differential (collarModel 2) 𝓘(ℝ, ℝ) f (g (d 0)) v := by
    rw [map_smul, hline]
    exact mul_self_pos.2 ha
  have hcomp : ((differential (𝓡 2) (collarModel 2) g (d 0)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap ∘ₗ
      ((differential (𝓡 2) (𝓡 2) d 0).toLinearMap.prodMap LinearMap.id) =
      (D.toLinearMap ∘ₗ (turnedFrame a).toLinearMap) ∘ₗ planeLine.toLinearMap := by
    refine LinearMap.ext fun q => ?_
    show differential (𝓡 2) (collarModel 2) g (d 0) (differential (𝓡 2) (𝓡 2) d 0 q.1) + q.2 • v =
      D (turnedFrame a (planeLine q))
    rw [hgdd, show q.2 • v = D (q.2 • a • EuclideanSpace.single 0 1) by
      rw [map_smul, map_smul], ← map_add]
    refine congrArg D ?_
    rw [hJ, turnedFrame_apply, planeLine_apply]
    ext i
    fin_cases i <;> simp [mul_comm]
  have hpl : PreservesOrientation planeLine.toLinearMap
      (prodOrientation (euclideanOrientation 2) realOrientation) (euclideanOrientation 3) :=
    Skein.preservesOrientation_plane_line one_pos _ fun p t => by simp [planeLine_apply]
  have hD : PreservesOrientation D.toLinearMap (euclideanOrientation 3) (o.orient (g (d 0))) :=
    hgd0 ▸ hΘ
  constructor
  · intro hpos
    have hpos' : PreservesOrientation (differential (𝓡 2) (𝓡 2) d 0).toLinearMap
        (euclideanOrientation 2) (F.orientation.orient (d 0)) := hpos
    have h1 := (hpos'.prodMap (preservesOrientation_id realOrientation)).comp (hout v hv)
    rw [hcomp] at h1
    have h2 := hD.of_comp_left (hpl.of_comp_right h1)
    rw [preservesOrientation_self_iff_det_pos, det_turnedFrame] at h2
    linarith
  · intro hneg
    refine (preservesOrientationAt_or_neg (bijective_differential hd (by simp))).resolve_right
      fun h => ?_
    have h' : PreservesOrientation (differential (𝓡 2) (𝓡 2) d 0).toLinearMap
        (-euclideanOrientation 2) (F.orientation.orient (d 0)) :=
      preservesOrientationAt_neg_left_iff.2 h
    have h1 := (h'.prodMap (preservesOrientation_id realOrientation)).comp (hout v hv)
    rw [hcomp, prodOrientation_neg_left] at h1
    have h3 : PreservesOrientation (turnedFrame a).toLinearMap (euclideanOrientation 3)
        (euclideanOrientation 3) :=
      (preservesOrientation_self_iff_det_pos _ _).2 (by rw [det_turnedFrame]; linarith)
    exact h1.not_neg (preservesOrientation_neg_iff.2 (hpl.comp (h3.comp hD)))

namespace DecoratedSurface.BandSurgery

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} (B : S.BandSurgery)
  {γ : SimpleClosedCurve (𝓡 2) S.surface.carrier} {c : γ.CutAndCap} {U : UnrolledWeightModule r}

private theorem circle_eq_of_im_eq_zero {z : Circle} (h : (z : ℂ).im = 0) :
    z = 1 ∨ z = Circle.exp π := by
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    have := Circle.normSq_coe z
    rwa [Complex.normSq_apply] at this
  rw [h, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.1 hn with hre | hre
  · exact .inl (Subtype.ext (Complex.ext (by simp [hre]) (by simp [h])))
  · refine .inr (Subtype.ext (Complex.ext ?_ ?_)) <;> simp [Circle.coe_exp, hre, h]

/-- The surgered identity cylinder is split along the cut surface by the height, with the cut and
capped surface as its zero level. -/
theorem isSplit_cylinder (hc : c.band = B.band) (h : S.IsBandCut c U)
    (L : Submodule ℝ (RealFirstCohomology c.surface.carrier))
    (hL : IsLagrangian c.surface.cupForm L)
    (hU : UnrolledWeightModule.weightDegree
      (-RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop)) U) :
    (B.cylinder U hU).IsSplit (h.cutSurface L hL) B.height (B.cutMap c) := by
  classical
  set f := B.height with hfdef
  set g := B.cutMap c with hgdef
  have hf : ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ f := B.contMDiff_height
  have hg : ContMDiff (𝓡 2) (collarModel 2) ∞ g := contMDiff_cutMap hc
  have hrange : range g = f ⁻¹' {0} := range_cutMap hc
  have hout : ∀ y v, 0 < differential (collarModel 2) 𝓘(ℝ, ℝ) f (g y) v →
      PreservesOrientation
        ((differential (𝓡 2) (collarModel 2) g y).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
        (prodOrientation (c.surface.orientation.orient y) realOrientation)
        (B.manifold.orientation.orient (g y)) :=
    fun y v => preservesOrientation_cutMap hc y (v := v)
  have hin : ∀ x, f (B.manifold.inFace x) < 0 := fun x => by
    rw [hfdef, B.height_inFace]; norm_num
  have hout' : ∀ x, 0 < f (B.manifold.outFace x) := fun x => by
    rw [hfdef, B.height_outFace]; norm_num
  have hcore : ∀ z : Circle, f (B.newTube 0 (z, 0)) = ((B.sign : ℤ) : ℝ) * (z : ℂ).im :=
    B.height_newTube_core
  have hnonpos : ∀ p ∈ B.exterior, f (B.glue p) ≤ 0 ↔ (p.2 : ℝ) ≤ 1 / 2 :=
    fun p => B.height_glue_nonpos_iff
  have hgf : ∀ x ∉ γ.range, g (c.toFun x) = B.glue (x, middleTime 0) :=
    fun x hx => cutMap_toFun hc hx
  have hg₁ : ∀ v, g (c.disc₁ v) = B.newTube 0 (1, Complex.orthonormalBasisOneI.repr.symm v) :=
    cutMap_disc₁ hc
  have hg₂ : ∀ v, g (c.disc₂ v) =
      B.newTube 0 (Circle.exp π, Complex.orthonormalBasisOneI.repr.symm v) := cutMap_disc₂ hc
  set X := B.cylinder U hU
  set T := h.cutSurface L hL
  have hdc : ∀ q : Circle × ℂ, discConj q = (q.1, Complex.conjCLE q.2) := fun _ => rfl
  have htube := B.isFramedLinkTubes_coreTube.tube 0
  have hmid : ((middleTime 0 : Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := by simp [coe_middleTime]
  have hcoreC : ∀ z, B.newTube 0 (z, 0) ∈ coreCircle B.coreTube := fun z => by
    rw [B.coreCircle_coreTube]; exact ⟨z, rfl⟩
  have hsign : ((B.sign : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 B.sign.ne_zero
  have hext : ∀ x ∈ γ.rangeᶜ, (x, middleTime 0) ∈ B.exterior := fun x hx hm => by
    obtain ⟨t, ht⟩ := B.mem_coreCircle_tube.1 hm
    exact hx ⟨t, ((congrArg Prod.fst ht).trans ((congrFun hc _).symm.trans (c.band_core t))).symm⟩
  have hgT : ∀ i, g (T.point (Fin.castAdd 2 i)).proj = B.glue ((S.point i).proj, middleTime 0) :=
    fun i => by
      show g (h.point _).proj = _
      rw [h.point_castAdd]
      exact hgf _ (h.point_mem_compl i)
  -- the graph on the level
  have himg : X.graph.image ∩ f ⁻¹' {0} = g '' T.points := by
    apply subset_antisymm
    · rintro x ⟨hx, hx0⟩
      rcases B.mem_image_cylinder.1 hx with ⟨z, rfl⟩ | ⟨p, hp, rfl⟩
      · have e : B.coreTube (z, 0) = B.newTube 0 (z, 0) :=
          congrArg (B.newTube 0) (Prod.ext rfl (map_zero Complex.conjCLE))
        change f (B.coreTube (z, 0)) = 0 at hx0
        rw [e, hcore] at hx0
        rcases circle_eq_of_im_eq_zero ((mul_eq_zero.1 hx0).resolve_left hsign) with rfl | rfl
        · refine ⟨c.disc₁ 0, h.proj_point_range.ge (.inr (.inl rfl)), ?_⟩
          rw [hg₁, map_zero]
          exact e.symm
        · refine ⟨c.disc₂ 0, h.proj_point_range.ge (.inr (.inr rfl)), ?_⟩
          rw [hg₂, map_zero]
          exact e.symm
      · obtain ⟨i, hi⟩ := S.mem_image_verticalGraph.1 hp
        refine ⟨_, ⟨Fin.castAdd 2 i, rfl⟩, (hgT i).trans (congrArg B.glue (Prod.ext hi
          (Subtype.ext ?_)))⟩
        rw [hmid, ← (B.height_glue_eq_zero_iff (p := p)
          (B.mem_exterior_of_mem_points (S.mem_image_verticalGraph.1 hp))).1 hx0]
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨B.mem_image_cylinder.2 ?_, hrange.le ⟨_, rfl⟩⟩
      induction i using Fin.addCases with
      | left i => exact .inr ⟨_, S.mem_image_verticalGraph.2 ⟨i, rfl⟩, (hgT i).symm⟩
      | right k =>
        refine .inl ?_
        show g (h.point _).proj ∈ _
        rw [h.point_natAdd]
        fin_cases k
        · show g (c.disc₁ 0) ∈ _
          rw [hg₁, map_zero]; exact hcoreC 1
        · show g (c.disc₂ 0) ∈ _
          rw [hg₂, map_zero]; exact hcoreC _
  -- the vertical strands cross upwards or downwards, framed along the level
  have hedge : ∀ (i : Fin S.numPoints) (k : Fin (S.numPoints + 2)) t, t ∈ Icc (0 : ℝ) 1 →
      B.glue (S.strandBand i t).proj = g (T.point k).proj →
        k = Fin.castAdd 2 i ∧ (S.strandBand i t).proj = ((S.point i).proj, middleTime 0) := by
    intro i k t ht heq
    induction k using Fin.addCases with
    | left j =>
      rw [hgT] at heq
      have e := B.injOn_glue (B.strandBand_mem_exterior i t)
        (hext _ (h.point_mem_compl j)) heq
      obtain rfl : i = j := S.injective_point (congrArg Prod.fst e :)
      exact ⟨rfl, e⟩
    | right l =>
      refine absurd ?_ (B.glue_notMem_core (B.strandBand_mem_exterior i t))
      rw [heq]
      show g (h.point _).proj ∈ _
      rw [h.point_natAdd]
      fin_cases l
      · show g (c.disc₁ 0) ∈ _
        rw [hg₁, map_zero]; exact hcoreC 1
      · show g (c.disc₂ 0) ∈ _
        rw [hg₂, map_zero]; exact hcoreC _
  have hloop : ∀ t, (B.manifold.straightCore B.coreTube t).proj =
      B.newTube 0 (Circle.exp (2 * π * t), 0) := fun t =>
    congrArg (B.newTube 0) (Prod.ext rfl (map_zero Complex.conjCLE))
  refine ⟨hf, hg, injective_cutMap hc, injective_differential_cutMap hc, hrange,
    differential_height_ne_zero hc, hout, hin, hout', himg, fun k => k.elim0, ?_, ?_, ?_⟩
  · -- crossings
    intro k s t ht hst
    rcases s with l | i
    · -- the new core
      change (B.manifold.straightCore B.coreTube t).proj = _ at hst
      rw [hloop] at hst
      induction k using Fin.addCases with
      | left j =>
        rw [hgT] at hst
        exact absurd (hst ▸ hcoreC _) (B.glue_notMem_core (hext _ (h.point_mem_compl j)))
      | right m =>
        -- the two centres together: an angle, a cap and a sign
        obtain ⟨φ, d, hdl, hφ, hgdisc, hk⟩ : ∃ (φ : ℝ) (d : E2 → c.surface.carrier),
            IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Real.sin φ = 0 ∧
            (∀ v, g (d v) =
              B.newTube 0 (Circle.exp φ, Complex.orthonormalBasisOneI.repr.symm v)) ∧
            T.point (Fin.natAdd _ m) = capPoint c d ∧ T.sign (Fin.natAdd _ m) = capSign c d := by
          fin_cases m
          · exact ⟨0, c.disc₁, c.isLocalDiffeomorph_disc₁, Real.sin_zero,
              fun v => by rw [hg₁, Circle.exp_zero], h.point_natAdd 0,
              Fin.addCases_right (motive := fun _ => Bool) (left := S.sign) (0 : Fin 2)⟩
          · exact ⟨π, c.disc₂, c.isLocalDiffeomorph_disc₂, Real.sin_pi, hg₂,
              h.point_natAdd 1, Fin.addCases_right (motive := fun _ => Bool)
                (left := S.sign) (1 : Fin 2)⟩
        obtain ⟨hpt, hsgn⟩ := hk
        rw [hpt] at hst
        change B.newTube 0 (Circle.exp (2 * π * t), 0) = g (d 0) at hst
        rw [hgdisc, map_zero] at hst
        have hexp : Circle.exp (2 * π * t) = Circle.exp φ := congrArg Prod.fst
          ((B.isSurgery.gluing.newTube_isOpenEmbedding 0).injective hst)
        set a : ℝ := ((B.sign : ℤ) : ℝ) * Real.cos φ
        have hcos : Real.cos φ ≠ 0 := fun h0 => by
          have := Real.sin_sq_add_cos_sq φ
          rw [hφ, h0] at this
          norm_num at this
        have ha : a ≠ 0 := mul_ne_zero hsign hcos
        have hfθ : ∀ θ : ℝ, f (B.coreTube (solidTorusCoord !₂[θ, 0, 0])) =
            ((B.sign : ℤ) : ℝ) * Real.sin θ := fun θ => by
          have : B.coreTube (solidTorusCoord !₂[θ, 0, 0]) = B.newTube 0 (Circle.exp θ, 0) :=
            congrArg (B.newTube 0) (Prod.ext (by simp [solidTorusCoord, hdc])
              (by simp [solidTorusCoord, hdc, Complex.ext_iff]))
          rw [this, hcore]
          simp [Circle.coe_exp, Complex.exp_im]
        have hfd : HasDerivAt (fun θ => f (B.coreTube (solidTorusCoord !₂[θ, 0, 0]))) a φ := by
          simp only [hfθ]
          exact (Real.hasDerivAt_sin φ).const_mul _
        have hcap : capSign c d = true ↔ a < 0 := by
          simp only [capSign, decide_eq_true_iff]
          refine preservesOrientationAt_meridianDisc_iff (Θ := B.coreTube ∘ solidTorusCoord)
            (htube.preservesOrientationAt_coord _) (htube.mdifferentiableAt_coord _) (hdl 0)
            ((hg _).mdifferentiableAt (by simp)) (fun p => ?_) ((hf _).mdifferentiableAt (by simp))
            hfd ha (hout (d 0))
          rw [hgdisc]
          refine congrArg (B.newTube 0) (Prod.ext (by simp [solidTorusCoord, hdc]) ?_)
          rw [Complex.orthonormalBasisOneI_repr_symm_apply]
          simp [solidTorusCoord, hdc, Complex.ext_iff]
        -- the speed of the height along the core
        have hcos' : Real.cos (2 * π * t) = Real.cos φ := by
          simpa [Circle.coe_exp, Complex.exp_re] using congrArg (fun z : Circle => (z : ℂ).re) hexp
        have hvel : (differential (collarModel 2) 𝓘(ℝ, ℝ) f (g (d 0))
            (X.graph.velocity (.inl l) t) : ℝ) = 2 * π * a := by
          have hcurve : MDifferentiableAt 𝓘(ℝ) (collarModel 2)
              (fun u => (B.manifold.straightCore B.coreTube u).proj) t :=
            ((htube.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)).comp t
              (((CircleSurgery.isLocalDiffeomorph_tubeCover _).mdifferentiableAt (by simp)).comp t
                ((differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ))).mdifferentiableAt)))
          have hd' : HasDerivAt (fun u => f ((B.manifold.straightCore B.coreTube u).proj))
              (((B.sign : ℤ) : ℝ) * (Real.cos (2 * π * t) * (2 * π))) t := by
            have he : (fun u => f ((B.manifold.straightCore B.coreTube u).proj)) =
                fun u => ((B.sign : ℤ) : ℝ) * Real.sin (2 * π * u) := funext fun u => by
              rw [hloop, hcore]
              simp [Circle.coe_exp, Complex.exp_im]
            rw [he]
            exact (((hasDerivAt_id' t).const_mul (2 * π)).sin.const_mul _).congr_deriv (by simp)
          have hpt' : (B.manifold.straightCore B.coreTube t).proj = g (d 0) := by
            rw [hloop, hgdisc, map_zero, hexp]
          have h1 := (mdifferentiableAt_iff_differentiableAt.1
            (((hf _).mdifferentiableAt (by simp)).comp t hcurve :
              MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (f ∘ fun u => _) t)).hasFDerivAt
          have h2 : fderiv ℝ (f ∘ fun u => (B.manifold.straightCore B.coreTube u).proj) t 1 =
              ((B.sign : ℤ) : ℝ) * (Real.cos (2 * π * t) * (2 * π)) :=
            DFunLike.congr_fun (h1.unique hd'.hasFDerivAt) 1 |>.trans (by simp)
          rw [← mfderiv_eq_fderiv, mfderiv_comp t ((hf _).mdifferentiableAt (by simp)) hcurve,
            hcos'] at h2
          refine Eq.trans ?_ (h2.trans (by ring))
          show differential (collarModel 2) 𝓘(ℝ, ℝ) f (g (d 0)) (mfderivWithin 𝓘(ℝ) (collarModel 2)
            (fun u => (B.manifold.straightCore B.coreTube u).proj) univ t (1 : ℝ)) = _
          rw [mfderivWithin_univ, ← hpt']
          rfl
        refine ⟨(Fin.addCases_right (motive := fun _ => UnrolledWeightModule r)
          (left := S.colour) (right := fun _ => U) m).symm, ?_, 1,
          one_pos, ?_⟩
        · rw [hsgn, hpt]
          show 0 < _ * (differential (collarModel 2) 𝓘(ℝ, ℝ) f (g (d 0))
            (X.graph.velocity (.inl l) t) : ℝ)
          rw [hvel]
          by_cases hneg : a < 0
          · rw [if_pos (hcap.2 hneg)]; nlinarith [Real.pi_pos]
          · rw [if_neg (fun h => hneg (hcap.1 h))]
            have : 0 < a := lt_of_le_of_ne (not_lt.1 hneg) ha.symm
            positivity
        · -- the framing
          rw [hpt, hsgn, one_smul]
          show ((B.manifold.straightCore B.coreTube t).2 : E2 × EuclideanSpace ℝ (Fin 1)) =
            differential (𝓡 2) (collarModel 2) g (d 0)
              ((if capSign c d then (1 : ℝ) else -1) • (if capSign c d then (1 : ℝ) else -1) •
                differential (𝓡 2) (𝓡 2) d 0 (EuclideanSpace.single 0 1))
          rw [smul_smul, show ((if capSign c d then (1 : ℝ) else -1) *
            if capSign c d then (1 : ℝ) else -1) = 1 by split_ifs <;> norm_num, one_smul]
          set C := Complex.orthonormalBasisOneI.repr.symm with hC
          let K : E2 → ℝ × ℂ := fun v => (t, Complex.conjCLE (C v))
          have hK : g ∘ d = (B.coreTube ∘ tubeCover) ∘ K := funext fun v => by
            refine (hgdisc v).trans (congrArg (B.newTube 0) (Prod.ext ?_ ?_))
            · exact hexp.symm
            · show C v = Complex.conjCLE (Complex.conjCLE (C v))
              simp
          have hKd : HasFDerivAt K ((0 : E2 →L[ℝ] ℝ).prod
              ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (C : E2 →L[ℝ] ℂ))) 0 :=
            (hasFDerivAt_const t 0).prodMk
              ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (C : E2 →L[ℝ] ℂ)).hasFDerivAt
          have hld : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (collarModel 2) (B.coreTube ∘ tubeCover) (K 0) :=
            ((CircleSurgery.isLocalDiffeomorph_tubeCover _).comp _ _
              (htube.isLocalDiffeomorph _)).mdifferentiableAt (by simp)
          have hL := DFunLike.congr_fun ((congrArg
            (fun F : E2 → B.manifold.carrier => differential (𝓡 2) (collarModel 2) F 0) hK).trans
              (HasMFDerivAt.comp (0 : E2) hld.hasMFDerivAt hKd.hasMFDerivAt).mfderiv)
                (EuclideanSpace.single 0 1)
          rw [differential_comp ((hg _).mdifferentiableAt (by simp))
            ((hdl 0).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply] at hL
          refine Eq.trans ?_ hL.symm
          show mfderiv 𝓘(ℝ, ℝ × ℂ) (collarModel 2) (B.coreTube ∘ tubeCover) (t, 0)
              ((0 : ℝ), (1 : ℂ)) =
            mfderiv 𝓘(ℝ, ℝ × ℂ) (collarModel 2) (B.coreTube ∘ tubeCover) (K 0)
              ((0 : ℝ), Complex.conjCLE (C (EuclideanSpace.single 0 1)))
          rw [show K 0 = (t, (0 : ℂ)) by simp [K], hC,
            Complex.orthonormalBasisOneI_repr_symm_apply]
          simp
    · -- a vertical strand
      change (B.glue (S.strandBand i t).proj) = _ at hst
      obtain ⟨rfl, hp⟩ := hedge i k t ht hst
      refine ⟨(Fin.addCases_left (motive := fun _ => UnrolledWeightModule r) (left := S.colour)
        (right := fun _ => U) i).symm, ?_, 1,
        one_pos, ?_⟩
      · rw [show T.sign (Fin.castAdd 2 i) = S.sign i from
          Fin.addCases_left (motive := fun _ => Bool) (left := S.sign) i]
        have hoff : ∀ u, (S.strandBand i u).proj ∉ range B.tube := fun u ⟨q, hq⟩ =>
          B.range_band (B.tube_mem q).1 (.inl (hq ▸ ⟨i, rfl⟩))
        have he : EqOn (f ∘ fun u => B.glue (S.strandBand i u).proj)
            (fun u => (if S.sign i then 1 - u else u) - 1 / 2) (Icc 0 1) := fun u hu => by
          show f (B.glue _) = _
          rw [show f (B.glue _) = _ from B.height_glue (hoff u), S.strandBand_proj,
            coe_segmentHeight _ hu]
        have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
          (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt
        have hc' : MDifferentiableWithinAt 𝓘(ℝ) (collarModel 2)
            (fun u => B.glue (S.strandBand i u).proj) (Icc (0 : ℝ) 1) t :=
          X.graph.mdifferentiableWithinAt_edge i ht
        have h1 := mfderiv_comp_mfderivWithin t ((hf _).mdifferentiableAt (by simp)) hc' hu
        rw [mfderivWithin_congr he (he ht), mfderivWithin_eq_fderivWithin] at h1
        have h2 := DFunLike.congr_fun h1 (1 : ℝ)
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc one_pos t ht)
          (by cases S.sign i <;> simp; fun_prop)] at h2
        show (0 : ℝ) < _ * differential (collarModel 2) 𝓘(ℝ, ℝ) f
          (g (T.point (Fin.castAdd 2 i)).proj) (X.graph.velocity (.inr i) t)
        have hval : fderiv ℝ (fun u : ℝ => (if S.sign i then 1 - u else u) - 1 / 2) t 1 =
            if S.sign i then -1 else 1 := by
          cases S.sign i <;> simp [fderiv_sub_const]
        have h3 : (differential (collarModel 2) 𝓘(ℝ, ℝ) f (g (T.point (Fin.castAdd 2 i)).proj)
            (X.graph.velocity (.inr i) t) : ℝ) = if S.sign i then -1 else 1 := by
          rw [← hst, ← hval]
          exact h2.symm
        rw [h3]
        cases S.sign i <;> norm_num
      · rw [one_smul, show T.sign (Fin.castAdd 2 i) = S.sign i from
          Fin.addCases_left (motive := fun _ => Bool) (left := S.sign) i,
          show T.point (Fin.castAdd 2 i) = _ from h.point_castAdd i]
        show (differential (collarModel 2) (collarModel 2) B.glue (S.strandBand i t).proj
            (S.strandBand i t).2 : E2 × EuclideanSpace ℝ (Fin 1)) =
          differential (𝓡 2) (collarModel 2) g (c.toFun (S.point i).proj)
            ((if S.sign i then (1 : ℝ) else -1) •
              differential (𝓡 2) (𝓡 2) c.toFun (S.point i).proj (S.point i).2)
        rw [hp, S.strandBand_vector]
        refine Eq.trans ?_ (congrArg (differential (𝓡 2) (collarModel 2) g _)
          ((differential (𝓡 2) (𝓡 2) c.toFun (S.point i).proj).map_smul _ _))
        have hx := h.point_mem_compl i
        have he : g ∘ c.toFun =ᶠ[𝓝 (S.point i).proj] B.glue ∘ fun x => (x, middleTime 0) := by
          filter_upwards [γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hx] with x hx'
          exact hgf x hx'
        have hd := B.isLocalDiffeomorphAt_glue (hext _ hx)
        have hincl : MDifferentiableAt (𝓡 2) (collarModel 2)
            (fun x : S.surface.carrier => (x, middleTime 0)) (S.point i).proj :=
          ((contMDiff_id.prodMk contMDiff_const) _).mdifferentiableAt (n := ∞) (by simp)
        have e := he.mfderiv_eq (I := 𝓡 2) (I' := collarModel 2)
        rw [mfderiv_comp _ ((hg _).mdifferentiableAt (by simp))
            ((IsBandCut.isLocalDiffeomorphAt_toFun hx).mdifferentiableAt (by simp)),
          mfderiv_comp (f := fun x : S.surface.carrier => (x, middleTime 0)) (S.point i).proj
            (hd.mdifferentiableAt (by simp)) hincl, mfderiv_prod_left] at e
        exact (DFunLike.congr_fun e
          ((if S.sign i then (1 : ℝ) else -1) • (S.point i).2)).symm
  · -- the class on the level
    intro j hj z
    show RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map (B.projection U)
        (B.mapsTo_projection U) S.omega) (singularHomologyMap 1 j z) =
      RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map h.cutInv h.mapsTo_cutInv
        S.omega) z
    rw [RelativeCohomologyOne.toHomologyHom_map, RelativeCohomologyOne.toHomologyHom_map,
      ← singularHomologyMap_comp]
    refine congrArg (fun φ => RelativeCohomologyOne.toHomologyHom S.omega
      (singularHomologyMap 1 φ z)) ?_
    refine ContinuousMap.ext fun y => Subtype.ext ?_
    show (B.unglue (j y)).1 = c.invFun y
    have hy := h.notMem_centres y.2
    rw [hj]
    conv_lhs => rw [← c.rightInvOn hy]
    rw [hgf _ (c.mapsTo_invFun hy), B.unglue_glue (hext _ (c.mapsTo_invFun hy))]
  · -- below the level everything is joined to the incoming boundary
    intro x hx hdis
    exfalso
    set N : Set B.manifold.carrier := {p | f p ≤ 0}
    have hNc : IsClosed N := isClosed_le hf.continuous continuous_const
    set K : Fin S.numComponents → Set B.manifold.carrier := fun k =>
      connectedComponentIn N (B.manifold.inFace (S.basePoint k))
    have hKc : IsClosed (⋃ k, K k) := isClosed_iUnion_of_finite fun k => by
      refine isClosed_of_closure_subset ?_
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn (le_of_lt (hin _))))
        (closure_minimal (connectedComponentIn_subset _ _) hNc)
    have hoffK : ∀ p ∈ B.exterior, (p.2 : ℝ) ≤ 1 / 2 → B.glue p ∈ ⋃ k, K k := fun p hp hle => by
      obtain ⟨k, hk⟩ := S.bijective_component.2 (ConnectedComponents.mk p.1)
      set A : Set S.Tube := connectedComponent p.1 ×ˢ {(0 : Icc (0 : ℝ) 1)} ∪
        (fun u => (p.1, u)) '' Iic p.2
      have hA : IsPreconnected A := IsPreconnected.union (p.1, 0)
        ⟨mem_connectedComponent, rfl⟩ ⟨0, p.2.2.1, rfl⟩
        (isPreconnected_connectedComponent.prod isPreconnected_singleton)
        (isPreconnected_Iic.image _ (continuous_const.prodMk continuous_id).continuousOn)
      have hAe : A ⊆ B.exterior := by
        rintro q (⟨-, hq⟩ | ⟨u, hu, rfl⟩)
        · obtain ⟨q, u⟩ := q
          obtain rfl : u = 0 := hq
          exact B.mk_mem_exterior_of_eq (.inl rfl)
        · rintro hm
          obtain ⟨t, ht⟩ := B.mem_coreCircle_tube.1 hm
          have hu' : (u : ℝ) = 1 / 2 := by
            rw [show u = middleTime 0 from congrArg Prod.snd ht, hmid]
          have : u = p.2 := le_antisymm hu (Subtype.coe_le_coe.1 (hu' ▸ hle))
          exact hp (by rw [show p = (p.1, u) from Prod.ext rfl this.symm]; exact hm)
      have hAN : B.glue '' A ⊆ N := by
        rintro _ ⟨q, hq, rfl⟩
        refine (hnonpos q (hAe hq)).2 ?_
        rcases hq with ⟨-, hq⟩ | ⟨u, hu, rfl⟩
        · rw [show q.2 = 0 from hq]; norm_num
        · exact (Subtype.coe_le_coe.2 hu).trans hle
      refine mem_iUnion.2 ⟨k, (hA.image _ fun q hq => (B.isLocalDiffeomorphAt_glue
        (hAe hq)).contMDiffAt.continuousAt.continuousWithinAt).subset_connectedComponentIn ?_ hAN
          ⟨p, Or.inr ⟨p.2, le_refl p.2, rfl⟩, rfl⟩⟩
      exact ⟨(S.basePoint k, 0), Or.inl ⟨ConnectedComponents.coe_eq_coe'.1 hk, rfl⟩,
        B.glue_inFace _⟩
    have hsub : N ⊆ ⋃ k, K k := by
      intro y hy
      by_cases hyc : y ∈ coreCircle B.coreTube
      · rw [B.coreCircle_coreTube] at hyc
        obtain ⟨z, rfl⟩ := hyc
        change f (B.newTube 0 (z, 0)) ≤ 0 at hy
        rw [hcore] at hy
        have hlim : Tendsto (fun ρ : ℝ => B.newTube 0 (z, (ρ : ℂ))) (𝓝[>] 0)
            (𝓝 (B.newTube 0 (z, 0))) := by
          have hcont : Continuous fun ρ : ℝ => B.newTube 0 (z, (ρ : ℂ)) :=
            (B.isSurgery.gluing.newTube_isOpenEmbedding 0).continuous.comp
              (continuous_const.prodMk Complex.continuous_ofReal)
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        refine hKc.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ρ (hρ : 0 < ρ) => ?_)
        have hne : ((ρ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
        have hex := exchangeCircles_snd_ne_zero (p := (z, (ρ : ℂ))) hne
        have e : B.newTube 0 (z, (ρ : ℂ)) = B.glue (B.tube (exchangeCircles (z, (ρ : ℂ)))) := by
          rw [B.isSurgery.gluing.gluing 0 _ _ hex, Prod.mk.eta, exchangeCircles_exchangeCircles hne]
        have ex : exchangeCircles (z, (ρ : ℂ)) = tubeCover (0, (ρ : ℂ) * z) := by
          refine Prod.ext ?_ ?_
          · simp [exchangeCircles, tubeCover, Complex.arg_ofReal_of_nonneg hρ.le]
          · simp [exchangeCircles, tubeCover, abs_of_pos hρ]
        rw [e]
        refine hoffK _ (B.tube_mem_exterior hex) ?_
        rw [ex, B.tube_apply, coe_middleTime]
        have him : ((ρ : ℂ) * (z : ℂ)).im = ρ * (z : ℂ).im := by simp
        have hnp : ((B.sign : ℤ) : ℝ) * ((ρ : ℂ) * (z : ℂ)).im ≤ 0 := by
          rw [him]; nlinarith
        have := (Real.arctan_strictMono.monotone hnp).trans_eq Real.arctan_zero
        have h' : Real.arctan (((B.sign : ℤ) : ℝ) * ((ρ : ℂ) * (z : ℂ)).im) / (2 * π) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg this Real.two_pi_pos.le
        linarith
      · obtain ⟨p, hp, rfl⟩ := B.image_glue.ge hyc
        exact hoffK p hp ((hnonpos p hp).1 hy)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hx)
    refine disjoint_left.1 hdis ?_ ⟨S.basePoint k, rfl⟩
    show B.manifold.inFace (S.basePoint k) ∈ connectedComponentIn N x
    rw [← connectedComponentIn_eq hk]
    exact mem_connectedComponentIn (le_of_lt (hin _))

end DecoratedSurface.BandSurgery

end Canon

end
