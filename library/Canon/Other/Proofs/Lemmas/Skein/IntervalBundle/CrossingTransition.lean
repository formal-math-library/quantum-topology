import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChangeBasic
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels

/-!
# Two windows at one crossing

When a link is a crossing in the coordinates of a window and the branches over the axes in those
of another with the same centre, the change of base coordinates maps half axes into half axes, and,
as both coordinates are positive, the regions that the A-smoothing joins to regions it joins.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

/-- The closed square in which the smoothings differ from the crossing. -/
def coreSquare : Set (ℝ × ℝ) := {z | |z.1| ≤ 3 / 4 ∧ |z.2| ≤ 3 / 4}

/-- The four ways in which the half axes of one window can lie in those of another with the same
sign of the regions joined by the A-smoothing. -/
def IsAxisPair (u v : ℝ × ℝ) : Prop :=
  (u = (1, 0) ∧ v = (0, 1)) ∨ (u = (-1, 0) ∧ v = (0, -1)) ∨
    (u = (0, 1) ∧ v = (1, 0)) ∨ (u = (0, -1) ∧ v = (-1, 0))

/-- An injective continuous function on an interval around zero that vanishes there is increasing
or decreasing, by the sign of its derivative there. -/
lemma strictMonoOn_mul_of_injOn {F : ℝ → ℝ} {c d κ : ℝ} (hc : 0 < c)
    (hF : ContinuousOn F (Icc (-c) c)) (hinj : InjOn F (Icc (-c) c)) (hd : HasDerivAt F d 0)
    (hκd : 0 < κ * d) : StrictMonoOn (fun t => κ * F t) (Icc (-c) c) := by
  have hκ : κ ≠ 0 := left_ne_zero_of_mul hκd.ne'
  refine ((continuousOn_const.mul hF).strictMonoOn_of_injOn_Icc' (by linarith)
    fun a ha b hb e => hinj ha hb (mul_left_cancel₀ hκ e)).resolve_right fun hanti => ?_
  have h := (hd.const_mul κ).tendsto_slope
  have hle : κ * d ≤ 0 := by
    refine le_of_tendsto (h.mono_left (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [Ioo_mem_nhdsGT hc] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hanti ⟨by linarith, hc.le⟩
      ⟨by linarith [ht.1], ht.2.le⟩ ht.1).le) ht.1.le
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

/-- The change between the coordinates of space of two windows. -/
def spaceChange (W U : FibreWindow I o p) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := invFun U.space (W.space q)

variable {W U : FibreWindow I o p} {q : EuclideanSpace ℝ (Fin 3)}

/-- The changed coordinates name the same point. -/
lemma space_spaceChange (h : W.base (planeProj q) ∈ range U.base) :
    U.space (W.spaceChange U q) = W.space q := by
  refine invFun_eq ?_
  have : W.space q ∈ range U.space := by
    rw [U.range_space, mem_preimage, W.proj_space]; exact h
  exact this

/-- The changed base coordinates name the same point of the surface. -/
lemma base_planeProj_spaceChange (h : W.base (planeProj q) ∈ range U.base) :
    U.base (planeProj (W.spaceChange U q)) = W.base (planeProj q) := by
  rw [← U.proj_space, space_spaceChange h, W.proj_space]

/-- The change of coordinates is smooth over the second window. -/
lemma contDiffAt_spaceChange (h : W.base (planeProj q) ∈ range U.base) :
    ContDiffAt ℝ ∞ (W.spaceChange U) q := by
  have := contMDiffAt_invFun U.isPositiveEmbedding.2.1 U.isPositiveEmbedding.1
    (U.isPositiveEmbedding.bijective_mfderiv (W.spaceChange U q))
  rw [space_spaceChange h] at this
  exact contMDiffAt_iff_contDiffAt.1 (this.comp q (W.isPositiveEmbedding.2.1 q))

/-- The change of coordinates keeps the orientation of space. -/
lemma det_fderiv_spaceChange_pos (h : W.base (planeProj q) ∈ range U.base) :
    0 < LinearMap.det (fderiv ℝ (W.spaceChange U) q).toLinearMap := by
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (W.spaceChange U) q :=
    (contDiffAt_spaceChange h).contMDiffAt.mdifferentiableAt (by simp)
  have hev : ∀ᶠ x in 𝓝 q, W.space x ∈ range U.space :=
    W.isPositiveEmbedding.1.continuous.continuousAt.eventually_mem
      (U.isPositiveEmbedding.1.isOpen_range.mem_nhds ⟨_, space_spaceChange h⟩)
  have hcomp : PreservesOrientationAt (standardOrientation 3) o (U.space ∘ W.spaceChange U) q :=
    PreservesOrientationAt.congr (W.isPositiveEmbedding.isOrientationPreserving q)
      (hev.mono fun x hx => invFun_eq hx)
  have hT := PreservesOrientationAt.of_comp_left
    (U.isPositiveEmbedding.isOrientationPreserving (W.spaceChange U q)) hcomp
    (U.isPositiveEmbedding.2.1.mdifferentiableAt (by simp)) hd
  have := (preservesOrientation_self_iff_det_pos _ _).1 hT
  rwa [Skein.Closure.differential_eq_fderiv] at this

variable {L : FramedLink J M} {K : Set (TangentBundle J M)}

/-- The base change maps the axes to the axes, with one sign for the regions of the
A-smoothing. -/
theorem exists_axisChange (hL : Skein.AgreesWith W.space K Skein.crossingModel L)
    (hU : U.IsCrossingWindow L) (h0 : W.base 0 = U.base 0)
    (hsub : W.base '' coreSquare ⊆ range U.base) :
    ∃ (u v : ℝ × ℝ) (f g : ℝ → ℝ), IsAxisPair u v ∧
      ContinuousOn f (Icc (-(3 / 4)) (3 / 4)) ∧ StrictMonoOn f (Icc (-(3 / 4)) (3 / 4)) ∧
      f 0 = 0 ∧
      ContinuousOn g (Icc (-(3 / 4)) (3 / 4)) ∧ StrictMonoOn g (Icc (-(3 / 4)) (3 / 4)) ∧
      g 0 = 0 ∧
      ∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4),
        U.base (f a • u) = W.base (a, 0) ∧ U.base (g a • v) = W.base (0, a) := by
  obtain ⟨h₁, h₂, hc₁, hc₂, hlt, hUL⟩ := hU
  set T := W.spaceChange U
  set b := Skein.bend ((0 : ℝ) ^ 2)
  have hb : 0 < b := Skein.bend_pos (by norm_num)
  let P : ℝ → EuclideanSpace ℝ (Fin 3) := fun a => !₂[a, 0, Skein.bend (a ^ 2)]
  let Q : ℝ → EuclideanSpace ℝ (Fin 3) := fun a => !₂[0, a, 0]
  have hrange : ∀ z : ℝ × ℝ, z ∈ coreSquare → W.base z ∈ range U.base := fun z hz =>
    hsub (mem_image_of_mem _ hz)
  have hsqP : ∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4), planeProj (P a) ∈ coreSquare := fun a ha =>
    ⟨by simpa [planeProj, P] using abs_le.2 ⟨ha.1, ha.2⟩, by simp [planeProj, P]; norm_num⟩
  have hsqQ : ∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4), planeProj (Q a) ∈ coreSquare := fun a ha =>
    ⟨by simp [planeProj, Q]; norm_num, by simpa [planeProj, Q] using abs_le.2 ⟨ha.1, ha.2⟩⟩
  -- points of the crossing go to the branches of the second window
  set A₁ : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 1 = 0 ∧ q 2 = h₁ (q 0)}
  set A₂ : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 0 = 0 ∧ q 2 = h₂ (q 1)}
  have hA₁ : IsClosed A₁ := (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) (hc₁.comp (by fun_prop)))
  have hA₂ : IsClosed A₂ := (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) (hc₂.comp (by fun_prop)))
  have hA : A₁ ∩ A₂ = ∅ := by
    ext q
    simp only [A₁, A₂, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
      and_imp]
    intro h1 h1' h0 h2'
    rw [h0] at h1'; rw [h1] at h2'
    linarith
  have hmem : ∀ q ∈ Skein.crossingModel ∩ Skein.modelBox, W.base (planeProj q) ∈ range U.base →
      T q ∈ A₁ ∪ A₂ := fun q hq hr => by
    have hy : W.space q ∈ L.image := by
      rw [Skein.image_of_agreesWith hL]; exact .inr ⟨q, hq, rfl⟩
    obtain ⟨q', hq', e⟩ := hUL.subset ⟨hy, by rw [mem_preimage, W.proj_space]; exact hr⟩
    rw [← space_spaceChange hr] at e
    rwa [U.isPositiveEmbedding.1.injective e] at hq'
  have hbox : ∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4),
      P a ∈ Skein.crossingModel ∩ Skein.modelBox ∧ Q a ∈ Skein.crossingModel ∩ Skein.modelBox := by
    intro a ha
    have hab := abs_le.2 ⟨ha.1, ha.2⟩
    have hbd : |Skein.bend (a ^ 2)| ≤ 1 / 4 := by
      rw [abs_of_nonneg (Skein.bend_nonneg _)]; linarith [Skein.bend_le (a ^ 2)]
    refine ⟨⟨.inl ⟨by simp [P], by simp [P]⟩, fun i => ?_⟩,
      .inr ⟨by simp [Q], by simp [Q]⟩, fun i => ?_⟩ <;> fin_cases i <;> simp [P, Q] <;> linarith
  have hbranch : ∀ R : ℝ → EuclideanSpace ℝ (Fin 3), Continuous R →
      (∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4), R a ∈ Skein.crossingModel ∩ Skein.modelBox ∧
        planeProj (R a) ∈ coreSquare) →
      (∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4), T (R a) ∈ A₁) ∨
        ∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4), T (R a) ∈ A₂ := by
    intro R hR hRm
    have hcont : ContinuousOn (fun a => T (R a)) (Icc (-(3 / 4) : ℝ) (3 / 4)) := fun a ha =>
      ((contDiffAt_spaceChange (hrange _ (hRm a ha).2)).continuousAt.comp
        hR.continuousAt).continuousWithinAt
    have := isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_Icc.image _ hcont) A₁ A₂
      hA₁ hA₂ (image_subset_iff.2 fun a ha => hmem _ (hRm a ha).1 (hrange _ (hRm a ha).2))
      (by rw [hA, inter_empty])
    exact this.imp (fun h a ha => h (mem_image_of_mem _ ha)) fun h a ha => h (mem_image_of_mem _ ha)
  have hPcont : Continuous P := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> [fun_prop; fun_prop; exact Skein.continuous_bend.comp (by fun_prop)]
  have hPb := hbranch P hPcont fun a ha => ⟨(hbox a ha).1, hsqP a ha⟩
  have hQb := hbranch Q (by fun_prop) fun a ha => ⟨(hbox a ha).2, hsqQ a ha⟩
  -- the derivative at the centre of the upper branch
  have h00 : (0 : ℝ) ∈ Icc (-(3 / 4) : ℝ) (3 / 4) := by norm_num
  have hP0 : W.base (planeProj (P 0)) ∈ range U.base := hrange _ (hsqP 0 h00)
  set D := fderiv ℝ T (P 0) with hD
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k => EuclideanSpace.single k 1
  have hline : ∀ k, HasDerivAt (fun t : ℝ => T (P 0 + t • e k)) (D (e k)) 0 := fun k => by
    have hl : HasDerivAt (fun t : ℝ => P 0 + t • e k) (e k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e k)).const_add (P 0)
    have hT : HasFDerivAt T D (P 0 + (0 : ℝ) • e k) := by
      simpa using ((contDiffAt_spaceChange hP0).differentiableAt (by simp)).hasFDerivAt
    exact hT.comp_hasDerivAt 0 hl
  have hcoord : ∀ k i, HasDerivAt (fun t : ℝ => T (P 0 + t • e k) i) (D (e k) i) 0 := fun k i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (hline k)
  have hproj : ∀ q q', W.base (planeProj q) ∈ range U.base → planeProj q = planeProj q' →
      planeProj (T q) = planeProj (T q') := fun q q' hr hqq =>
    U.isSurfaceWindow.2.1 ((base_planeProj_spaceChange hr).trans
      ((congrArg W.base hqq).trans (base_planeProj_spaceChange (hqq ▸ hr)).symm))
  have hfibre : ∀ z : ℝ, T !₂[0, 0, z] 0 = 0 ∧ T !₂[0, 0, z] 1 = 0 := fun z => by
    have hr : W.base (planeProj !₂[0, 0, z]) ∈ range U.base :=
      hrange _ ⟨by simp [planeProj]; norm_num, by simp [planeProj]; norm_num⟩
    have := base_planeProj_spaceChange hr
    rw [show planeProj !₂[0, 0, z] = (0 : ℝ × ℝ) by simp [planeProj, Prod.mk_zero_zero], h0] at this
    simpa [planeProj, Prod.ext_iff] using U.isSurfaceWindow.2.1 this
  have heq0 : ∀ t : ℝ, P 0 + t • e 2 = !₂[0, 0, b + t] := fun t => by
    ext i; fin_cases i <;> simp [P, e, b]
  have hD2 : D (e 2) 0 = 0 ∧ D (e 2) 1 = 0 := by
    constructor <;> refine HasDerivAt.unique (hcoord 2 _) ?_ <;>
      simp only [heq0, hfibre] <;> exact hasDerivAt_const _ _
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Icc (-(3 / 4) : ℝ) (3 / 4) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have hPline : ∀ᶠ t in 𝓝 (0 : ℝ), planeProj (T (P 0 + t • e 0)) = planeProj (T (P t)) ∧
      planeProj (T (P 0 + t • e 1)) = planeProj (T (Q t)) := hnear.mono fun t ht => by
    refine ⟨(hproj _ _ (hrange _ (hsqP t ht)) ?_).symm, (hproj _ _ (hrange _ (hsqQ t ht)) ?_).symm⟩
    all_goals simp [planeProj, P, Q, e]
  have hcol : ∀ (k : Fin 3) (R : ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin 3), i = 0 ∨ i = 1 →
      (∀ᶠ t in 𝓝 (0 : ℝ), planeProj (T (P 0 + t • e k)) = planeProj (T (R t))) →
      HasDerivAt (fun t => T (R t) i) (D (e k) i) 0 := by
    intro k R i hi hev
    refine (hcoord k i).congr_of_eventuallyEq (hev.mono fun t ht => ?_)
    simp only [planeProj, Prod.ext_iff] at ht
    rcases hi with rfl | rfl
    exacts [ht.1.symm, ht.2.symm]
  have hP' := fun i hi => hcol 0 P i hi (hPline.mono fun t ht => ht.1)
  have hQ' := fun i hi => hcol 1 Q i hi (hPline.mono fun t ht => ht.2)
  have hconst : ∀ {R : ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin 3} {d : ℝ},
      (∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4), T (R a) i = 0) →
      HasDerivAt (fun t => T (R t) i) d 0 → d = 0 := fun hz hd =>
    hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hnear.mono hz))
  have hdet : 0 < D (e 2) 2 * (D (e 0) 0 * D (e 1) 1 - D (e 1) 0 * D (e 0) 1) := by
    have := det_fderiv_spaceChange_pos hP0
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three] at this
    simp [LinearMap.toMatrix_apply] at this
    have e0 : ∀ k i, (fderiv ℝ (W.spaceChange U) (P 0)) (EuclideanSpace.single k 1) i =
      D (e k) i := fun k i => rfl
    simp only [e0, hD2] at this
    nlinarith
  -- the fibre over the centre
  let φ : ℝ → ℝ := fun z => T !₂[0, 0, z] 2
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun z =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt).comp
      ((contDiffAt_spaceChange (hrange _ ⟨by simp [planeProj]; norm_num,
        by simp [planeProj]; norm_num⟩)).continuousAt.comp (by fun_prop))
  have hφi : Injective φ := fun z z' hz => by
    have hr : ∀ z, W.base (planeProj !₂[0, 0, z]) ∈ range U.base := fun z =>
      hrange _ ⟨by simp [planeProj]; norm_num, by simp [planeProj]; norm_num⟩
    have : T !₂[0, 0, z] = T !₂[0, 0, z'] := by
      ext i; fin_cases i
      exacts [(hfibre z).1.trans (hfibre z').1.symm, (hfibre z).2.trans (hfibre z').2.symm, hz]
    have h' : W.space !₂[0, 0, z] = W.space !₂[0, 0, z'] := by
      rw [← space_spaceChange (hr z), ← space_spaceChange (hr z')]; exact congrArg U.space this
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
      (W.isPositiveEmbedding.1.injective h')
  have hγ : ∀ κ : ℝ, κ ≠ 0 → 0 < κ * (φ b - φ 0) → 0 ≤ κ * D (e 2) 2 := by
    intro κ hκ hk
    have hmono : StrictMono fun z => κ * φ z := by
      refine ((continuous_const.mul hφc).strictMono_of_inj fun z z' h =>
        hφi (mul_left_cancel₀ hκ h)).resolve_right fun hanti => ?_
      have : κ * φ b < κ * φ 0 := hanti hb
      linarith
    have hd : HasDerivAt (fun t => κ * φ (b + t)) (κ * D (e 2) 2) 0 := by
      have := (hcoord 2 2).const_mul κ
      simpa only [heq0] using this
    refine ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [slope_def_field, sub_zero, add_zero]
    exact div_nonneg (sub_nonneg.2 (hmono.monotone (by linarith))) ht.le
  have hPQ0 : P 0 = !₂[0, 0, b] ∧ Q 0 = !₂[0, 0, 0] := by simp [P, Q, b]
  have hval₁ : ∀ {z : ℝ}, T !₂[0, 0, z] ∈ A₁ → φ z = h₁ 0 := fun {z} h => by
    have := h.2; rw [(hfibre z).1] at this; exact this
  have hval₂ : ∀ {z : ℝ}, T !₂[0, 0, z] ∈ A₂ → φ z = h₂ 0 := fun {z} h => by
    have := h.2; rw [(hfibre z).2] at this; exact this
  -- the axes of the result
  have hcomp : ∀ (R : ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (z : ℝ → ℝ × ℝ)
      (u : ℝ × ℝ) (d κ : ℝ), Continuous R →
      (∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4), planeProj (R a) = z a ∧ z a ∈ coreSquare) →
      InjOn z (Icc (-(3 / 4)) (3 / 4)) → z 0 = 0 → u ≠ 0 →
      (∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4), planeProj (T (R a)) = (κ * T (R a) i) • u) →
      HasDerivAt (fun t => T (R t) i) d 0 → 0 < κ * d →
      ∃ f : ℝ → ℝ, ContinuousOn f (Icc (-(3 / 4)) (3 / 4)) ∧
        StrictMonoOn f (Icc (-(3 / 4)) (3 / 4)) ∧ f 0 = 0 ∧
        ∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4), U.base (f a • u) = W.base (z a) := by
    intro R i z u d κ hR hz hzi hz0 hu hax hd hκd
    have hr : ∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4), W.base (planeProj (R a)) ∈ range U.base :=
      fun a ha => hrange _ ((hz a ha).1 ▸ (hz a ha).2)
    have hbase : ∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4), U.base ((κ * T (R a) i) • u) = W.base (z a) :=
      fun a ha => by rw [← hax a ha, base_planeProj_spaceChange (hr a ha), (hz a ha).1]
    have hc : ContinuousOn (fun t => T (R t) i) (Icc (-(3 / 4) : ℝ) (3 / 4)) := fun a ha =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp
        ((contDiffAt_spaceChange (hr a ha)).continuousAt.comp hR.continuousAt)).continuousWithinAt
    have hinj : InjOn (fun t => T (R t) i) (Icc (-(3 / 4) : ℝ) (3 / 4)) := fun a ha a' ha' e =>
      hzi ha ha' (W.isSurfaceWindow.2.1 (by
        rw [← hbase a ha, ← hbase a' ha', show T (R a) i = T (R a') i from e]))
    refine ⟨fun a => κ * T (R a) i, continuousOn_const.mul hc,
      strictMonoOn_mul_of_injOn (by norm_num) hc hinj hd hκd, ?_, hbase⟩
    have h := hbase 0 h00
    rw [hz0, h0] at h
    exact (smul_eq_zero.1 (U.isSurfaceWindow.2.1 h)).resolve_right hu
  have hzP : ∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4),
      planeProj (P a) = (a, 0) ∧ ((a, 0) : ℝ × ℝ) ∈ coreSquare := fun a ha =>
    ⟨by simp [planeProj, P], by simpa [planeProj, P] using hsqP a ha⟩
  have hzQ : ∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4),
      planeProj (Q a) = (0, a) ∧ ((0, a) : ℝ × ℝ) ∈ coreSquare := fun a ha =>
    ⟨by simp [planeProj, Q], by simpa [planeProj, Q] using hsqQ a ha⟩
  have hQcont : Continuous Q := by fun_prop
  have hiP : InjOn (fun a : ℝ => ((a, 0) : ℝ × ℝ)) (Icc (-(3 / 4)) (3 / 4)) :=
    fun a _ a' _ h => congrArg Prod.fst h
  have hiQ : InjOn (fun a : ℝ => ((0, a) : ℝ × ℝ)) (Icc (-(3 / 4)) (3 / 4)) :=
    fun a _ a' _ h => congrArg Prod.snd h
  rcases hPb with hP1 | hP2 <;> rcases hQb with hQ1 | hQ2
  · -- both branches over one axis: the differential would be degenerate
    rw [hconst (fun a ha => (hP1 a ha).1) (hP' 1 (.inr rfl)),
      hconst (fun a ha => (hQ1 a ha).1) (hQ' 1 (.inr rfl))] at hdet
    simp at hdet
  · have h01 := hconst (fun a ha => (hP1 a ha).1) (hP' 1 (.inr rfl))
    have h10 := hconst (fun a ha => (hQ2 a ha).1) (hQ' 0 (.inl rfl))
    rw [h01, h10] at hdet
    have hk := hγ 1 one_ne_zero (by
      rw [hval₁ (hPQ0.1 ▸ hP1 0 h00), hval₂ (hPQ0.2 ▸ hQ2 0 h00), one_mul]; linarith)
    have hprod : 0 < D (e 0) 0 * D (e 1) 1 := by nlinarith
    obtain ⟨κ, hκ, hκ0, hκ1⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ 0 < κ * D (e 0) 0 ∧
        0 < κ * D (e 1) 1 := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with h | h
      exacts [⟨1, .inl rfl, by linarith, by linarith⟩, ⟨-1, .inr rfl, by linarith, by linarith⟩]
    obtain ⟨f, hf1, hf2, hf3, hf4⟩ := hcomp P 0 (fun a => (a, 0)) (κ, 0) _ κ hPcont hzP hiP rfl
      (by rcases hκ with rfl | rfl <;> simp)
      (fun a ha => by
        have h1 := (hP1 a ha).1
        rcases hκ with rfl | rfl <;> simp [planeProj, Prod.smul_mk, h1])
      (hP' 0 (.inl rfl)) hκ0
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hcomp Q 1 (fun a => (0, a)) (0, κ) _ κ hQcont hzQ hiQ rfl
      (by rcases hκ with rfl | rfl <;> simp)
      (fun a ha => by
        have h1 := (hQ2 a ha).1
        rcases hκ with rfl | rfl <;> simp [planeProj, Prod.smul_mk, h1])
      (hQ' 1 (.inr rfl)) hκ1
    refine ⟨(κ, 0), (0, κ), f, g, ?_, hf1, hf2, hf3, hg1, hg2, hg3,
      fun a ha => ⟨hf4 a ha, hg4 a ha⟩⟩
    rcases hκ with rfl | rfl
    exacts [.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩)]
  · have h00' := hconst (fun a ha => (hP2 a ha).1) (hP' 0 (.inl rfl))
    have h11 := hconst (fun a ha => (hQ1 a ha).1) (hQ' 1 (.inr rfl))
    rw [h00', h11] at hdet
    have hk := hγ (-1) (by norm_num) (by
      rw [hval₂ (hPQ0.1 ▸ hP2 0 h00), hval₁ (hPQ0.2 ▸ hQ1 0 h00)]; linarith)
    have hprod : 0 < D (e 0) 1 * D (e 1) 0 := by nlinarith
    obtain ⟨κ, hκ, hκ0, hκ1⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ 0 < κ * D (e 0) 1 ∧
        0 < κ * D (e 1) 0 := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with h | h
      exacts [⟨1, .inl rfl, by linarith, by linarith⟩, ⟨-1, .inr rfl, by linarith, by linarith⟩]
    obtain ⟨f, hf1, hf2, hf3, hf4⟩ := hcomp P 1 (fun a => (a, 0)) (0, κ) _ κ hPcont hzP hiP rfl
      (by rcases hκ with rfl | rfl <;> simp)
      (fun a ha => by
        have h1 := (hP2 a ha).1
        rcases hκ with rfl | rfl <;> simp [planeProj, Prod.smul_mk, h1])
      (hP' 1 (.inr rfl)) hκ0
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hcomp Q 0 (fun a => (0, a)) (κ, 0) _ κ hQcont hzQ hiQ rfl
      (by rcases hκ with rfl | rfl <;> simp)
      (fun a ha => by
        have h1 := (hQ1 a ha).1
        rcases hκ with rfl | rfl <;> simp [planeProj, Prod.smul_mk, h1])
      (hQ' 0 (.inl rfl)) hκ1
    refine ⟨(0, κ), (κ, 0), f, g, ?_, hf1, hf2, hf3, hg1, hg2, hg3,
      fun a ha => ⟨hf4 a ha, hg4 a ha⟩⟩
    rcases hκ with rfl | rfl
    exacts [.inr (.inr (.inl ⟨rfl, rfl⟩)), .inr (.inr (.inr ⟨rfl, rfl⟩))]
  · rw [hconst (fun a ha => (hP2 a ha).1) (hP' 0 (.inl rfl)),
      hconst (fun a ha => (hQ2 a ha).1) (hQ' 0 (.inl rfl))] at hdet
    simp at hdet

end FibreWindow

end Canon
