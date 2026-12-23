import Canon.Other.Proofs.Lemmas.Analysis.CountableAvoidance
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Lift
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.SpaceSpan
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Diffeomorphs
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Separation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Reduction

/-!
# Links in a ball and in the neck

A link in the interior of the ball, or of the neck, lies in an embedded copy of space, as finitely
many curves miss some direction. So in the skein module it is a multiple of the empty link, and
the vectors of such links lie on the line of the vector without link.

## Main results

* `Canon.Neck.linkSpan_ball_le`
* `Canon.Neck.linkSpan_shell_le`
-/

noncomputable section

open Set Function Module Topology
open scoped Manifold ContDiff

namespace Canon

/-- A link in an embedded copy of space is a multiple of the empty link in the skein module. -/
theorem SkeinModule.exists_mk_eq_smul_empty_of_embedding {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {o : ManifoldOrientation I M} (R : Type*) [CommRing R] (A : Rˣ)
    {ι : EuclideanSpace ℝ (Fin 3) → M} (hd : IsLocalDiffeomorph (𝓡 3) I ∞ ι) (hi : Injective ι)
    (L : FramedLink I M) (hL : L.image ⊆ range ι) :
    ∃ t : R, SkeinModule.mk o R A L = t • SkeinModule.mk o R A (FramedLink.emptyLink I M) := by
  have key : ∀ (ι : EuclideanSpace ℝ (Fin 3) → M), IsLocalDiffeomorph (𝓡 3) I ∞ ι → Injective ι →
      IsOrientationPreserving (standardOrientation 3) o ι → L.image ⊆ range ι →
      ∃ t : R, SkeinModule.mk o R A L = t • SkeinModule.mk o R A (FramedLink.emptyLink I M) := by
    intro ι hd hi ho hL
    obtain ⟨K, -, hK⟩ := L.exists_lift_of_injective hi isOpen_univ (fun a _ => hd a)
      (by rwa [image_univ])
    obtain ⟨t, ht⟩ := Skein.PlanarCircle.exists_mk_eq_smul_empty R A K
    refine ⟨t, ?_⟩
    have h := congrArg (SkeinModule.map R A hd.contMDiff hi ho) ht
    rw [map_smul, SkeinModule.map_mk, SkeinModule.map_mk] at h
    rw [SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
      ((FramedLink.support_map K _ _ _).trans hK))] at h
    rw [h]
    refine congrArg (t • ·) (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_support_eq ?_))
    rw [FramedLink.support_map]
    simp [FramedLink.support, FramedLink.emptyLink]
  have hb : ∀ x, Bijective (differential (𝓡 3) I ι x) := fun x =>
    bijective_differential (hd x) (by simp)
  have hall : ∀ {o' : ManifoldOrientation I M}, PreservesOrientationAt
      (standardOrientation 3) o' ι 0 →
      IsOrientationPreserving (standardOrientation 3) o' ι := fun h x =>
    h.of_isPreconnected isPreconnected_univ (fun y _ => (hd y).contMDiffAt.of_le (by simp))
      (fun y _ => hb y) (mem_univ _) (mem_univ x)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o) (hb 0) with h | h
  · exact key ι hd hi (hall h) hL
  let ρ := GenusSum.reflectX
  have hρ : ∀ x, ρ (ρ x) = x := fun x => by
    ext j
    fin_cases j <;> simp [ρ, GenusSum.reflectX_apply]
  let e := (ContinuousLinearEquiv.equivOfInverse ρ ρ hρ hρ).toDiffeomorph
  have hdet : LinearMap.det ρ.toLinearMap = -1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, ρ, GenusSum.reflectX_apply]
  have he : IsOrientationPreserving (standardOrientation 3) (-standardOrientation 3)
      ρ := fun x => by
    refine (preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := standardOrientation 3)
      (bijective_differential (e.isLocalDiffeomorph x) (by simp))).resolve_left fun hp => ?_
    have hx : differential (𝓡 3) (𝓡 3) e x = ρ := ρ.hasFDerivAt.hasMFDerivAt.mfderiv
    unfold PreservesOrientationAt at hp
    rw [hx] at hp
    have := (preservesOrientation_self_iff_det_pos _ _).1
      (hp : PreservesOrientation ρ.toLinearMap (euclideanOrientation 3) (euclideanOrientation 3))
    rw [hdet] at this
    linarith
  refine key (ι ∘ ρ) (fun x => (e.isLocalDiffeomorph x).comp _ _ (hd _))
    (hi.comp (LeftInverse.injective hρ)) ?_
    (hL.trans (range_subset_iff.2 fun x => ⟨ρ x, congrArg ι (hρ x)⟩))
  have h' := (isOrientationPreserving_neg_neg_iff.2 (hall h)).comp he
    (hd.mdifferentiable (by simp)) (e.isLocalDiffeomorph.mdifferentiable (by simp))
  rwa [neg_neg] at h'

namespace Neck

open Canon.Manifold
open SphereCurves (sphere₂)

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- If the links of a filling lie in copies of space, their vectors lie on the line of the vector
without link. -/
theorem linkSpan_le_span_of_embeddings {S : ExtendedSurface}
    (hval : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hinv : ∀ W W', W.IsEquivalent W' → θ W = θ W')
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K))
    (H : WeightedBordism ExtendedSurface.empty S) (x : LinkedBordism ExtendedSurface.empty S)
    (hx : ∀ hL, bhmvSpace.vector θ (H.withLink
        (FramedLink.emptyLink _ _) hL) = bhmvSpace.vector θ x)
    (hemb : ∀ L : FramedLink (collarModel 2) H.bordism.carrier,
      L.image ⊆ (collarModel 2).interior H.bordism.carrier →
      ∃ ι : EuclideanSpace ℝ (Fin 3) → H.bordism.carrier,
        IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ ι ∧ Injective ι ∧ L.image ⊆ range ι) :
    bhmvSpace.linkSpan θ H ≤ Submodule.span ℂ {bhmvSpace.vector θ x} := by
  obtain ⟨q, hq⟩ := H.exists_skeinVector hval hinv hlin
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨L, hL⟩, rfl⟩
  obtain ⟨ι, hd, hi, hι⟩ := hemb L (LinkedBordism.image_subset_interior (M := H) hL)
  obtain ⟨t, ht⟩ := SkeinModule.exists_mk_eq_smul_empty_of_embedding
    (o := H.bordism.orientation) ℂ a hd hi L hι
  refine Submodule.mem_span_singleton.2 ⟨t, ?_⟩
  show t • _ = bhmvSpace.vector θ (H.withLink L hL)
  rw [← hx fun i => i.elim0, ← hq, ← hq L hL, ← map_smul, ← ht]

/-- Space carried onto the open ball. -/
def ballChart (x : EuclideanSpace ℝ (Fin 3)) : BallArc.bordism.carrier :=
  BallArc.domain.retract (OpenPartialHomeomorph.univUnitBall x)

theorem norm_univUnitBall_lt (x : EuclideanSpace ℝ (Fin 3)) :
    ‖OpenPartialHomeomorph.univUnitBall x‖ < 1 :=
  mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x))

theorem val_ballChart (x : EuclideanSpace ℝ (Fin 3)) :
    BallArc.domain.val (ballChart x) = OpenPartialHomeomorph.univUnitBall x :=
  BallArc.domain.val_retract (mem_closedBall_zero_iff.2 (norm_univUnitBall_lt x).le)

theorem injective_ballChart : Injective ballChart := fun x y h => by
  have := congrArg BallArc.domain.val h
  rw [val_ballChart, val_ballChart] at this
  exact OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _) this

theorem isLocalDiffeomorph_ballChart : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ ballChart := by
  intro x
  have hu : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (OpenPartialHomeomorph.univUnitBall : EuclideanSpace ℝ (Fin 3) → _) x :=
    ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
       open_source := OpenPartialHomeomorph.univUnitBall.open_source
       open_target := OpenPartialHomeomorph.univUnitBall.open_target
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn },
      mem_univ x, fun _ _ => rfl⟩
  refine hu.comp _ _ ?_
  set v := OpenPartialHomeomorph.univUnitBall x
  have hv : ‖v‖ < 1 := norm_univUnitBall_lt x
  have hn : {w : EuclideanSpace ℝ (Fin 3) | ‖w‖ < 1} ∈ 𝓝 v :=
    (isOpen_Iio.preimage continuous_norm).mem_nhds hv
  refine (BallArc.domain.isLocalDiffeomorphAt_val ?_).of_comp
    (BallArc.domain.contMDiffOn_retract.contMDiffAt (Filter.mem_of_superset hn fun w hw =>
      mem_closedBall_zero_iff.2 (le_of_lt hw))).continuousAt
    (((Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph v
      ).congr_of_eventuallyEq ?_)
  · rintro ⟨⟨y, t⟩, ht, e⟩
    obtain rfl : t = 0 := ht
    have h := congrArg BallArc.domain.val e
    rw [BallArc.val_collar_zero, BallArc.domain.val_retract (mem_closedBall_zero_iff.2 hv.le)] at h
    rw [← h, norm_eq_of_mem_sphere] at hv
    exact lt_irrefl _ hv
  · filter_upwards [hn] with w hw
    exact BallArc.domain.val_retract (mem_closedBall_zero_iff.2 (le_of_lt hw))

/-- The interior of the ball is the image of space. -/
theorem interior_ball_subset_range :
    (collarModel 2).interior BallArc.bordism.carrier ⊆ range ballChart := by
  intro z hz
  have hlt : ‖BallArc.domain.val z‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (BallArc.domain.val_mem z)) fun e => ?_
    have h0 : BallArc.domain.val z ≠ 0 := fun h => by simp [h] at e
    have hzc := eq_ball_collar_zero h0 (by rw [e, Real.log_one])
    have hb : z ∈ (collarModel 2).boundary BallArc.bordism.carrier := by
      rw [BallArc.bordism.boundary_eq]
      exact .inr ⟨(_, 0), rfl, hzc.symm⟩
    exact ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint z).1 hz hb
  obtain ⟨x, hx⟩ : BallArc.domain.val z ∈ OpenPartialHomeomorph.univUnitBall '' univ := by
    rw [← OpenPartialHomeomorph.univUnitBall_source,
      OpenPartialHomeomorph.univUnitBall.image_source_eq_target]
    exact mem_ball_zero_iff.2 hlt
  exact ⟨x, BallArc.domain.val_injective ((val_ballChart x).trans hx.2)⟩

/-- The vectors of the links in the ball lie on one line. -/
theorem linkSpan_ball_le (hval : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hinv : ∀ W W', W.IsEquivalent W' → θ W = θ W')
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K)) :
    bhmvSpace.linkSpan θ ballFilling.toWeightedBordism ≤
      Submodule.span ℂ {bhmvSpace.vector θ ballFilling} :=
  linkSpan_le_span_of_embeddings hval hinv hlin _ _ (fun _ => rfl) fun _ hL =>
    ⟨ballChart, isLocalDiffeomorph_ballChart, injective_ballChart,
      hL.trans interior_ball_subset_range⟩

/-- Some direction is missed by a link in the neck. -/
theorem exists_direction_notMem (L : FramedLink (collarModel 2) shell.carrier) :
    ∃ n : UnitSphere 2, ∀ z ∈ L.image, RadialCollar.direction (shellDomain.val z) ≠ n := by
  let f : Fin L.numComponents → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i q =>
    q.2 • shellDomain.val (L.band i q.1).proj
  have hc : ∀ i, ContDiff ℝ ∞ fun t => shellDomain.val (L.band i t).proj := fun i =>
    contMDiff_iff_contDiff.1 (shellDomain.contMDiff_val.comp (L.isFramedLinkBand.contMDiff_proj i))
  have hf : ∀ i, ContDiff ℝ 1 (f i) := fun i =>
    (contDiff_snd.smul ((hc i).comp contDiff_fst)).of_le (by simp)
  have hdim : ∀ i : Option (Fin L.numComponents),
      dimH (i.elim ({0} : Set (EuclideanSpace ℝ (Fin 3))) fun i => range (f i)) <
        finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rintro (_ | i)
    · simp
    · refine (hf i).dimH_range_le.trans_lt ?_
      rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
      norm_num
  obtain ⟨x, hx⟩ := (dense_compl_iUnion_of_dimH_lt hdim).nonempty
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hx
  have hx0 : x ≠ 0 := fun h => hx none h
  refine ⟨RadialCollar.direction x, fun z hz he => ?_⟩
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hz
  have h0 := shell_val_ne_zero (L.band i t).proj
  refine hx (some i) ⟨(t, ‖x‖ / ‖shellDomain.val (L.band i t).proj‖), ?_⟩
  have e := congrArg (fun y : UnitSphere 2 => ‖x‖ • (y : EuclideanSpace ℝ (Fin 3))) he
  simp only [RadialCollar.coe_direction h0, RadialCollar.coe_direction hx0, smul_smul] at e
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0), one_smul, ← div_eq_mul_inv] at e
  exact e

/-- The level in the neck of a real number. -/
def levelOf (t : ℝ) : ℝ := (Real.arctan t / Real.pi + 1 / 2) / 4

theorem levelOf_mem (t : ℝ) : levelOf t ∈ Ioo (0 : ℝ) (1 / 4) := by
  have h1 : -(1 / 2) < Real.arctan t / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.neg_pi_div_two_lt_arctan t]
  have h2 : Real.arctan t / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two t]
  rw [levelOf]
  exact ⟨by linarith, by linarith⟩

theorem exists_levelOf {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) : ∃ t, levelOf t = s := by
  refine ⟨Real.tan (Real.pi * (4 * s - 1 / 2)), ?_⟩
  rw [levelOf, Real.arctan_tan (by nlinarith [hs.1, Real.pi_pos])
      (by nlinarith [hs.2, Real.pi_pos]),
    mul_div_cancel_left₀ _ Real.pi_pos.ne']
  ring

theorem strictMono_levelOf : StrictMono levelOf := fun s t h => by
  have := div_lt_div_of_pos_right (Real.arctan_strictMono h) Real.pi_pos
  rw [levelOf, levelOf]
  linarith

theorem isLocalDiffeomorph_levelOf : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ levelOf := fun t =>
  ⟨{ toFun := levelOf
     invFun := fun s => Real.tan (Real.pi * (4 * s - 1 / 2))
     source := univ
     target := Ioo 0 (1 / 4)
     map_source' := fun t _ => levelOf_mem t
     map_target' := fun _ _ => mem_univ _
     left_inv' := fun t _ => by
       rw [levelOf]
       field_simp
       ring_nf
       exact Real.tan_arctan t
     right_inv' := fun s hs => by
       rw [levelOf, Real.arctan_tan (by nlinarith [hs.1, Real.pi_pos])
         (by nlinarith [hs.2, Real.pi_pos]), mul_div_cancel_left₀ _ Real.pi_pos.ne']
       ring
     open_source := isOpen_univ
     open_target := isOpen_Ioo
     contMDiffOn_toFun :=
       (((Real.contDiff_arctan.div_const _).add contDiff_const).div_const 4).contMDiff.contMDiffOn
     contMDiffOn_invFun := by
       refine ContDiffOn.contMDiffOn ?_
       intro s hs
       refine (ContDiffAt.comp s (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo
         ⟨by nlinarith [hs.1, Real.pi_pos], by nlinarith [hs.2, Real.pi_pos]⟩).ne') ?_
         ).contDiffWithinAt
       exact contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const) },
    mem_univ t, fun _ _ => rfl⟩

/-- Space carried onto the neck less one direction. -/
def shellChart (n : UnitSphere 2) (x : EuclideanSpace ℝ (Fin 3)) : shell.carrier :=
  shellDomain.retract (polarMap ((chartAt (EuclideanSpace ℝ (Fin 2)) (-n)).symm
    ((CollaredDomain.spaceEquiv 2).symm x).1, levelOf ((CollaredDomain.spaceEquiv 2).symm x).2))

theorem mem_shellInterior (y : UnitSphere 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 4)) :
    ‖polarMap (y, t)‖ ∈ Ioo 1 outerRadius := by
  rw [norm_polarMap]
  exact ⟨Real.one_lt_exp_iff.2 ht.1, Real.exp_lt_exp.2 ht.2⟩

theorem val_shellChart (n : UnitSphere 2) (x : EuclideanSpace ℝ (Fin 3)) :
    shellDomain.val (shellChart n x) = polarMap ((chartAt (EuclideanSpace ℝ (Fin 2)) (-n)).symm
      ((CollaredDomain.spaceEquiv 2).symm x).1, levelOf ((CollaredDomain.spaceEquiv 2).symm x).2) :=
  val_retract_of_mem (mem_shellInterior _ (levelOf_mem _))

theorem injective_shellChart (n : UnitSphere 2) : Injective (shellChart n) := fun x y h => by
  have := congrArg shellDomain.val h
  rw [val_shellChart, val_shellChart] at this
  obtain ⟨h1, h2⟩ := Prod.mk.inj (polarMap_injective this)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hmem : ∀ u, u ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) (-n)).symm.source := fun u => by
    rw [OpenPartialHomeomorph.symm_source, show (chartAt (EuclideanSpace ℝ (Fin 2)) (-n)).target =
      univ from stereographic'_target _]
    trivial
  exact (CollaredDomain.spaceEquiv 2).symm.injective (Prod.ext
    ((chartAt (EuclideanSpace ℝ (Fin 2)) (-n)).symm.injOn (hmem _) (hmem _) h1)
    (strictMono_levelOf.injective h2))

theorem isLocalDiffeomorph_shellChart (n : UnitSphere 2) :
    IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (shellChart n) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set σ := chartAt (EuclideanSpace ℝ (Fin 2)) (-n)
  have hσ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ.symm := fun u =>
    ⟨{ toPartialEquiv := σ.symm.toPartialEquiv
       open_source := σ.symm.open_source
       open_target := σ.symm.open_target
       contMDiffOn_toFun := contMDiffOn_chart_symm
       contMDiffOn_invFun := contMDiffOn_chart },
      by
        show u ∈ σ.symm.source
        rw [σ.symm_source, show σ.target = univ from stereographic'_target _]
        trivial,
      fun _ _ => rfl⟩
  have hE : IsLocalDiffeomorph (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (CollaredDomain.spaceEquiv 2).symm := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (CollaredDomain.spaceEquiv 2).symm.toDiffeomorph.isLocalDiffeomorph
  intro x
  exact (((hE x).comp _ _ ((hσ _).prodMap (isLocalDiffeomorph_levelOf _))).comp _ _
    (isLocalDiffeomorph_polarMap _)).comp _ _
    (isLocalDiffeomorphAt_retract (mem_shellInterior _ (levelOf_mem _)))

/-- The interior of the neck less one direction is the image of space. -/
theorem subset_range_shellChart {n : UnitSphere 2} {z : shell.carrier}
    (hz : (collarModel 2).IsInteriorPoint z)
    (hn : RadialCollar.direction (shellDomain.val z) ≠ n) : z ∈ range (shellChart n) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨h0, h1⟩ := log_norm_shell_mem z
  have hbd : ∀ y, z ≠ shellDomain.collar (y, 0) := fun y e => by
    have hb : z ∈ (collarModel 2).boundary shell.carrier := by
      rw [shell.boundary_eq]
      exact .inr ⟨(y, 0), rfl, e.symm⟩
    exact ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint z).1 hz hb
  obtain ⟨t, ht⟩ := exists_levelOf ⟨h0.lt_of_ne fun e => hbd _ (eq_shell_collar_inl e.symm),
    h1.lt_of_ne fun e => hbd _ (eq_shell_collar_inr e)⟩
  set σ := chartAt (EuclideanSpace ℝ (Fin 2)) (-n)
  have hs : RadialCollar.direction (shellDomain.val z) ∈ σ.source := by
    show _ ∈ (stereographic' 2 (- -n)).source
    rw [stereographic'_source, neg_neg]
    exact hn
  refine ⟨CollaredDomain.spaceEquiv 2 (σ (RadialCollar.direction (shellDomain.val z)), t),
    shellDomain.val_injective ?_⟩
  rw [val_shellChart, ContinuousLinearEquiv.symm_apply_apply, ht, σ.left_inv hs,
    polarMap_log _ (shell_val_ne_zero z)]

/-- The vectors of the links in the neck lie on one line. -/
theorem linkSpan_shell_le (hval : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hinv : ∀ W W', W.IsEquivalent W' → θ W = θ W')
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K)) :
    bhmvSpace.linkSpan θ shellFilling.toWeightedBordism ≤
      Submodule.span ℂ {bhmvSpace.vector θ shellFilling} :=
  linkSpan_le_span_of_embeddings hval hinv hlin _ _ (fun _ => rfl) fun L hL => by
    obtain ⟨n, hn⟩ := exists_direction_notMem L
    exact ⟨shellChart n, isLocalDiffeomorph_shellChart n, injective_shellChart n,
      fun z hz => subset_range_shellChart (hL hz) (hn z hz)⟩

end Neck

end Canon

end
