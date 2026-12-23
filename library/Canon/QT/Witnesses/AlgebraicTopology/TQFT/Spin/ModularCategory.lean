import Canon.AlgebraicTopology.TQFT.Spin.ModularCategory
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open Set Module
open Manifold ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓑" n:max =>
  ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace QT.Witnesses.AlgebraicTopology.TQFT.Spin.ModularCategory

private instance : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩

private lemma fderivWithin_Icc_affine (τ : Icc (0:ℝ) 1) (start slope : ℝ)
    (curve : ℝ → EuclideanSpace ℝ (Fin 1))
    (hcurve : EqOn curve (fun w => (start + slope * w) • EuclideanSpace.single 0 1) (Icc 0 1)) :
    WithLp.ofLp (fderivWithin ℝ curve (Icc 0 1) τ 1) 0 = slope := by
  have hderiv : HasFDerivWithinAt
      (fun w : ℝ => (start + slope * w) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      ((slope • (1 : ℝ →L[ℝ] ℝ)).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (Icc 0 1) τ :=
    ((((hasFDerivAt_id (τ : ℝ)).const_smul slope).const_add start).smul_const _).hasFDerivWithinAt
  have huniq : UniqueDiffWithinAt ℝ (Icc (0:ℝ) 1) (τ : ℝ) :=
    (uniqueDiffOn_Icc zero_lt_one) (τ : ℝ) τ.2
  rw [fderivWithin_congr hcurve (hcurve τ.2), hderiv.fderivWithin huniq]
  simp only [Fin.isValue, ContinuousLinearMap.smulRight_apply,
    smul_apply, one_apply_eq_self, smul_eq_mul, mul_one,
    PiLp.smul_apply, PiLp.single_eq_same]

private lemma one_Icc_coord (τ : Icc (0:ℝ) 1) :
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) τ) 0 = if (τ : ℝ) < 1 then 1 else -1 := by
  change WithLp.ofLp (oneTangentSpaceIcc τ) 0 = _
  have hproj := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1)
    τ.1 τ.2).mdifferentiableWithinAt one_ne_zero
  rw [oneTangentSpaceIcc_def, hproj.mfderivWithin]
  simp only [projIcc_val, mfld_simps]
  split_ifs with hτ
  · -- before the right end, the chart is the inclusion `w ↦ w`
    rw [Icc_chartedSpaceChartAt_of_le_top hτ]
    refine fderivWithin_Icc_affine τ 0 1 _ fun w hw => ?_
    ext k
    rw [Subsingleton.elim k 0]
    simp only [
      modelWithCornersEuclideanHalfSpace, Fin.isValue,
      ModelWithCorners.mk_coe, Function.comp_apply, IccLeftChart_apply,
      sub_zero, one_mul, zero_add,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one,
      chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, projIcc_of_mem _ hw]
  · -- at the right end, the chart is the reflection `w ↦ 1 - w`
    rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hτ)]
    refine fderivWithin_Icc_affine τ 1 (-1) _ fun w hw => ?_
    ext k
    rw [Subsingleton.elim k 0]
    simp only [
      modelWithCornersEuclideanHalfSpace, Fin.isValue,
      ModelWithCorners.mk_coe, Function.comp_apply, IccRightChart_apply,
      neg_mul, one_mul,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one,
      chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, projIcc_of_mem _ hw, sub_eq_add_neg]

local notation "E₀" =>
  (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))

/-- The coordinate, in the preferred chart at `τ ∈ [0, 1]`, of the unit tangent vector `1` that
Mathlib puts there; it is a sign. -/
private def sgnIcc (τ : Icc (0:ℝ) 1) : ℝ :=
  WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) τ) 0

private lemma sgnIcc_sq (τ : Icc (0:ℝ) 1) : sgnIcc τ * sgnIcc τ = 1 := by
  rw [sgnIcc, one_Icc_coord]
  by_cases hτ : (τ : ℝ) < 1
  · rw [if_pos hτ, one_mul]
  · rw [if_neg hτ, neg_mul_neg, one_mul]

private lemma one_Icc_eq (τ : Icc (0:ℝ) 1) :
    (1 : TangentSpace (𝓡∂ 1) τ) = sgnIcc τ • EuclideanSpace.single 0 1 := by
  refine PiLp.ext fun k => ?_
  rw [Subsingleton.elim k 0]
  change _ = sgnIcc τ * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  rw [PiLp.single_eq_same, mul_one]
  rfl

private def b₀ :
    Basis (Fin 1) ℝ E₀ :=
  ((EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    ).reindex (finSumFinEquiv.trans (Equiv.refl _))

private lemma b₀_det (bas : Basis (Fin 1) ℝ E₀) :
    b₀.det bas = WithLp.ofLp (bas 0).2 0 := by
  have hidx : (finSumFinEquiv.trans (Equiv.refl (Fin (0 + 1)))).symm (0 : Fin 1) = Sum.inr 0 :=
    rfl
  rw [Basis.det_apply]
  rw [Matrix.det_unique]
  simp only [Basis.toMatrix_apply, Fin.default_eq_zero,
    b₀, Basis.repr_reindex_apply]
  rw [hidx, Basis.prod_repr_inr]
  simp only [EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis_repr_apply]

/-- For a sign `δ = ±1`, a basis of `E₀` represents the orientation `δ [b₀]` exactly when its
coordinate has the same sign as `δ`. -/
private lemma orientation_eq_ite_iff (bas : Basis (Fin 1) ℝ E₀) {δ : ℝ} (hδ : δ * δ = 1) :
    bas.orientation = (if 0 < δ then b₀.orientation else -b₀.orientation) ↔
      0 < δ * WithLp.ofLp (bas 0).2 0 := by
  have hpos : bas.orientation = b₀.orientation ↔ 0 < WithLp.ofLp (bas 0).2 0 :=
    eq_comm.trans (by rw [Basis.orientation_eq_iff_det_pos, b₀_det])
  by_cases h : 0 < δ
  · rw [if_pos h, hpos, mul_pos_iff_of_pos_left h]
  · have hne : WithLp.ofLp (bas 0).2 0 ≠ 0 := by
      rw [← b₀_det]
      exact (b₀.isUnit_det bas).ne_zero
    have hneg : δ < 0 := by
      refine lt_of_le_of_ne (not_lt.1 h) fun h0 => ?_
      rw [h0, mul_zero] at hδ
      exact zero_ne_one hδ
    have hmul : 0 < δ * WithLp.ofLp (bas 0).2 0 ↔ WithLp.ofLp (bas 0).2 0 < 0 :=
      ⟨fun hp => neg_of_mul_pos_right hp hneg.le, mul_pos_of_neg_of_neg hneg⟩
    have := Module.Finite.of_basis bas
    have hor := Orientation.eq_or_eq_neg bas.orientation b₀.orientation
      (Module.finrank_eq_card_basis bas).symm
    rw [if_neg h, hmul]
    constructor
    · intro ho
      refine not_le.1 fun hn => Module.Ray.ne_neg_self b₀.orientation ?_
      exact (hpos.2 (lt_of_le_of_ne hn hne.symm)).symm.trans ho
    · intro hlt
      exact hor.resolve_left fun he => lt_asymm hlt (hpos.1 he)

local notation "𝓙" =>
  ModelWithCorners.prod (𝓡 0) 𝓘(ℝ, ℝ)
local notation "𝓚" =>
  ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)

/-- Over the points of `[0, 1]`, the tangent vector to `ℝ⁰ × ℝ` with constant value `(0, 1)`. -/
private def σ₀ (pt : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) : TangentBundle 𝓙
    (EuclideanSpace ℝ (Fin 0) × ℝ) :=
  ⟨(pt.1, pt.2.val), ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ))⟩

private lemma continuous_σ₀ :
    Continuous σ₀ := by
  refine continuous_iff_continuousAt.2 fun base => ?_
  have hconst : ∀ pt, (trivializationAt (EuclideanSpace ℝ (Fin 0) × ℝ)
      (TangentSpace 𝓙) (σ₀ base).proj (σ₀ pt)).2 =
        ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) := by
    intro pt
    rewrite [TangentBundle.trivializationAt_apply]
    simp only [
      OpenPartialHomeomorph.extend, σ₀, prodChartedSpace_chartAt,
      chartAt_self_eq, OpenPartialHomeomorph.refl_prod_refl,
      OpenPartialHomeomorph.refl_partialEquiv, modelWithCorners_prod_toPartialEquiv,
      modelWithCornersSelf_partialEquiv, PartialEquiv.refl_prod_refl,
      PartialEquiv.refl_trans, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      CompTriple.comp_eq, modelWithCorners_prod_coe, modelWithCornersSelf_coe,
      Prod.map_id, range_id, id,
      fderivWithin_univ, fderiv_id, ContinuousLinearMap.id_apply]
  rewrite [FiberBundle.continuousAt_totalSpace]
  refine ⟨?_, ?_⟩
  · exact (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  · simp only [hconst]
    exact continuousAt_const

private def F₀ :
    EuclideanSpace ℝ (Fin 0) × ℝ → EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1 :=
  Prod.map id <| projIcc 0 1 zero_le_one

private lemma contMDiffOn_F₀ : ContMDiffOn 𝓙 𝓚 ∞ F₀ (univ ×ˢ Icc 0 1) := by
  have hid : ContMDiffOn (𝓡 0) (𝓡 0) ∞
      (id : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) univ := contMDiffOn_id
  exact hid.prodMap contMDiffOn_projIcc

private lemma uniqueMDiffOn_S :
    UniqueMDiffOn 𝓙 ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc (0:ℝ) 1) := by
  have hI : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (0:ℝ) 1) := (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  exact (uniqueMDiffOn_univ (I := 𝓡 0) (M := EuclideanSpace ℝ (Fin 0))).prod hI

/-- The section of the tangent bundle of `ℝ⁰ × [0, 1]` obtained by pushing `(0, 1)` forward. -/
private def frame₀ (pt : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    TangentBundle 𝓚 (EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :=
  tangentMapWithin 𝓙 𝓚 F₀ (univ ×ˢ Icc 0 1) (σ₀ pt)

private lemma continuous_frame₀ : Continuous frame₀ := by
  have hT := ContMDiffOn.continuousOn_tangentMapWithin contMDiffOn_F₀ (by norm_num)
    uniqueMDiffOn_S
  exact hT.comp_continuous continuous_σ₀ fun pt => ⟨mem_univ _, pt.2.2⟩

private lemma frame₀_proj (pt : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    (frame₀ pt).proj = pt := by
  refine Prod.ext ?_ ?_
  · rfl
  · exact projIcc_val zero_le_one pt.2

private lemma frame₀_snd (pt : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    (frame₀ pt).2 = ((0 : EuclideanSpace ℝ (Fin 0)),
      sgnIcc pt.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  change mfderivWithin 𝓙 𝓚 F₀ (univ ×ˢ Icc 0 1) (pt.1, pt.2.val)
    ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) = _
  have hproj := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1)
    _ pt.2.2).mdifferentiableWithinAt one_ne_zero
  rw [F₀, mfderivWithin_prodMap mdifferentiableWithinAt_id hproj (uniqueMDiffWithinAt_univ _)
    ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn _ pt.2.2)]
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    Module.finrank_zero_iff.1 finrank_euclideanSpace_fin
  refine Prod.ext (hsub.elim _ _) ?_
  change mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) pt.2.val 1 = _
  erw [mfderivWithin_projIcc_one pt.2.2, one_Icc_eq, projIcc_val]
  rfl

private lemma sgnIcc_ne_zero (τ : Icc (0:ℝ) 1) : sgnIcc τ ≠ 0 := by
  intro h0
  have hsq := sgnIcc_sq τ
  rw [h0, mul_zero] at hsq
  exact zero_ne_one hsq

private lemma b₀_zero :
    b₀ 0 = ((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single 0 1) := by
  have hidx : (finSumFinEquiv (m := 0) (n := 1)).symm 0 = Sum.inr 0 := rfl
  simp only [
    b₀, Nat.reduceAdd, Equiv.trans_refl, Fin.isValue,
    Basis.coe_reindex, Function.comp_apply, Basis.prod_apply,
    LinearMap.coe_inl, OrthonormalBasis.coe_toBasis, LinearMap.coe_inr]
  rw [hidx, Sum.elim_inr, Function.comp_apply, EuclideanSpace.basisFun_apply]

/-- The one-element basis of `E₀` given by `(0, 1)` multiplied by the sign of `1` at `τ`. -/
private def frameBasis (τ : Icc (0:ℝ) 1) : Basis (Fin 1) ℝ E₀ :=
  b₀.unitsSMul fun _ => Units.mk0 (sgnIcc τ) (sgnIcc_ne_zero τ)

private lemma frameBasis_zero (τ : Icc (0:ℝ) 1) :
    frameBasis τ 0 = ((0 : EuclideanSpace ℝ (Fin 0)), sgnIcc τ • EuclideanSpace.single 0 1) := by
  rw [frameBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, b₀_zero, Prod.smul_mk,
    smul_zero]

private lemma frameBasis_coord (τ : Icc (0:ℝ) 1) :
    WithLp.ofLp (frameBasis τ 0).2 0 = sgnIcc τ := by
  rw [frameBasis_zero]
  change sgnIcc τ * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = _
  rw [PiLp.single_eq_same, mul_one]

/-- `ℝ⁰ × [0, 1]` with its usual orientation, in which the vector `(0, 1)` is positive. -/
def ivOrientation :
    TangentOrientation 𝓚 (EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) 1 where
  toFun pt := if 0 < sgnIcc pt.2 then b₀.orientation else -b₀.orientation
  exists_frame base :=
    ⟨univ, Filter.univ_mem, fun _ => frame₀,
      fun _ => continuous_frame₀.continuousOn, true,
      fun pt _ => ⟨frameBasis pt.2, fun k => ⟨frame₀_proj pt, by
        rw [Subsingleton.elim k 0]
        exact (frameBasis_zero _).trans (frame₀_snd pt).symm⟩,
        iff_of_true
          ((orientation_eq_ite_iff _ (sgnIcc_sq _)).2 (by
            rw [frameBasis_coord, sgnIcc_sq]
            exact zero_lt_one)) rfl⟩⟩

private lemma ivOrientation_iff (pt : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1)
    (bas : Basis (Fin 1) ℝ E₀) :
    bas.orientation = ivOrientation.toFun pt ↔ 0 < sgnIcc pt.2 * WithLp.ofLp (bas 0).2 0 := by
  exact orientation_eq_ite_iff bas (sgnIcc_sq pt.2)

private lemma sgnIcc_bot :
    sgnIcc (⊥ : Icc (0:ℝ) 1) = 1 := by
  have hlt : ((⊥ : Icc (0:ℝ) 1) : ℝ) < 1 := zero_lt_one
  rw [sgnIcc, one_Icc_coord, if_pos hlt]

private lemma sgnIcc_top :
    sgnIcc (⊤ : Icc (0:ℝ) 1) = -1 := by
  have hnlt : ¬((⊤ : Icc (0:ℝ) 1) : ℝ) < 1 := lt_irrefl 1
  rw [sgnIcc, one_Icc_coord, if_neg hnlt]

/-- The one-point manifold `ℝ⁰`, oriented positively. -/
def pointObj :
    ClosedOrientedManifold.{0} 0 where
  carrier :=
    EuclideanSpace ℝ (Fin 0)
  orientation := ⟨fun _ => positiveOrientation, fun _ => ⟨univ, Filter.univ_mem, fun k => k.elim0,
    fun k => k.elim0, true, fun pt _ =>
      haveI : Subsingleton (TangentSpace (𝓡 0) pt) :=
        ⟨fun v w => (Module.finrank_zero_iff.mp finrank_euclideanSpace_fin :
          Subsingleton (EuclideanSpace ℝ (Fin 0))).elim v w⟩
      ⟨Basis.empty _, fun k => k.elim0, iff_of_true (Basis.orientation_isEmpty _) rfl⟩⟩⟩

private instance :
    Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
  Module.finrank_zero_iff.1 finrank_euclideanSpace_fin

private lemma isSmoothEmbedding_end (τ : Icc (0:ℝ) 1)
    (hτ : (chartAt (EuclideanHalfSpace 1) τ).extend (𝓡∂ 1) τ = 0) :
    IsSmoothEmbedding (𝓡 0) 𝓚 ∞ (fun pt : EuclideanSpace ℝ (Fin 0) => (pt, τ)) := by
  refine ⟨?_, isEmbedding_prodMkLeft τ⟩
  exact IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1))
    fun base => IsImmersionAtOfComplement.mk_of_continuousAt
      (continuous_id.prodMk continuous_const).continuousAt (ContinuousLinearEquiv.refl ℝ E₀)
      (chartAt _ base) (chartAt _ (base, τ))
      (mem_chart_source _ _) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
      fun _ _ => Prod.ext (Subsingleton.elim _ _) hτ

private lemma extend_bot : (chartAt (EuclideanHalfSpace 1)
    (⊥ : Icc (0:ℝ) 1)).extend (𝓡∂ 1) ⊥ = 0 := by
  have hlt : ((⊥ : Icc (0:ℝ) 1) : ℝ) < 1 := zero_lt_one
  rw [Icc_chartedSpaceChartAt_of_le_top hlt]
  exact IccLeftChart_extend_bot

private lemma extend_top : (chartAt (EuclideanHalfSpace 1)
    (⊤ : Icc (0:ℝ) 1)).extend (𝓡∂ 1) ⊤ = 0 := by
  have hle : (1 : ℝ) ≤ ((⊤ : Icc (0:ℝ) 1) : ℝ) := le_refl (1 : ℝ)
  rw [Icc_chartedSpaceChartAt_of_top_le hle]
  exact IccRightChart_extend_top

/-- The cylinder `ℝ⁰ × [0, 1]`, regarded as a cobordism whose two ends are the positive point. -/
def interval :
    Cobordism pointObj pointObj where
  W :=
    EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1
  orientation := ivOrientation
  inclIn pt := (pt, ⊥)
  inclOut pt := (pt, ⊤)
  isSmoothEmbedding_inclIn :=
    isSmoothEmbedding_end ⊥ extend_bot
  isSmoothEmbedding_inclOut :=
    isSmoothEmbedding_end ⊤ extend_top
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1 => (z.2 : ℝ)) hq
    exact one_ne_zero hval
  range_union := by
    rw [boundary_product]
    ext ⟨p, s⟩
    refine ⟨?_, ?_⟩
    · rintro (⟨q, hq⟩ | ⟨q, hq⟩)
      · exact ⟨mem_univ _, Or.inl (congrArg Prod.snd hq).symm⟩
      · exact ⟨mem_univ _, Or.inr (congrArg Prod.snd hq).symm⟩
    · rintro ⟨-, hs | hs⟩
      · have hbot : s = ⊥ := hs
        exact Or.inl ⟨p, Prod.ext rfl (show ⊥ = s from hbot.symm)⟩
      · have htop : s = ⊤ := hs
        exact Or.inr ⟨p, Prod.ext rfl (show ⊤ = s from htop.symm)⟩
  isBoundaryOrientation_in _ bas _ _ hneg := by
    refine iff_of_false (fun hbas => ?_) ?_
    · have hpos := (ivOrientation_iff _ bas).1 hbas
      rw [sgnIcc_bot, one_mul] at hpos
      exact lt_asymm hneg hpos
    · rw [Basis.orientation_isEmpty]
      exact Module.Ray.ne_neg_self _
  isBoundaryOrientation_out _ bas _ _ hneg := by
    refine iff_of_true ?_ (Basis.orientation_isEmpty _)
    refine (ivOrientation_iff _ bas).2 ?_
    rw [sgnIcc_top, neg_one_mul]
    exact neg_pos.2 hneg

/-- Projecting `B × Bool` onto `B` gives a double cover, the trivial one. -/
theorem isDoubleCover_fst
    (B : Type*) [TopologicalSpace B] : IsDoubleCover (Prod.fst : B × Bool → B) where
  isCoveringMap base := by
    have hdisc : DiscreteTopology ((Prod.fst : B × Bool → B) ⁻¹' {base}) :=
      DiscreteTopology.of_continuous_injective
        (continuous_snd.comp continuous_subtype_val)
        fun a b hab => Subtype.ext (Prod.ext (a.2.trans b.2.symm) hab)
    refine ⟨hdisc, univ, mem_univ base, isOpen_univ, isOpen_univ,
      { toFun := fun z => (⟨z.1.1, mem_univ _⟩, ⟨(base, z.1.2), rfl⟩)
        invFun := fun w => ⟨(w.1.1, w.2.1.2), mem_univ _⟩
        left_inv := fun _ => rfl
        right_inv := fun w => Prod.ext rfl (Subtype.ext (Prod.ext w.2.2.symm rfl))
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }, fun _ => rfl⟩
  card_fiber base := by
    let sheets : (Prod.fst : B × Bool → B) ⁻¹' {base} ≃ Bool :=
      { toFun := fun a => a.1.2
        invFun := fun b => ⟨(base, b), rfl⟩
        left_inv := fun a => Subtype.ext (Prod.ext a.2.symm rfl)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr sheets, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- In dimension `d ≤ 1` the map `Spin(1) → SO(1)` is `ℤ/2 → 1`, so an oriented manifold carries
the spin structure given by the trivial double cover `frames × Bool` of its positive frames. -/
def trivialSpin
    {V : Type u} {K : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace K]
    {J : ModelWithCorners ℝ V K}
    {N : Type u} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
    {d : ℕ} (ori : TangentOrientation J N d) (hd : d < 2) :
    ori.SpinStructure.{u} where
  P := ori.frames × Bool
  proj := Prod.fst
  isDoubleCover := isDoubleCover_fst ori.frames
  isConnected_fiber hge := by
    exfalso
    omega

/-- The trivial spin structure on `ℝ⁰ × [0, 1]` with its standard orientation: each positive frame
has exactly `2` points above it. -/
def intervalSpin : ivOrientation.SpinStructure.{0} :=
  trivialSpin ivOrientation Nat.one_lt_two

/-- The object `pt⁺` of `Bord^{spin}_{0,1}`: the positive point, whose only positive frame is
covered by two points. -/
def spinPoint : SpinClosedManifold.{0} 0 :=
  ⟨pointObj, trivialSpin _ Nat.two_pos⟩

/-- A tangent vector at `pt` whose coordinate has the same sign as that of `1` is a positive frame
of the interval. -/
private lemma mem_frames (pt : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1)
    (vec : TangentBundle 𝓚 (EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1))
    (hvec : vec.proj = pt) (hsgn : 0 < sgnIcc pt.2 * WithLp.ofLp vec.2.2 0) :
    (pt, fun _ => vec) ∈ ivOrientation.frames := by
  have hcoord : WithLp.ofLp vec.2.2 0 ≠ 0 := right_ne_zero_of_mul hsgn.ne'
  let bas : Basis (Fin 1) ℝ E₀ := b₀.unitsSMul fun _ => Units.mk0 _ hcoord
  have hbas : bas 0 = vec.2 := by
    rw [Basis.unitsSMul_apply, b₀_zero]
    rw [Units.smul_def, Units.val_mk0, Prod.smul_mk, smul_zero]
    refine Prod.ext (Subsingleton.elim _ _) (PiLp.ext fun k => ?_)
    rw [Subsingleton.elim k 0]
    change WithLp.ofLp vec.2.2 0 *
      WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = _
    rw [PiLp.single_eq_same, mul_one]
  refine ⟨bas, (ivOrientation_iff pt bas).2 (by rw [hbas]; exact hsgn), fun k => ⟨hvec, ?_⟩⟩
  rw [Subsingleton.elim k 0]
  exact hbas

private lemma snoc_zero {β : Type*} (g : Fin 0 → β) (b : β) :
    Fin.snoc (α := fun _ => β) g b = fun _ => b :=
  rfl

/-- The value of `frame₀` at the lower end `⊥`, as a positive frame of the interval. -/
private def frameBot :
    ivOrientation.frames :=
  ⟨_, mem_frames (0, ⊥) (frame₀ (0, ⊥))
    (frame₀_proj _) (by
      rw [frame₀_snd]
      change 0 < sgnIcc ⊥ * (sgnIcc ⊥ *
        WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0)
      rw [PiLp.single_eq_same, mul_one]
      exact lt_of_lt_of_eq zero_lt_one (sgnIcc_sq ⊥).symm)⟩

/-- Shorthand for the underlying space `ℝ⁰ × [0, 1]` of the interval. -/
local notation "𝕀" =>
  EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1

/-- Shorthand for the source of the end lifts: points of the spin structure of the spin point,
paired with tangent vectors of the interval. -/
local notation "𝓓" =>
  (pointObj.orientation.frames × Bool) ×
    TangentBundle 𝓚 (EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1)

/-- The lift at the end `τ` from the spin point to the spin interval. A normal `ν` is sent by
`((e, b), ν) ↦ ((ι y, e ⊔ ν), b)`; away from the normals the frame is the constant `frameBot`. -/
private def endLift (τ : Icc (0:ℝ) 1) (z : 𝓓) : ivOrientation.frames × Bool :=
  open Classical in
  if hz : ((z.1.1.1.1, τ), fun _ => z.2) ∈ ivOrientation.frames then (⟨_, hz⟩, z.1.2)
  else (frameBot, z.1.2)

private lemma isEndLift_endLift (τ : Icc (0:ℝ) 1) (ε : ℝ) (hε : sgnIcc τ = ε) :
    interval.IsEndLift (fun pt => (pt, τ)) ε
      (trivialSpin pointObj.orientation Nat.two_pos) intervalSpin (endLift τ) := by
  have hframe : ∀ z : 𝓓, Cobordism.IsNormal (W := 𝕀) (fun pt => (pt, τ)) ε
      z.1.1.1.1 z.2 →
      ((z.1.1.1.1, τ), fun _ => z.2) ∈ ivOrientation.frames := by
    intro z hz
    exact mem_frames _ z.2 hz.1 (by rw [hε]; exact hz.2)
  refine ⟨?_, fun (z z' : 𝓓) hz => ⟨?_, fun _ hν hlift => ?_⟩⟩
  · change ContinuousOn (endLift τ)
      {z : 𝓓 | Cobordism.IsNormal (W := 𝕀) (fun pt => (pt, τ)) ε z.1.1.1.1 z.2}
    have hres :
        domRestrict {z : 𝓓 | Cobordism.IsNormal (W := 𝕀) (fun pt => (pt, τ)) ε z.1.1.1.1 z.2}
          (endLift τ) = fun z => (⟨_, hframe z.1 z.2⟩, z.1.1.2) :=
      funext fun z => dif_pos (hframe z.1 z.2)
    rw [continuousOn_iff_continuous_domRestrict, hres]
    refine Continuous.prodMk
      (Continuous.subtype_mk ?_ _) ?_
    all_goals fun_prop
  · change (endLift τ z).1.1 = _
    rw [endLift, dif_pos (hframe z hz)]
    rfl
  · have hsheet : z.1.2 = z'.1.2 := by
      have hsnd := congrArg Prod.snd hlift
      unfold endLift at hsnd
      split_ifs at hsnd <;> exact hsnd
    exact Prod.ext (Prod.ext ‹_› hsheet) hν

/-- The interval as a spin cobordism from the spin point to itself: its trivial double cover,
together with the lifts `((e, b), ν) ↦ ((ι y, e ⊔ ν), b)` at both ends. -/
def intervalCobSpin : interval.SpinStructure
    (trivialSpin pointObj.orientation Nat.two_pos) (trivialSpin pointObj.orientation Nat.two_pos)
    where
  toSpinStructure := intervalSpin
  liftIn := endLift ⊥
  liftOut := endLift ⊤
  isEndLift_in :=
    isEndLift_endLift ⊥ 1 sgnIcc_bot
  isEndLift_out :=
    isEndLift_endLift ⊤ (-1) sgnIcc_top

/-- The morphism `pt⁺ → pt⁺` of `Bord^{spin}_{0,1}` given by `ℝ⁰ × [0, 1]` with the spin structure
and end lifts above; it is the identity of the spin point. -/
def spinInterval : SpinCobordism spinPoint spinPoint :=
  ⟨interval, intervalCobSpin⟩

/-- Non-degeneracy: the manifold underlying the spin point is inhabited, and the total space of its
spin structure has exactly two elements, both over the one frame. -/
theorem spinPoint_nondegenerate :
    Nonempty spinPoint.toClosedOrientedManifold ∧
      Nat.card spinPoint.spin.P = 2 := by
  refine And.intro ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩ ?_
  have hne : Nonempty pointObj.orientation.frames := by
    have : ∀ p : pointObj.carrier, Subsingleton (TangentSpace (𝓡 0) p) := fun _ =>
      ⟨fun v w => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w⟩
    exact ⟨⟨((0 : EuclideanSpace ℝ (Fin 0)), fun k => k.elim0), Basis.empty _,
      Basis.orientation_isEmpty _, fun k => k.elim0⟩⟩
  have hsub : Subsingleton pointObj.orientation.frames := by
    refine ⟨fun a b => Subtype.ext (Prod.ext ?_ (funext fun k => k.elim0))⟩
    exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  have huniq : Unique pointObj.orientation.frames :=
    ⟨⟨Classical.choice hne⟩, fun _ => Subsingleton.elim _ _⟩
  have hcard : Nat.card (pointObj.orientation.frames × Bool) = 2 := by
    rw [Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card, Fintype.card_bool]
  exact hcard

/-- Non-degeneracy: the spin interval has a point, for instance its lower end. -/
theorem spinInterval_nonempty :
    Nonempty spinInterval.toCobordism.W :=
  Nonempty.intro ((0 : EuclideanSpace ℝ (Fin 0)), ⊥)

end QT.Witnesses.AlgebraicTopology.TQFT.Spin.ModularCategory

