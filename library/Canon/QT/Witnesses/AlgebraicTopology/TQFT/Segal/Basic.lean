import Canon.AlgebraicTopology.TQFT.Segal.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions


open Set Module Manifold
open scoped Manifold ContDiff

noncomputable section

open ClosedOrientedManifold

namespace QT.Witnesses.AlgebraicTopology.TQFT.Segal.Basic


private instance :
    Fact ((0:ℝ) < 1) where
  out := one_pos

private lemma fderivWithin_Icc_affine
    (u : Icc (0:ℝ) 1) (p q : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 1))
    (hg : EqOn g (fun r => (p + q * r) • EuclideanSpace.single 0 1) (Icc 0 1)) :
    WithLp.ofLp (fderivWithin ℝ g (Icc 0 1) u 1) 0 = q := by
  have slope : HasFDerivAt (fun r : ℝ => p + q * r) (q • (1 : ℝ →L[ℝ] ℝ)) (u : ℝ) :=
    ((hasFDerivAt_id (u : ℝ)).const_smul q).const_add p
  have line : HasFDerivWithinAt
      (fun r : ℝ => (p + q * r) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (ContinuousLinearMap.smulRight (q • (1 : ℝ →L[ℝ] ℝ))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (Icc 0 1) u :=
    (slope.smul_const _).hasFDerivWithinAt
  rw [(line.congr hg (hg u.2)).fderivWithin ((uniqueDiffOn_Icc zero_lt_one) u u.2)]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, PiLp.single_eq_same,
    smul_apply, one_apply_eq_self, smul_eq_mul, mul_one, Fin.isValue]

private lemma one_Icc_coord (u : Icc (0:ℝ) 1) :
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) u) 0 =
      if (u : ℝ) < 1 then 1 else -1 := by
  have smooth := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1) u.1
    u.2).mdifferentiableWithinAt one_ne_zero
  change WithLp.ofLp (oneTangentSpaceIcc u) 0 = _
  rw [oneTangentSpaceIcc_def, smooth.mfderivWithin]
  simp only [projIcc_val, mfld_simps]
  rcases lt_or_ge (u : ℝ) 1 with h | h
  · -- away from the right end the chart reads off `r`
    rw [if_pos h, Icc_chartedSpaceChartAt_of_le_top h]
    refine fderivWithin_Icc_affine u 0 1 _ fun r hr => ?_
    ext k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simp only [IccLeftChart_apply, modelWithCornersEuclideanHalfSpace, ModelWithCorners.mk_coe,
      Fin.isValue, Function.comp_apply, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, projIcc_of_mem _ hr, sub_zero, zero_add, one_mul,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
  · -- at the right end the chart reads off `1 - r`
    rw [if_neg (not_lt.2 h), Icc_chartedSpaceChartAt_of_top_le h]
    refine fderivWithin_Icc_affine u 1 (-1) _ fun r hr => ?_
    ext k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simp only [IccRightChart_apply, modelWithCornersEuclideanHalfSpace, ModelWithCorners.mk_coe,
      Fin.isValue, Function.comp_apply, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, projIcc_of_mem _ hr, sub_eq_add_neg, neg_mul,
      one_mul, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]

local notation "E₀" =>
  (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))

private def sgnIcc (u : Icc (0:ℝ) 1) : ℝ :=
  WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) u) 0

private lemma sgnIcc_sq (u : Icc (0:ℝ) 1) :
    sgnIcc u * sgnIcc u = 1 := by
  rw [sgnIcc, one_Icc_coord]
  split_ifs <;> norm_num

private lemma one_Icc_eq (u : Icc (0:ℝ) 1) : (1 : TangentSpace (𝓡∂ 1) u) =
    sgnIcc u • EuclideanSpace.single 0 1 := by
  have key : sgnIcc u =
      sgnIcc u * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 := by
    rw [PiLp.single_eq_same, mul_one]
  refine PiLp.ext fun k => ?_
  obtain rfl : k = 0 := Subsingleton.elim k 0
  exact key

private lemma eq_smul_one_Icc
    (u : Icc (0:ℝ) 1) (v : EuclideanSpace ℝ (Fin 1)) :
    v = (sgnIcc u * WithLp.ofLp v 0) • (1 : TangentSpace (𝓡∂ 1) u) := by
  have key : WithLp.ofLp v 0 = (sgnIcc u * WithLp.ofLp v 0) * sgnIcc u := by
    rw [mul_right_comm, sgnIcc_sq, one_mul]
  refine PiLp.ext fun k => ?_
  obtain rfl : k = 0 := Subsingleton.elim k 0
  exact key

private def b₀ :
    Basis (Fin 1) ℝ E₀ :=
  ((EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.prod <|
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis).reindex <|
    finSumFinEquiv.trans (Equiv.refl _)

private lemma b₀_det (e : Basis (Fin 1) ℝ E₀) :
    b₀.det e = WithLp.ofLp (e 0).2 0 := by
  have slot : (finSumFinEquiv.trans (Equiv.refl (Fin (0 + 1)))).symm (0 : Fin 1) = Sum.inr 0 := rfl
  rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
  simp only [b₀, Fin.default_eq_zero, Basis.repr_reindex_apply]
  rw [slot, Basis.prod_repr_inr]
  simp only [EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis_repr_apply]

private lemma orientation_eq_ite_iff
    (e : Basis (Fin 1) ℝ E₀) {r : ℝ} (hr : r * r = 1) :
    e.orientation = (if 0 < r then b₀.orientation else -b₀.orientation) ↔
      0 < r * WithLp.ofLp (e 0).2 0 := by
  have nz : WithLp.ofLp (e 0).2 0 ≠ 0 := by
    rw [← b₀_det e]
    exact (b₀.isUnit_det e).ne_zero
  have pos_iff : e.orientation = b₀.orientation ↔ 0 < WithLp.ofLp (e 0).2 0 := by
    rw [← b₀_det e, ← Basis.orientation_eq_iff_det_pos, eq_comm]
  rcases mul_self_eq_one_iff.1 hr with rfl | rfl
  · rw [if_pos (one_pos : (0:ℝ) < 1), one_mul]
    exact pos_iff
  · rw [if_neg (by norm_num : ¬(0:ℝ) < -1), neg_one_mul, neg_pos]
    have fin := Module.Finite.of_basis e
    have dim := (Module.finrank_eq_card_basis e).symm
    rcases Orientation.eq_or_eq_neg e.orientation b₀.orientation dim with h | h
    · exact iff_of_false
        (fun h' => Module.Ray.ne_neg_self b₀.orientation (h.symm.trans h'))
        (lt_asymm (pos_iff.1 h))
    · exact iff_of_true h ((lt_or_gt_of_ne nz).resolve_right fun hpos =>
        Module.Ray.ne_neg_self b₀.orientation ((pos_iff.2 hpos).symm.trans h))


local notation "𝓙" =>
  ModelWithCorners.prod (𝓡 0) 𝓘(ℝ, ℝ)
local notation "𝓚" =>
  ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)

private def σ₀ (z : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) : TangentBundle 𝓙
    (EuclideanSpace ℝ (Fin 0) × ℝ) :=
  ⟨(z.1, z.2.1), ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ))⟩

private lemma continuous_σ₀ :
    Continuous σ₀ := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  -- trivialized at `a`, the vector part does not move
  have fibre : ∀ z, (trivializationAt (EuclideanSpace ℝ (Fin 0) × ℝ)
      (TangentSpace 𝓙) (σ₀ a).proj (σ₀ z)).2 = ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) := by
    intro z; rw [TangentBundle.trivializationAt_apply]
    simp only [σ₀, OpenPartialHomeomorph.extend, prodChartedSpace_chartAt,
      chartAt_self_eq, OpenPartialHomeomorph.refl_prod_refl,
      OpenPartialHomeomorph.refl_partialEquiv, modelWithCorners_prod_toPartialEquiv,
      modelWithCornersSelf_partialEquiv, PartialEquiv.refl_prod_refl,
      PartialEquiv.refl_trans, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      CompTriple.comp_eq, modelWithCorners_prod_coe, modelWithCornersSelf_coe, Prod.map_id,
      range_id, id, fderivWithin_univ, fderiv_id, ContinuousLinearMap.id_apply]
  rw [FiberBundle.continuousAt_totalSpace, and_comm]
  constructor
  · simp only [fibre]
    exact continuousAt_const
  · exact (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt

private def F₀ :
    EuclideanSpace ℝ (Fin 0) × ℝ → EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1 :=
  Prod.map id <| projIcc 0 1 zero_le_one

private lemma contMDiffOn_F₀ :
    ContMDiffOn 𝓙 𝓚 ∞ F₀ (univ ×ˢ Icc 0 1) := by
  have point : ContMDiffOn (𝓡 0) (𝓡 0) ∞
      (id : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) univ := contMDiffOn_id
  exact point.prodMap contMDiffOn_projIcc

private lemma uniqueMDiffOn_S : UniqueMDiffOn 𝓙
    ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc (0:ℝ) 1) := by
  have whole : UniqueMDiffOn (𝓡 0) (univ : Set (EuclideanSpace ℝ (Fin 0))) := uniqueMDiffOn_univ
  exact whole.prod (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn

private def frame₀ (z : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    TangentBundle 𝓚 (EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :=
  tangentMapWithin 𝓙 𝓚 F₀ (univ ×ˢ Icc 0 1) <| σ₀ z

private lemma continuous_frame₀ :
    Continuous frame₀ := by
  have lift := ContMDiffOn.continuousOn_tangentMapWithin contMDiffOn_F₀ (by norm_num)
    uniqueMDiffOn_S
  exact lift.comp_continuous continuous_σ₀ fun z => ⟨mem_univ _, z.2.2⟩

private lemma frame₀_proj (z : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    (frame₀ z).proj = z := by
  refine Prod.ext rfl ?_
  exact projIcc_val zero_le_one z.2

private lemma frame₀_snd (z : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    (frame₀ z).2 = ((0 : EuclideanSpace ℝ (Fin 0)), sgnIcc z.2 •
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) := by
  have onePt : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    Module.finrank_zero_iff.1 finrank_euclideanSpace_fin
  have smooth := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1) _
    z.2.2).mdifferentiableWithinAt one_ne_zero
  have uniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0:ℝ) 1) z.2.1 :=
    (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn _ z.2.2
  change mfderivWithin 𝓙 𝓚 F₀ (univ ×ˢ Icc 0 1) (z.1, z.2.1)
    ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) = _
  rw [F₀, mfderivWithin_prodMap mdifferentiableWithinAt_id smooth (uniqueMDiffWithinAt_univ _) uniq]
  refine Prod.ext (onePt.elim _ _) ?_
  change mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1)
    (projIcc 0 1 zero_le_one) (Icc 0 1) z.2.1 1 = _
  erw [mfderivWithin_projIcc_one z.2.property, one_Icc_eq, projIcc_val]
  rfl

private lemma sgnIcc_ne_zero (u : Icc (0:ℝ) 1) : sgnIcc u ≠ 0 :=
  left_ne_zero_of_mul_eq_one (sgnIcc_sq u)

private lemma b₀_zero :
    b₀ 0 = ((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single 0 1) := by
  have slot : (finSumFinEquiv (m := 0) (n := 1)).symm 0 = Sum.inr 0 := rfl
  simp only [b₀, Basis.coe_reindex, Basis.prod_apply, Nat.reduceAdd, Equiv.trans_refl,
    Fin.isValue, Function.comp_apply, OrthonormalBasis.coe_toBasis, LinearMap.coe_inl,
    LinearMap.coe_inr]
  rw [slot, Sum.elim_inr, Function.comp_apply, EuclideanSpace.basisFun_apply]

private def frameBasis (u : Icc (0:ℝ) 1) :
    Basis (Fin 1) ℝ E₀ :=
  b₀.unitsSMul fun _ => Units.mk0 _ (sgnIcc_ne_zero u)

private lemma frameBasis_zero (u : Icc (0:ℝ) 1) : frameBasis u 0 =
    ((0 : EuclideanSpace ℝ (Fin 0)), sgnIcc u • EuclideanSpace.single 0 1) := by
  rw [frameBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
  rw [b₀_zero, Prod.smul_mk, smul_zero]

private lemma frameBasis_coord (u : Icc (0:ℝ) 1) :
    WithLp.ofLp (frameBasis u 0).2 0 = sgnIcc u := by
  rw [frameBasis_zero]
  change sgnIcc u * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = sgnIcc u
  rw [PiLp.single_eq_same, mul_one]

private def intervalOrientation : TangentOrientation 𝓚
    (EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) 1 where
  toFun z := if 0 < sgnIcc z.2 then b₀.orientation else -b₀.orientation
  exists_frame _ :=
    ⟨univ, Filter.univ_mem, fun _ => frame₀,
      fun _ => continuous_frame₀.continuousOn, true, fun z _ =>
        ⟨frameBasis z.2,
          fun k => ⟨frame₀_proj z, by
            rw [Subsingleton.elim k 0]
            exact (frameBasis_zero _).trans (frame₀_snd z).symm⟩,
          iff_of_true
            ((orientation_eq_ite_iff _ (sgnIcc_sq _)).2 <| by
              rw [frameBasis_coord, sgnIcc_sq]
              exact one_pos)
            rfl⟩⟩

private lemma intervalOrientation_iff
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) (e : Basis (Fin 1) ℝ E₀) :
    e.orientation = intervalOrientation.toFun z ↔
      0 < sgnIcc z.2 * WithLp.ofLp (e 0).2 0 :=
  orientation_eq_ite_iff e (sgnIcc_sq z.2)

private lemma sgnIcc_bot :
    sgnIcc (⊥ : Icc (0:ℝ) 1) = 1 := by
  have below : ((⊥ : Icc (0:ℝ) 1) : ℝ) < 1 := zero_lt_one
  rw [sgnIcc, one_Icc_coord, if_pos below]

private lemma sgnIcc_top :
    sgnIcc (⊤ : Icc (0:ℝ) 1) = -1 := by
  have notBelow : ¬((⊤ : Icc (0:ℝ) 1) : ℝ) < 1 := lt_irrefl 1
  rw [sgnIcc, one_Icc_coord, if_neg notBelow]

private def positivePoint :
    ClosedOrientedManifold.{0} 0 :=
  { carrier := EuclideanSpace ℝ (Fin 0)
    orientation := ⟨fun _ => positiveOrientation, fun _ =>
      ⟨univ, Filter.univ_mem, fun k => k.elim0, fun k => k.elim0, true, fun z _ =>
        haveI : Subsingleton (TangentSpace (𝓡 0) z) := by
          change Subsingleton (EuclideanSpace ℝ (Fin 0))
          exact Module.finrank_zero_iff.1 finrank_euclideanSpace_fin
        ⟨Basis.empty _, fun k => k.elim0, iff_of_true (Basis.orientation_isEmpty _) rfl⟩⟩⟩ }

private instance :
    Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
  Module.finrank_zero_iff.1 finrank_euclideanSpace_fin

private lemma isSmoothEmbedding_end
    (u : Icc (0:ℝ) 1) (hu : (chartAt (EuclideanHalfSpace 1) u).extend (𝓡∂ 1) u = 0) :
    IsSmoothEmbedding (𝓡 0) 𝓚 ∞ (fun a : EuclideanSpace ℝ (Fin 0) => (a, u)) := by
  refine ⟨?_, isEmbedding_prodMkLeft u⟩
  refine IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun a => ?_
  have cont : ContinuousAt (fun b : EuclideanSpace ℝ (Fin 0) => (b, u)) a :=
    Continuous.continuousAt (continuous_id.prodMk continuous_const)
  exact IsImmersionAtOfComplement.mk_of_continuousAt cont
    (ContinuousLinearEquiv.refl ℝ E₀) (chartAt _ a) (chartAt _ (a, u))
    (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
    fun _ _ => Prod.ext (Subsingleton.elim _ _) hu

private lemma extend_bot : (chartAt (EuclideanHalfSpace 1)
    (⊥ : Icc (0:ℝ) 1)).extend (𝓡∂ 1) ⊥ = 0 := by
  have below : ((⊥ : Icc (0:ℝ) 1) : ℝ) < 1 := zero_lt_one
  rw [Icc_chartedSpaceChartAt_of_le_top below]
  exact IccLeftChart_extend_bot

private lemma extend_top : (chartAt (EuclideanHalfSpace 1)
    (⊤ : Icc (0:ℝ) 1)).extend (𝓡∂ 1) ⊤ = 0 := by
  have above : 1 ≤ ((⊤ : Icc (0:ℝ) 1) : ℝ) := le_refl (1 : ℝ)
  rw [Icc_chartedSpaceChartAt_of_top_le above]
  exact IccRightChart_extend_top

private def interval :
    Cobordism positivePoint positivePoint where
  W := Prod (EuclideanSpace ℝ (Fin 0)) (Icc (0:ℝ) 1)
  orientation := intervalOrientation
  inclIn a := (a, ⊥)
  inclOut a := (a, ⊤)
  isSmoothEmbedding_inclIn := isSmoothEmbedding_end _ extend_bot
  isSmoothEmbedding_inclOut := isSmoothEmbedding_end _ extend_top
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨a', meet⟩
    -- The second coordinates of the two ends are `1` and `0`.
    have heights := congrArg (fun z : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1 => (z.2 : ℝ)) meet
    exact one_ne_zero heights
  range_union := by
    rw [boundary_product]
    ext ⟨a, u⟩
    refine ⟨?_, ?_⟩
    · rintro (⟨a', same⟩ | ⟨a', same⟩)
      · exact ⟨mem_univ _, Or.inl (congrArg Prod.snd same).symm⟩
      · exact ⟨mem_univ _, Or.inr (congrArg Prod.snd same).symm⟩
    · rintro ⟨-, side | side⟩
      · have atBot : u = ⊥ := side
        exact Or.inl ⟨a, Prod.ext rfl atBot.symm⟩
      · have atTop : u = ⊤ := side
        exact Or.inr ⟨a, Prod.ext rfl atTop.symm⟩
  isBoundaryOrientation_in _ c _ _ outward := by
    refine iff_of_false ?_ ?_
    · intro agree
      have inward := (intervalOrientation_iff _ c).1 agree
      rw [sgnIcc_bot, one_mul] at inward
      exact lt_asymm outward inward
    · rw [Basis.orientation_isEmpty]
      exact Module.Ray.ne_neg_self _
  isBoundaryOrientation_out _ c _ _ outward := by
    refine iff_of_true ?_ (Basis.orientation_isEmpty _)
    refine (intervalOrientation_iff _ c).2 ?_
    rw [sgnIcc_top, neg_one_mul]
    exact neg_pos.2 outward


private instance :
    Fact (finrank ℝ ℂ = 1 + 1) where
  out := Complex.finrank_real_complex

private def e₁ :
    GroupLieAlgebra (𝓡 1) Circle :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private def circleField (z : Circle) : TangentSpace (𝓡 1) z :=
  mulInvariantVectorField (I := 𝓡 1) e₁ z

private lemma e₁_ne_zero :
    e₁ ≠ 0 := by
  intro vanish
  have entry := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => WithLp.ofLp w 0) vanish
  simp only [e₁, PiLp.single_eq_same] at entry
  exact one_ne_zero entry

private lemma mfderiv_mul_left_circleField (a b : Circle) : mfderiv (𝓡 1) (𝓡 1)
    (fun y : Circle => a * y) b (circleField b) = circleField (a * b) := by
  have three : (3 : ℕ∞ω) ≠ 0 := by norm_num
  -- Chain rule at the identity for the two successive left translations.
  have chain := mfderiv_comp_of_eq (I' := 𝓡 1) (x := (1 : Circle)) (y := b)
    ((contMDiff_mul_left (I := 𝓡 1) (n := 3) (a := a)).contMDiffAt.mdifferentiableAt three)
    ((contMDiff_mul_left (I := 𝓡 1) (n := 3) (a := b)).contMDiffAt.mdifferentiableAt three)
    (mul_one b)
  have twice : (fun y : Circle => a * y) ∘ (fun y => b * y) = fun y => a * b * y :=
    funext fun y => (mul_assoc a b y).symm
  rw [twice] at chain
  have base : (mfderiv (𝓡 1) (𝓡 1) (fun y : Circle => a * y) (b * 1) : EuclideanSpace ℝ (Fin 1)
      →L[ℝ] EuclideanSpace ℝ (Fin 1)) = mfderiv (𝓡 1) (𝓡 1) (fun y : Circle => a * y) b := by
    rw [mul_one]
  change mfderiv (𝓡 1) (𝓡 1) (fun y : Circle => a * y) b
      (mfderiv (𝓡 1) (𝓡 1) (fun y : Circle => b * y) 1 e₁) =
    mfderiv (𝓡 1) (𝓡 1) (fun y : Circle => a * b * y) 1 e₁
  rw [chain]
  exact (congrFun (congrArg DFunLike.coe base) _).symm

private lemma circleField_one :
    circleField 1 = e₁ := by
  have still : (fun y : Circle => 1 * y) = id := funext one_mul
  change mfderiv (𝓡 1) (𝓡 1) (fun y : Circle => 1 * y) 1 e₁ = e₁
  rw [still, mfderiv_id]
  rfl

private lemma circleField_ne_zero (z : Circle) :
    circleField z ≠ 0 := by
  intro vanish
  -- Translating back to the identity would make `e₁` vanish.
  have back : circleField (z⁻¹ * z) = e₁ := by
    rw [inv_mul_cancel]
    exact circleField_one
  have moved := mfderiv_mul_left_circleField z⁻¹ z
  rw [vanish, map_zero] at moved
  exact e₁_ne_zero (back ▸ moved).symm

private def circleBasis (z : Circle) : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) z) :=
  basisOfLinearIndependentOfCardEqFinrank ((linearIndependent_unique_iff
      (v := fun _ : Fin 1 => circleField z)).2 (circleField_ne_zero z)) <| by
    rw [Fintype.card_fin]
    exact finrank_euclideanSpace_fin.symm

private lemma circleBasis_apply (z : Circle) (k : Fin 1) :
    circleBasis z k = circleField z := by
  unfold circleBasis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

private def circleOrientation :
    TangentOrientation (𝓡 1) Circle 1 where
  toFun z := (circleBasis z).orientation
  exists_frame _ :=
    ⟨univ, Filter.univ_mem, fun _ z => (circleField z : TangentBundle (𝓡 1) Circle), fun _ =>
      (contMDiff_mulInvariantVectorField (I := 𝓡 1) e₁).continuous.continuousOn,
      true, fun z _ =>
        ⟨circleBasis z, fun k => ⟨rfl, circleBasis_apply z k⟩, iff_of_true rfl rfl⟩⟩

private def rotation (a : Circle) : Diffeomorph (𝓡 1) (𝓡 1) Circle Circle ∞ :=
  ⟨Equiv.mulLeft a, contMDiff_mul_left, contMDiff_mul_left⟩

private lemma rotation_isPreservedBy (a : Circle) : circleOrientation.IsPreservedBy
    circleOrientation (rotation a) := by
  intro z b c push
  set D := (rotation a).mfderivToContinuousLinearEquiv (by simp) z
  -- The derivative of the rotation carries the invariant frame to itself.
  have frame : circleBasis (rotation a z) = (circleBasis z).map D.toLinearEquiv :=
    Basis.eq_of_apply_eq fun k => by
      rw [circleBasis_apply, Basis.map_apply, circleBasis_apply]
      exact (mfderiv_mul_left_circleField a z).symm
  have image : c = b.map D.toLinearEquiv := Basis.eq_of_apply_eq fun k => by
    rw [Basis.map_apply, push k]; rfl
  change b.orientation = (circleBasis z).orientation ↔
    c.orientation = (circleBasis (rotation a z)).orientation
  rw [image, frame, Basis.orientation_map, Basis.orientation_map]
  exact (Orientation.map (Fin 1) D.toLinearEquiv).injective.eq_iff.symm


def orientedOneManifolds :
    ExtraStructure.{0} (𝓡 1) :=
  ExtraStructure.orientation (𝓡 1) 1 <|
    finrank_euclideanSpace_fin

def orientedCircle :
    ClosedStarManifold orientedOneManifolds :=
  { carrier := Circle
    str := circleOrientation }

def orientedCircleStar :
    StarManifold orientedOneManifolds :=
  orientedCircle.toStarManifold

def quarterTurn :
    StarManifold.Iso orientedCircleStar orientedCircleStar :=
  ⟨rotation <| Circle.exp (Real.pi / 2),
    rotation_isPreservedBy _⟩

def orientedSurfaces :
    BordismStructure.{0} 1 :=
  BordismStructure.orientation 1

def orientedInterval :
    StarCobordism (BordismStructure.orientation.{0} 0)
      positivePoint.toClosedStarManifold positivePoint.toClosedStarManifold :=
  interval.toStarCobordism

def trivialStateSpaces :
    SegalStateSpaces.{0, 0} orientedOneManifolds where
  hilbertSpace _ := Hil.mk ℂ
  transport := fun _ => LinearIsometryEquiv.refl ℂ ℂ
  transport_refl _ := rfl
  transport_trans _ _ := by
    ext
    rfl

def trivialAmplitudes :
    SegalAmplitudes.{0, 0} orientedSurfaces :=
  { trivialStateSpaces with
    amplitude _ := ContinuousLinearMap.id ℂ ℂ
    amplitude_natural _ _ _ _ _ _ _ _ _ := rfl
    amplitude_cylinder _ _ := rfl }

end QT.Witnesses.AlgebraicTopology.TQFT.Segal.Basic
