import Canon.Geometry.Manifold.Bordism.DoubleCategory
import Canon.Lemmas.Manifold.CornerWall
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open Set Topology
open Manifold Filter Module
open scoped ContDiff

noncomputable section

open ClosedOrientedManifold

namespace QT.Witnesses.Geometry.Manifold.Bordism.DoubleCategory

instance : Fact ((0 : ℝ) < 1) where
  out := one_pos

private lemma fderivWithin_Icc_affine (u : Icc (0 : ℝ) 1) (p q : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 1))
    (hg : EqOn g (fun x => (p + q * x) • EuclideanSpace.single 0 1) (Icc 0 1)) :
    WithLp.ofLp (fderivWithin ℝ g (Icc 0 1) u 1) 0 = q := by
  have hlin := ((hasDerivAt_id (u : ℝ)).const_mul q).const_add p
  rw [mul_one] at hlin
  have hd : HasDerivWithinAt
      (fun x : ℝ => (p + q * x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (q • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (Icc 0 1) (u : ℝ) :=
    (hlin.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasDerivWithinAt
  have key : fderivWithin ℝ g (Icc 0 1) u 1 = q • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    (hd.congr hg (hg u.2)).derivWithin ((uniqueDiffOn_Icc zero_lt_one) u u.2)
  rw [key]
  simp only [PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]

private lemma one_Icc_coord (u : Icc (0 : ℝ) 1) :
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) u) 0 = if (u : ℝ) < 1 then 1 else -1 := by
  change WithLp.ofLp (oneTangentSpaceIcc u) 0 = _
  have hdiff := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1) u.1
    u.2).mdifferentiableWithinAt one_ne_zero
  rw [oneTangentSpaceIcc_def, hdiff.mfderivWithin]
  simp only [projIcc_val, mfld_simps]
  rcases lt_or_ge (u : ℝ) 1 with hu | hu
  · rw [if_pos hu, Icc_chartedSpaceChartAt_of_le_top hu]
    refine fderivWithin_Icc_affine u 0 1 _ fun r hr => ?_
    ext i
    rw [Subsingleton.elim i 0]
    simp only [modelWithCornersEuclideanHalfSpace, Fin.isValue,
      ModelWithCorners.mk_coe, Function.comp_apply, IccLeftChart_apply, sub_zero, one_mul,
      zero_add, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
      mul_one, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, projIcc_of_mem _ hr]
  · rw [if_neg (not_lt.2 hu), Icc_chartedSpaceChartAt_of_top_le hu]
    refine fderivWithin_Icc_affine u 1 (-1) _ fun r hr => ?_
    ext i
    rw [Subsingleton.elim i 0]
    simp only [modelWithCornersEuclideanHalfSpace, Fin.isValue,
      ModelWithCorners.mk_coe, Function.comp_apply, IccRightChart_apply, neg_mul, one_mul,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
      mul_one, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, projIcc_of_mem _ hr, sub_eq_add_neg]

local notation "E₀" =>
  (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))

/-- The coordinate `±1` that Mathlib's unit tangent vector `1` at `t ∈ [0, 1]` has in the
preferred chart at `t`. -/
private def sgnIcc (u : Icc (0 : ℝ) 1) : ℝ :=
  WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) u) 0

private lemma sgnIcc_sq (u : Icc (0 : ℝ) 1) : sgnIcc u * sgnIcc u = 1 := by
  rw [sgnIcc, one_Icc_coord]
  split_ifs <;> norm_num

private lemma one_Icc_eq (u : Icc (0 : ℝ) 1) :
    (1 : TangentSpace (𝓡∂ 1) u) = sgnIcc u • EuclideanSpace.single 0 1 := by
  have hs : sgnIcc u * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
      = sgnIcc u := by
    rw [PiLp.single_eq_same, mul_one]
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  exact hs.symm

private lemma eq_smul_one_Icc (u : Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 1)) :
    v = (sgnIcc u * WithLp.ofLp v 0) • (1 : TangentSpace (𝓡∂ 1) u) := by
  have hv : (sgnIcc u * WithLp.ofLp v 0) * sgnIcc u = WithLp.ofLp v 0 := by
    rw [mul_right_comm, sgnIcc_sq, one_mul]
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  exact hv.symm

private def b₀ :
    Basis (Fin 1) ℝ E₀ :=
  (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    |>.reindex (finSumFinEquiv.trans (Equiv.refl _))

private lemma b₀_det (b : Basis (Fin 1) ℝ E₀) :
    b₀.det b = WithLp.ofLp (b 0).2 0 := by
  have hidx : (finSumFinEquiv.trans (Equiv.refl (Fin (0 + 1)))).symm (0 : Fin 1) = Sum.inr 0 :=
    rfl
  rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
  simp only [Fin.default_eq_zero, b₀, Basis.repr_reindex_apply]
  rw [hidx, Basis.prod_repr_inr]
  simp only [EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis_repr_apply]

/-- For `ε = ±1`, a basis of `E₀` represents the orientation `ε [b₀]` exactly when `ε` times its
coordinate is positive. -/
private lemma orientation_eq_ite_iff (b : Basis (Fin 1) ℝ E₀) {ε : ℝ} (hsq : ε * ε = 1) :
    b.orientation = (if 0 < ε then b₀.orientation else -b₀.orientation) ↔
      0 < ε * WithLp.ofLp (b 0).2 0 := by
  have hplus : b.orientation = b₀.orientation ↔ 0 < WithLp.ofLp (b 0).2 0 := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, b₀_det b]
  by_cases hε : 0 < ε
  · rw [if_pos hε, hplus, mul_pos_iff_of_pos_left hε]
  · have hne : WithLp.ofLp (b 0).2 0 ≠ 0 := by
      rw [← b₀_det]
      exact (b₀.isUnit_det b).ne_zero
    have hneg : ε < 0 := lt_of_le_of_ne (not_lt.1 hε) fun h0 => by
      simp only [h0, mul_zero, zero_ne_one] at hsq
    have hflip : 0 < ε * WithLp.ofLp (b 0).2 0 ↔ ¬ 0 < WithLp.ofLp (b 0).2 0 :=
      ⟨fun hp hx => lt_asymm hp (mul_neg_of_neg_of_pos hneg hx),
        fun hx => mul_pos_of_neg_of_neg hneg (lt_of_le_of_ne (not_lt.1 hx) hne)⟩
    have := Module.Finite.of_basis b
    have hcases := Orientation.eq_or_eq_neg b.orientation b₀.orientation
      (Module.finrank_eq_card_basis b).symm
    rw [if_neg hε, hflip]
    refine ⟨fun hminus hx => ?_, fun hx => ?_⟩
    · exact Module.Ray.ne_neg_self b₀.orientation ((hplus.2 hx).symm.trans hminus)
    · exact hcases.resolve_left fun heq => hx (hplus.1 heq)

local notation "𝓙" =>
  ModelWithCorners.prod (𝓡 0) 𝓘(ℝ, ℝ)
local notation "𝓚" =>
  ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)

/-- The vector `(0, 1)`, placed at each point of `ℝ⁰ × [0, 1]` as a tangent vector to
`ℝ⁰ × ℝ`. -/
private def σ₀ (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) : TangentBundle 𝓙
    (EuclideanSpace ℝ (Fin 0) × ℝ) :=
  ⟨(z.1, z.2.val), ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ))⟩

private lemma continuous_σ₀ : Continuous σ₀ := continuous_iff_continuousAt.2 fun q => by
  have hconst : ∀ z, (trivializationAt (EuclideanSpace ℝ (Fin 0) × ℝ)
      (TangentSpace 𝓙) (σ₀ q).proj (σ₀ z)).2 = ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) := by
    intro z
    rewrite [TangentBundle.trivializationAt_apply]
    simp only [OpenPartialHomeomorph.extend, σ₀, prodChartedSpace_chartAt,
      chartAt_self_eq, OpenPartialHomeomorph.refl_prod_refl,
      OpenPartialHomeomorph.refl_partialEquiv, modelWithCorners_prod_toPartialEquiv,
      modelWithCornersSelf_partialEquiv, PartialEquiv.refl_prod_refl,
      PartialEquiv.refl_trans, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      CompTriple.comp_eq, modelWithCorners_prod_coe, modelWithCornersSelf_coe,
      Prod.map_id, range_id, id, fderivWithin_univ,
      fderiv_id, ContinuousLinearMap.id_apply]
  rewrite [FiberBundle.continuousAt_totalSpace]
  refine ⟨?_, ?_⟩
  · exact (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  · simp only [hconst]
    exact continuousAt_const

private def F₀ :
    EuclideanSpace ℝ (Fin 0) × ℝ → EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 :=
  Prod.map id <| projIcc 0 1 zero_le_one

private lemma contMDiffOn_F₀ : ContMDiffOn 𝓙 𝓚 ∞ F₀ (univ ×ˢ Icc 0 1) := by
  have hfst : ContMDiffOn (𝓡 0) (𝓡 0) ∞
      (id : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) univ := contMDiffOn_id
  exact hfst.prodMap contMDiffOn_projIcc

private lemma uniqueMDiffOn_S :
    UniqueMDiffOn 𝓙 ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc (0:ℝ) 1) := by
  have hseg : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (0:ℝ) 1) :=
    UniqueDiffOn.uniqueMDiffOn (uniqueDiffOn_Icc zero_lt_one)
  exact (uniqueMDiffOn_univ (I := 𝓡 0) (M := EuclideanSpace ℝ (Fin 0))).prod hseg

/-- The section of the tangent bundle of the interval given by its frame `(0, 1)`. -/
private def frame₀ (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    TangentBundle 𝓚 (EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :=
  tangentMapWithin 𝓙 𝓚 F₀ (univ ×ˢ Icc 0 1) (σ₀ z)

private lemma continuous_frame₀ : Continuous frame₀ := by
  exact (contMDiffOn_F₀.continuousOn_tangentMapWithin (by norm_num)
    uniqueMDiffOn_S).comp_continuous continuous_σ₀ fun q => ⟨mem_univ _, q.2.2⟩

private lemma frame₀_proj (z : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) : (frame₀ z).proj = z := by
  refine Prod.ext rfl ?_
  exact projIcc_val zero_le_one z.2

private lemma frame₀_snd (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    (frame₀ z).2 = ((0 : EuclideanSpace ℝ (Fin 0)),
      sgnIcc z.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := Module.finrank_zero_iff.1
    finrank_euclideanSpace_fin
  have hdiff := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1) _
    z.2.2).mdifferentiableWithinAt one_ne_zero
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0:ℝ) 1) z.2.val :=
    (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn _ z.2.2
  change mfderivWithin 𝓙 𝓚 F₀ (univ ×ˢ Icc 0 1) (z.1, z.2.val) ((0 : EuclideanSpace ℝ (Fin 0)),
    (1 : ℝ)) = _
  rw [F₀, mfderivWithin_prodMap mdifferentiableWithinAt_id hdiff (uniqueMDiffWithinAt_univ _)
    huniq]
  refine Prod.ext (hsub.elim _ _) ?_
  change mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) z.2.val 1 = _
  erw [mfderivWithin_projIcc_one z.2.2, one_Icc_eq, projIcc_val]
  rfl

private lemma sgnIcc_ne_zero (u : Icc (0:ℝ) 1) : sgnIcc u ≠ 0 := by
  intro h0
  have hone := sgnIcc_sq u
  simp only [h0, mul_zero, zero_ne_one] at hone

private lemma b₀_zero :
    b₀ 0 = ((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single 0 1) := by
  have hidx : (finSumFinEquiv (m := 0) (n := 1)).symm 0 = Sum.inr 0 := rfl
  simp only [b₀, Nat.reduceAdd, Equiv.trans_refl, Fin.isValue,
    Basis.coe_reindex, Function.comp_apply, Basis.prod_apply,
    LinearMap.coe_inl, OrthonormalBasis.coe_toBasis, LinearMap.coe_inr]
  rw [hidx, Sum.elim_inr, Function.comp_apply, EuclideanSpace.basisFun_apply]

/-- The vector `(0, 1)` scaled by the sign of `1` at `t`, as a basis of `E₀`. -/
private def frameBasis (u : Icc (0 : ℝ) 1) : Basis (Fin 1) ℝ E₀ :=
  b₀.unitsSMul fun _ => Units.mk0 (sgnIcc u) (sgnIcc_ne_zero u)

private lemma frameBasis_zero (u : Icc (0 : ℝ) 1) :
    frameBasis u 0 = ((0 : EuclideanSpace ℝ (Fin 0)), sgnIcc u • EuclideanSpace.single 0 1) := by
  rw [frameBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, b₀_zero, Prod.smul_mk,
    smul_zero]

private lemma frameBasis_coord (u : Icc (0 : ℝ) 1) :
    WithLp.ofLp (frameBasis u 0).2 0 = sgnIcc u := by
  rw [frameBasis_zero]
  change sgnIcc u * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = _
  rw [PiLp.single_eq_same, mul_one]

/-- The usual orientation of `ℝ⁰ × [0, 1]`, a `1`-manifold with boundary modelled on
`ℝ⁰ × [0, ∞)`. The global frame `∂/∂t` is declared positive everywhere; since Mathlib's chart at
the end `1` reverses direction, the orientation read in charts changes sign there.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.1.3. -/
def intervalOrientation :
    TangentOrientation 𝓚 (EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) 1 where
  toFun z := if 0 < sgnIcc z.2 then b₀.orientation else -b₀.orientation
  exists_frame _ :=
    ⟨univ, Filter.univ_mem, fun _ => frame₀,
      fun _ => continuous_frame₀.continuousOn, true,
      fun z _ => ⟨frameBasis z.2, fun i => ⟨frame₀_proj z, by
        rw [Subsingleton.elim i 0]
        exact (frameBasis_zero _).trans (frame₀_snd z).symm⟩,
        iff_of_true ((orientation_eq_ite_iff (frameBasis z.2) (sgnIcc_sq z.2)).2 (by
          rw [frameBasis_coord, sgnIcc_sq]
          exact zero_lt_one)) rfl⟩⟩

private lemma intervalOrientation_iff (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
    (b : Basis (Fin 1) ℝ E₀) :
    b.orientation = intervalOrientation.toFun z ↔ 0 < sgnIcc z.2 * WithLp.ofLp (b 0).2 0 :=
  orientation_eq_ite_iff b (sgnIcc_sq z.2)

private lemma sgnIcc_bot :
    sgnIcc (⊥ : Icc (0 : ℝ) 1) = 1 := by
  have hlt : ((⊥ : Icc (0:ℝ) 1) : ℝ) < 1 := zero_lt_one
  rw [sgnIcc, one_Icc_coord, if_pos hlt]

private lemma sgnIcc_top :
    sgnIcc (⊤ : Icc (0 : ℝ) 1) = -1 := by
  have hnlt : ¬((⊤ : Icc (0:ℝ) 1) : ℝ) < 1 := lt_irrefl 1
  rw [sgnIcc, one_Icc_coord, if_neg hnlt]

/-- The point `pt₊ = ℝ⁰` with its positive orientation. It is an object of `Cob(1)`, whose
objects, the closed oriented `0`-manifolds, are finite collections of points with signs.
See more: Freed, The cobordism hypothesis, Definition 2.4. -/
def positivePoint : ClosedOrientedManifold.{0} 0 :=
  { carrier := EuclideanSpace ℝ (Fin 0)
    orientation := ⟨fun _ => positiveOrientation, fun _ => ⟨univ, Filter.univ_mem,
      fun i => i.elim0, fun i => i.elim0, true, fun q _ =>
        haveI : Subsingleton (TangentSpace (𝓡 0) q) :=
          ⟨fun v w => (Module.finrank_zero_iff.mp finrank_euclideanSpace_fin :
            Subsingleton (EuclideanSpace ℝ (Fin 0))).elim v w⟩
        ⟨Basis.empty _, fun i => i.elim0, iff_of_true (Basis.orientation_isEmpty _) rfl⟩⟩⟩ }

private instance : Subsingleton (EuclideanSpace ℝ (Fin 0)) := Module.finrank_zero_iff.1
  finrank_euclideanSpace_fin

private lemma isSmoothEmbedding_end (u : Icc (0 : ℝ) 1)
    (hu : (chartAt (EuclideanHalfSpace 1) u).extend (𝓡∂ 1) u = 0) :
    IsSmoothEmbedding (𝓡 0) 𝓚 ∞ (fun y : EuclideanSpace ℝ (Fin 0) => (y, u)) := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun q => ?_,
    isEmbedding_prodMkLeft u⟩
  exact IsImmersionAtOfComplement.mk_of_continuousAt
    (continuous_id.prodMk continuous_const).continuousAt (ContinuousLinearEquiv.refl ℝ E₀)
    (chartAt _ q) (chartAt _ (q, u))
    (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
    fun _ _ => Prod.ext (Subsingleton.elim _ _) hu

private lemma extend_bot : (chartAt (EuclideanHalfSpace 1) (⊥ : Icc (0 : ℝ) 1)).extend
    (𝓡∂ 1) ⊥ = 0 := by
  have hlt : ((⊥ : Icc (0:ℝ) 1) : ℝ) < 1 := zero_lt_one
  rw [Icc_chartedSpaceChartAt_of_le_top hlt]
  exact IccLeftChart_extend_bot

private lemma extend_top : (chartAt (EuclideanHalfSpace 1) (⊤ : Icc (0 : ℝ) 1)).extend
    (𝓡∂ 1) ⊤ = 0 := by
  have hle : 1 ≤ ((⊤ : Icc (0:ℝ) 1) : ℝ) := le_refl (1 : ℝ)
  rw [Icc_chartedSpaceChartAt_of_top_le hle]
  exact IccRightChart_extend_top

/-- The cylinder cobordism `pt₊ → pt₊` in `Cob(1)`: the interval `ℝ⁰ × [0, 1]` with `∂/∂t`
positive. Its incoming end is `0`, where the induced orientation is `-o` (that is, `pt₊*`), and its
outgoing end is `1`, where the induced orientation is `o`.
See more: Sawin, Direct sum decompositions and indecomposable TQFTs, §2, unnumbered. -/
def interval :
    Cobordism positivePoint positivePoint where
  W :=
    EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1
  orientation := intervalOrientation
  inclIn p := (p, ⊥)
  inclOut p := (p, ⊤)
  isSmoothEmbedding_inclIn :=
    isSmoothEmbedding_end ⊥ extend_bot
  isSmoothEmbedding_inclOut :=
    isSmoothEmbedding_end ⊤ extend_top
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨p', hp⟩
    have hends := congrArg (fun z : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1 => (z.2 : ℝ)) hp
    exact one_ne_zero hends
  range_union := by
    rw [boundary_product]
    ext ⟨p, r⟩
    refine ⟨?_, ?_⟩
    · rintro (⟨p', hp⟩ | ⟨p', hp⟩)
      · exact ⟨mem_univ _, Or.inl (congrArg Prod.snd hp).symm⟩
      · exact ⟨mem_univ _, Or.inr (congrArg Prod.snd hp).symm⟩
    · rintro ⟨-, hr | hr⟩
      · exact Or.inl ⟨p, Prod.ext rfl (show ⊥ = r from hr.symm)⟩
      · exact Or.inr ⟨p, Prod.ext rfl (show ⊤ = r from (show r = ⊤ from hr).symm)⟩
  isBoundaryOrientation_in p f v _ hv := by
    refine iff_of_false ?_ ?_
    · intro hf
      have hpos := (intervalOrientation_iff _ f).1 hf
      rw [sgnIcc_bot, one_mul] at hpos
      exact lt_asymm hv hpos
    · rw [Basis.orientation_isEmpty]
      exact Module.Ray.ne_neg_self _
  isBoundaryOrientation_out p f v _ hv := by
    refine iff_of_true ?_ (Basis.orientation_isEmpty _)
    refine (intervalOrientation_iff _ f).2 ?_
    rw [sgnIcc_top, neg_one_mul]
    exact neg_pos.2 hv

local notation "E1" =>
  EuclideanSpace ℝ (Fin 1)
local notation "E2" =>
  EuclideanSpace ℝ (Fin 2)
local notation "Ez" =>
  EuclideanSpace ℝ (Fin 0)

/-- The coordinate on `[0, 1]` measured from one of its ends: `r` from `0`, `1 - r` from `1`. -/
def jj (c : Bool) (r : ℝ) : ℝ := if c then 1 - r else r

lemma jj_jj (c : Bool) (r : ℝ) : jj c (jj c r) = r := by
  rcases c with _ | _ <;> simp [jj]

lemma jj_mem {s : Bool} {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    jj s r ∈ Icc (0:ℝ) 1 := by
  cases s
  · exact hr
  · change 1 - r ∈ Icc (0:ℝ) 1
    exact ⟨sub_nonneg.2 hr.2, sub_le_self 1 hr.1⟩

lemma continuous_jj (c : Bool) : Continuous (jj c) := by
  cases c with
  | false => exact continuous_id
  | true => exact continuous_const.sub continuous_id

/-- The vector of `ℝ²` with coordinates `a` and `b`. -/
def pt (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

@[simp] lemma pt_zero (a b : ℝ) : pt a b 0 = a := rfl
@[simp] lemma pt_one (a b : ℝ) : pt a b 1 = b := rfl

lemma continuous_pt {Y : Type*} [TopologicalSpace Y] {u v : Y → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous fun y => pt (u y) (v y) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
  exact Fin.forall_fin_two.2 ⟨hu, hv⟩

/-- The vector of `ℝ¹` with coordinate `a`. -/
def pt1 (a : ℝ) : E1 := WithLp.toLp 2 fun _ => a

@[simp] lemma pt1_apply (a : ℝ) (k : Fin 1) : pt1 a k = a := rfl

/-- The unit interval `[0, 1]` as a type. -/
abbrev Seg :=
  Icc (0:ℝ) 1

/-- The unit square `[0, 1]²`, which is the total space of `U(id)`. -/
abbrev Sq :=
  Seg × Seg

/-- Which end of `[0, 1]` the chart of the square around `u` is measured from. -/
def side (u : Seg) : Bool := decide ((1:ℝ) / 2 ≤ u)

lemma jj_side_lt (u : Seg) : jj (side u) u < 1 := by
  have hlo := u.2.1
  have hhi := u.2.2
  by_cases hu : (1:ℝ) / 2 ≤ u
  · simp only [side, jj, hu, decide_true, if_true]
    linarith
  · simp only [side, jj, hu, decide_false, Bool.false_eq_true, if_false]
    linarith

/-- The endpoint of `[0, 1]` named by a Boolean: `0` for `false`, `1` for `true`. -/
def endpt (c : Bool) : Seg := if c then ⊤ else ⊥

lemma side_endpt (c : Bool) : side (endpt c) = c := by
  cases c
  · have hlow : ¬(1:ℝ) / 2 ≤ ((endpt false : Seg) : ℝ) := by
      change ¬(1:ℝ) / 2 ≤ 0
      norm_num
    exact decide_eq_false hlow
  · have hhigh : (1:ℝ) / 2 ≤ ((endpt true : Seg) : ℝ) := by
      change (1:ℝ) / 2 ≤ 1
      norm_num
    exact decide_eq_true hhigh

lemma jj_endpt (c : Bool) : jj c (endpt c) = 0 := by
  rcases c with _ | _ <;> simp [jj, endpt]

lemma endpt_val (c : Bool) : ((endpt c : Seg) : ℝ) = if c then 1 else 0 := by
  rcases c with _ | _ <;> rfl

lemma endpt_injective : Function.Injective endpt := fun c d hcd =>
  (side_endpt c).symm.trans ((congrArg side hcd).trans (side_endpt d))

lemma jj_eq_zero_iff (c : Bool) (u : Seg) : jj c u = 0 ↔ u = endpt c := by
  refine ⟨fun hu => Subtype.ext ?_, fun hu => by rw [hu, jj_endpt]⟩
  rw [endpt_val]
  rcases c with _ | _ <;>
    simp only [jj, Bool.false_eq_true, if_false, if_true] at hu ⊢ <;>
    linarith

lemma jj_side_eq_zero_iff (u : Seg) : jj (side u) u = 0 ↔ ∃ c, u = endpt c := by
  refine (jj_eq_zero_iff _ u).trans ⟨fun hu => ⟨_, hu⟩, ?_⟩
  rintro ⟨c, rfl⟩
  rw [side_endpt]

lemma chartS_nonneg (c d : Bool) (q : Sq) : ∀ k, 0 ≤ pt (jj c q.1) (jj d q.2) k :=
  Fin.forall_fin_two.2 ⟨(jj_mem (s := c) q.1.2).1, (jj_mem (s := d) q.2.2).1⟩

/-- The chart `(x, y) ↦ (jj c x, jj d y)` of the square, centred at one of the four corners and
defined where both new coordinates are less than `1`. -/
def chartS (c d : Bool) : OpenPartialHomeomorph Sq (EuclideanQuadrant 2) where
  toFun q := ⟨pt (jj c q.1) (jj d q.2), chartS_nonneg c d q⟩
  invFun z := (projIcc 0 1 zero_le_one (jj c (z.1 0)), projIcc 0 1 zero_le_one (jj d (z.1 1)))
  source := {q | jj c q.1 < 1} ∩ {q | jj d q.2 < 1}
  target := {z | z.1 0 < 1 ∧ z.1 1 < 1}
  map_source' _ hq := hq
  map_target' z hz := by
    refine ⟨?_, ?_⟩
    · change jj c (projIcc 0 1 zero_le_one (jj c (z.1 0)) : ℝ) < 1
      rw [projIcc_of_mem _ (jj_mem ⟨z.2 0, hz.1.le⟩), jj_jj]
      exact hz.1
    · change jj d (projIcc 0 1 zero_le_one (jj d (z.1 1)) : ℝ) < 1
      rw [projIcc_of_mem _ (jj_mem ⟨z.2 1, hz.2.le⟩), jj_jj]
      exact hz.2
  left_inv' q _ := by
    apply Prod.ext
    · change projIcc 0 1 zero_le_one (jj c (jj c q.1)) = q.1
      rw [jj_jj, projIcc_val]
    · change projIcc 0 1 zero_le_one (jj d (jj d q.2)) = q.2
      rw [jj_jj, projIcc_val]
  right_inv' z hz := by
    apply EuclideanQuadrant.ext
    change pt (jj c (projIcc 0 1 zero_le_one (jj c (z.1 0)) : ℝ))
      (jj d (projIcc 0 1 zero_le_one (jj d (z.1 1)) : ℝ)) = z.1
    rw [projIcc_of_mem _ (jj_mem ⟨z.2 0, hz.1.le⟩), projIcc_of_mem _ (jj_mem ⟨z.2 1, hz.2.le⟩),
      jj_jj, jj_jj]
    ext i
    fin_cases i <;> rfl
  open_source := by
    have hfst : Continuous fun q : Sq => jj c q.1 :=
      (continuous_jj c).comp (continuous_subtype_val.comp continuous_fst)
    have hsnd : Continuous fun q : Sq => jj d q.2 :=
      (continuous_jj d).comp (continuous_subtype_val.comp continuous_snd)
    exact (isOpen_lt hfst continuous_const).inter (isOpen_lt hsnd continuous_const)
  open_target := by
    have hcoord : ∀ i : Fin 2, Continuous fun z : EuclideanQuadrant 2 => z.1 i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact (isOpen_lt (hcoord 0) continuous_const).inter (isOpen_lt (hcoord 1) continuous_const)
  continuousOn_toFun := by
    have hfst : Continuous fun q : Sq => jj c q.1 :=
      (continuous_jj c).comp (continuous_subtype_val.comp continuous_fst)
    have hsnd : Continuous fun q : Sq => jj d q.2 :=
      (continuous_jj d).comp (continuous_subtype_val.comp continuous_snd)
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    exact continuous_pt hfst hsnd
  continuousOn_invFun := by
    have hcoord : ∀ i : Fin 2, Continuous fun z : EuclideanQuadrant 2 => z.1 i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    refine Continuous.continuousOn ?_
    refine Continuous.prodMk ?_ ?_
    · exact continuous_projIcc.comp ((continuous_jj c).comp (hcoord 0))
    · exact continuous_projIcc.comp ((continuous_jj d).comp (hcoord 1))

instance :
    ChartedSpace (EuclideanQuadrant 2) Sq where
  atlas := {e | ∃ c d, e = chartS c d}
  chartAt z := chartS (side z.1) (side z.2)
  mem_chart_source z := ⟨jj_side_lt z.1, jj_side_lt z.2⟩
  chart_mem_atlas z := ⟨side z.1, side z.2, rfl⟩

/-- The model with corners given by the quadrant `ℝ²₊`. -/
abbrev Q2 :=
  modelWithCornersEuclideanQuadrant 2

lemma contDiff_pt {u v : E2 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun y => pt (u y) (v y) := by
  refine contDiff_piLp' 2 ?_
  exact Fin.forall_fin_two.2 ⟨hu, hv⟩

lemma contDiff_coord (k : Fin 2) : ContDiff ℝ ∞ fun y : E2 => y k :=
  contDiff_piLp_apply 2

lemma contDiff_jj_jj (c d : Bool) : ContDiff ℝ ∞ fun r : ℝ => jj d (jj c r) := by
  rcases c with _ | _ <;> rcases d with _ | _ <;>
    simp only [jj, Bool.false_eq_true, if_false, if_true] <;> fun_prop

lemma mem_range_Q {y : E2} : y ∈ range Q2 ↔ ∀ k, 0 ≤ y k := by
  have hrange : range Q2 = range (Subtype.val : EuclideanQuadrant 2 → E2) := rfl
  rw [hrange, range_euclideanQuadrant]
  rfl

lemma Q_symm_val {y : E2} (hy : y ∈ range Q2) : (Q2.symm y).1 = y :=
  Q2.right_inv hy

lemma contDiffOn_of_eventuallyEq {u : E2 → E2} {A : Set E2} (hA : A ⊆ range Q2)
    (hu : ∀ z ∈ A, ∃ v : E2 → E2, ContDiff ℝ ∞ v ∧ u =ᶠ[𝓝[range Q2] z] v) :
    ContDiffOn ℝ ∞ u A := by
  intro y hy
  obtain ⟨v, hv, huv⟩ := hu y hy
  have hval : u y = v y := huv.eq_of_nhdsWithin (hA hy)
  exact hv.contDiffWithinAt.congr_of_eventuallyEq (nhdsWithin_mono _ hA huv) hval

/-- Near each point, a change of charts of the square acts on each coordinate separately, by a
composite of two maps `jj`. -/
lemma transS_eventuallyEq (c₁ c₂ d₁ d₂ : Bool) {z : E2} (hz : z ∈ range Q2)
    (hsrc : Q2.symm z ∈ (chartS c₁ c₂).target) :
    (Q2 ∘ (chartS d₁ d₂) ∘ (chartS c₁ c₂).symm ∘ Q2.symm) =ᶠ[𝓝[range Q2] z]
      fun y => pt (jj d₁ (jj c₁ (y 0))) (jj d₂ (jj c₂ (y 1))) := by
  have hnear : ∀ i : Fin 2, z i < 1 → ∀ᶠ y : E2 in 𝓝[range Q2] z, y i < 1 := fun i hi =>
    ((contDiff_coord i).continuous.tendsto z).mono_left nhdsWithin_le_nhds (Iio_mem_nhds hi)
  have hz0 : z 0 < 1 := by
    have hlt := hsrc.1
    rwa [Q_symm_val hz] at hlt
  have hz1 : z 1 < 1 := by
    have hlt := hsrc.2
    rwa [Q_symm_val hz] at hlt
  filter_upwards [hnear 0 hz0, hnear 1 hz1, self_mem_nhdsWithin] with y hy0 hy1 hyr
  have hpos := mem_range_Q.1 hyr
  change pt (jj d₁ (projIcc 0 1 zero_le_one (jj c₁ ((Q2.symm y).1 0)) : ℝ))
    (jj d₂ (projIcc 0 1 zero_le_one (jj c₂ ((Q2.symm y).1 1)) : ℝ)) = _
  rw [Q_symm_val hyr, projIcc_of_mem _ (jj_mem ⟨hpos 0, hy0.le⟩),
    projIcc_of_mem _ (jj_mem ⟨hpos 1, hy1.le⟩)]

instance :
    IsManifold Q2 ∞ Sq := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c₁, c₂, rfl⟩ ⟨d₁, d₂, rfl⟩
  refine contDiffOn_of_eventuallyEq inter_subset_right fun y hy => ?_
  rw [mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_source] at hy
  rw [mem_inter_iff, mem_preimage] at hy
  obtain ⟨⟨hsrc, -⟩, hyr⟩ := hy
  exact ⟨_, contDiff_pt ((contDiff_jj_jj c₁ d₁).comp (contDiff_coord 0))
    ((contDiff_jj_jj c₂ d₂).comp (contDiff_coord 1)),
    transS_eventuallyEq c₁ c₂ d₁ d₂ hyr hsrc⟩

instance :
    ChartedSpace (EuclideanQuadrant (0 + 2)) Sq :=
  inferInstanceAs
    (ChartedSpace (EuclideanQuadrant 2) Sq)

instance :
    IsManifold (modelWithCornersEuclideanQuadrant (0 + 2)) ∞ Sq :=
  inferInstanceAs
    (IsManifold Q2 ∞ Sq)

local notation "𝓑₀" =>
  ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)

/-- Tells which chart Mathlib uses at `u ∈ [0, 1]`: the right one (`true`) exactly when `u = 1`. -/
def sd (u : Seg) : Bool := decide ((1:ℝ) ≤ u)

/-- The two charts of `[0, 1]` in Mathlib: the left one for `false`, the right one for `true`. -/
def chI (d : Bool) : OpenPartialHomeomorph Seg (EuclideanHalfSpace 1) :=
  if d then IccRightChart 0 1 else IccLeftChart 0 1

lemma chartAt_Icc (u : Seg) : chartAt (EuclideanHalfSpace 1) u = chI (sd u) := by
  by_cases hu : (1:ℝ) ≤ u
  · rw [Icc_chartedSpaceChartAt_of_top_le hu]
    simp [chI, sd, hu]
  · rw [Icc_chartedSpaceChartAt_of_le_top (not_le.1 hu)]
    simp [chI, sd, hu]

lemma chI_source (d : Bool) (u : Seg) : u ∈ (chI d).source ↔ jj d u < 1 := by
  cases d
  · exact Iff.rfl
  · change (0:ℝ) < u ↔ 1 - (u : ℝ) < 1
    exact ⟨fun hu => by linarith, fun hu => by linarith⟩

lemma chI_symm_val (d : Bool) {z : EuclideanHalfSpace 1} (hz : z.1 0 ≤ 1) :
    (((chI d).symm z : Seg) : ℝ) = jj d (z.1 0) := by
  cases d with
  | false =>
    change ((IccLeftChart 0 1).symm z : ℝ) = z.1 0
    rw [IccLeftChart_symm_apply_of_le (by simpa using hz)]
    simp
  | true =>
    change ((IccRightChart 0 1).symm z : ℝ) = 1 - z.1 0
    rw [IccRightChart_symm_apply_of_le (by simpa using hz)]

lemma chI_target (d : Bool) (z : EuclideanHalfSpace 1) (hz : z ∈ (chI d).target) :
    z.1 0 ≤ 1 := by
  have hlt : z.1 0 < 1 - 0 := by
    cases d
    · exact hz
    · exact hz
  linarith

/-- The carrier `ℝ⁰ × [0, 1]` of `pt₊ × I`, the interval of `Cob(1)`. -/
abbrev Iv :=
  Ez × Seg

lemma chartAt_Iv (p : Iv) :
    chartAt (ModelProd Ez (EuclideanHalfSpace 1)) p =
      (OpenPartialHomeomorph.refl Ez).prod (chI (sd p.2)) := by
  rw [← chartAt_Icc p.2]
  rfl

instance : Subsingleton Ez :=
  Module.finrank_zero_iff.1 finrank_euclideanSpace_fin

/-- An edge of the square, with `endpt d` as the fixed coordinate: the horizontal edge
`t ↦ (t, endpt d)` if `c = false`, the vertical edge `t ↦ (endpt d, t)` if `c = true`. -/
def edge (c d : Bool) (q : Iv) : Sq := if c then (endpt d, q.2) else (q.2, endpt d)

lemma continuous_edge (c d : Bool) : Continuous (edge c d) := by
  cases c with
  | false => exact continuous_snd.prodMk continuous_const
  | true => exact continuous_const.prodMk continuous_snd

lemma injective_edge (c d : Bool) : Function.Injective (edge c d) := by
  rintro ⟨p, r⟩ ⟨p', r'⟩ heq
  refine Prod.ext (Subsingleton.elim p p') ?_
  cases c
  · have hr := congrArg Prod.fst heq
    exact hr
  · have hr := congrArg Prod.snd heq
    exact hr

/-- The chart of the square used around the image of `p` on an edge. -/
def edgeChart (c d : Bool) (p : Iv) : OpenPartialHomeomorph Sq (EuclideanQuadrant 2) :=
  if c then chartS d (sd p.2) else chartS (sd p.2) d

/-- The linear isomorphism `(ℝ⁰ × ℝ¹) × ℝ¹ ≅ ℝ²` that puts the direction along the edge in the
first coordinate if `c = false` and in the second if `c = true`. -/
def eqvE (c : Bool) : ((Ez × E1) × E1) ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun a => if c then pt (a.2 0) (a.1.2 0) else pt (a.1.2 0) (a.2 0)
    invFun := fun y => if c then ((0, pt1 (y 1)), pt1 (y 0)) else ((0, pt1 (y 0)), pt1 (y 1))
    map_add' := fun a a' => by cases c <;> (ext i; fin_cases i <;> rfl)
    map_smul' := fun r a => by cases c <;> (ext i; fin_cases i <;> rfl)
    left_inv := fun a => by
      cases c <;>
      refine Prod.ext (Prod.ext (Subsingleton.elim _ _) ?_) ?_ <;> ext i <;>
        rw [Subsingleton.elim i 0] <;> rfl
    right_inv := fun y => by cases c <;> (ext i; fin_cases i <;> rfl) }

lemma edge_written (c d : Bool) (p : Iv) {w : Ez × E1} (hw :
    w ∈ ((chartAt (ModelProd Ez (EuclideanHalfSpace 1)) p).extend 𝓑₀).target) :
    ((edgeChart c d p).extend Q2) (edge c d
      (((chartAt (ModelProd Ez (EuclideanHalfSpace 1)) p).extend 𝓑₀).symm w)) =
        eqvE c (w, 0) := by
  rw [OpenPartialHomeomorph.extend_target, mem_inter_iff, mem_preimage] at hw
  obtain ⟨htgt, a, rfl⟩ := hw
  rw [ModelWithCorners.left_inv, chartAt_Iv] at htgt
  rw [OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
    ModelWithCorners.left_inv, chartAt_Iv]
  have hlong : jj (sd p.2) ((chI (sd p.2)).symm a.2 : ℝ) = a.2.1 0 := by
    rw [chI_symm_val (sd p.2) (chI_target _ _ htgt.2), jj_jj]
  have hend : jj d (endpt d) = 0 := by rw [jj_endpt]
  cases c with
  | false =>
    have key := congrArg₂ pt hlong hend
    exact key
  | true =>
    have key := congrArg₂ pt hend hlong
    exact key

lemma isSmoothEmbedding_edge (c d : Bool) :
    IsSmoothEmbedding 𝓑₀ Q2 ∞ (edge c d) := by
  have hclosed := (continuous_edge c d).isClosedEmbedding (injective_edge c d)
  refine ⟨?_, hclosed.isEmbedding⟩
  refine ⟨E1, inferInstance, inferInstance, fun p => ?_⟩
  have hmaps : ∀ q : Iv, q.2 ∈ (chI (sd p.2)).source →
      edge c d q ∈ (edgeChart c d p).source := by
    intro q hq
    have hlong : jj (sd p.2) q.2 < 1 := (chI_source _ _).1 hq
    have hend : jj d (endpt d) < 1 := by
      rw [jj_endpt]
      exact one_pos
    cases c
    · exact ⟨hlong, hend⟩
    · exact ⟨hend, hlong⟩
  refine IsImmersionAtOfComplement.mk_of_charts
    (eqvE c) (chartAt _ p) (edgeChart c d p) (mem_chart_source _ p) ?_
    (IsManifold.chart_mem_maximalAtlas p) ?_ ?_ fun w hw => ?_
  · have hp := mem_chart_source (ModelProd Ez (EuclideanHalfSpace 1)) p
    rw [chartAt_Iv] at hp
    exact hmaps p hp.2
  · cases c <;> exact IsManifold.subset_maximalAtlas ⟨_, _, rfl⟩
  · intro q hq
    rw [chartAt_Iv] at hq
    exact hmaps q hq.2
  · exact edge_written c d p hw

/-- The slope of `jj c`: `1` for `false`, `-1` for `true`. -/
private def sgnB (c : Bool) : ℝ := if c then -1 else 1

private lemma sgnB_sq (c : Bool) : sgnB c * sgnB c = 1 := by
  rcases c with _ | _ <;> norm_num [sgnB]

private lemma sgnB_ne_zero (c : Bool) : sgnB c ≠ 0 := by
  intro h0
  have hone := sgnB_sq c
  simp only [h0, mul_zero, zero_ne_one] at hone

private lemma jj_jj_eq (d c : Bool) (r : ℝ) :
    jj d (jj c r) = jj d (jj c 0) + sgnB d * sgnB c * r := by
  have haff : ∀ (k : Bool) (s : ℝ), jj k s = jj k 0 + sgnB k * s := by
    intro k s
    cases k <;> simp only [jj, sgnB, Bool.false_eq_true, if_false, if_true] <;> ring
  linear_combination haff d (jj c r) - haff d (jj c 0) + sgnB d * haff c r

private lemma sgnIcc_eq (u : Seg) : sgnIcc u = sgnB (sd u) := by
  rw [sgnIcc, one_Icc_coord]
  by_cases hu : (1:ℝ) ≤ u
  · rw [if_neg (not_lt.2 hu), sd, decide_eq_true hu]
    rfl
  · rw [if_pos (not_le.1 hu), sd, decide_eq_false hu]
    rfl

/-- The diagonal endomorphism of `ℝ²` with entries `a` and `b`. -/
private def diagL (a b : ℝ) : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => pt (a * y 0) (b * y 1)
    map_add' := fun y z => PiLp.ext <| Fin.forall_fin_two.2
      ⟨mul_add a (y 0) (z 0), mul_add b (y 1) (z 1)⟩
    map_smul' := fun r y => PiLp.ext <| Fin.forall_fin_two.2
      ⟨mul_left_comm a r (y 0), mul_left_comm b r (y 1)⟩ }

private lemma diagL_apply (a b : ℝ) (y : E2) : diagL a b y = pt (a * y 0) (b * y 1) := rfl

private lemma hasFDerivAt_jj_jj (c₁ c₂ d₁ d₂ : Bool) (z : E2) :
    HasFDerivAt (fun y : E2 => pt (jj d₁ (jj c₁ (y 0))) (jj d₂ (jj c₂ (y 1))))
      (diagL (sgnB d₁ * sgnB c₁) (sgnB d₂ * sgnB c₂)) z := by
  have haff : HasFDerivAt (fun y : E2 => pt (jj d₁ (jj c₁ 0)) (jj d₂ (jj c₂ 0)) +
      diagL (sgnB d₁ * sgnB c₁) (sgnB d₂ * sgnB c₂) y)
      (diagL (sgnB d₁ * sgnB c₁) (sgnB d₂ * sgnB c₂)) z :=
    (diagL (sgnB d₁ * sgnB c₁) (sgnB d₂ * sgnB c₂)).hasFDerivAt.const_add _
  refine haff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  exact PiLp.ext (Fin.forall_fin_two.2 ⟨jj_jj_eq d₁ c₁ (y 0), jj_jj_eq d₂ c₂ (y 1)⟩)

private lemma fderivWithin_S (c₁ c₂ d₁ d₂ : Bool) {z : E2} (hz : z ∈ range Q2)
    (hsrc : Q2.symm z ∈ (chartS c₁ c₂).target) :
    fderivWithin ℝ (Q2 ∘ (chartS d₁ d₂) ∘ (chartS c₁ c₂).symm ∘ Q2.symm) (range Q2) z =
      diagL (sgnB d₁ * sgnB c₁) (sgnB d₂ * sgnB c₂) := by
  have hev := transS_eventuallyEq c₁ c₂ d₁ d₂ hz hsrc
  have hder := (hasFDerivAt_jj_jj c₁ c₂ d₁ d₂ z).hasFDerivWithinAt.congr_of_eventuallyEq hev
    (hev.eq_of_nhdsWithin hz)
  exact hder.fderivWithin (Q2.uniqueDiffOn z hz)

private lemma trivialization_S (q₀ q : Sq) (w : E2) :
    (trivializationAt E2 (TangentSpace Q2 : Sq → Type) q₀ (⟨q, w⟩ : TangentBundle Q2 Sq)).2 =
      diagL (sgnB (side q₀.1) * sgnB (side q.1)) (sgnB (side q₀.2) * sgnB (side q.2)) w := by
  have htgt : Q2.symm (Q2 (chartS (side q.1) (side q.2) q)) ∈
      (chartS (side q.1) (side q.2)).target := by
    rw [ModelWithCorners.left_inv]
    exact (chartS (side q.1) (side q.2)).map_source ⟨jj_side_lt q.1, jj_side_lt q.2⟩
  have hder := fderivWithin_S (side q.1) (side q.2) (side q₀.1) (side q₀.2)
    (z := Q2 (chartS (side q.1) (side q.2) q)) (mem_range_self _) htgt
  rw [TangentBundle.trivializationAt_apply]
  exact DFunLike.congr_fun hder w

/-- The canonical basis of `ℝ²`. -/
private def bE : Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

private lemma bE_zero : bE 0 = pt 1 0 := by
  rw [bE, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> first | rfl | simp

private lemma bE_one : bE 1 = pt 0 1 := by
  rw [bE, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> first | rfl | simp

private lemma bE_det (b : Basis (Fin 2) ℝ E2) :
    bE.det b = b 0 0 * b 1 1 - b 1 0 * b 0 1 := by
  have hentry : ∀ i j : Fin 2, bE.toMatrix b i j = b j i := by
    intro i j
    simp only [Basis.toMatrix_apply, bE, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [hentry]

private lemma orientation_eq_neg_iff {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis (Fin n) ℝ V) (o : Orientation ℝ V (Fin n)) :
    b.orientation = -o ↔ ¬b.orientation = o := by
  have := Module.Finite.of_basis b
  have hcases := Orientation.eq_or_eq_neg b.orientation o (Module.finrank_eq_card_basis b).symm
  refine ⟨fun hminus hplus => ?_, fun hne => hcases.resolve_left hne⟩
  exact Module.Ray.ne_neg_self o (hplus.symm.trans hminus)

/-- For `ε = ±1`, a basis of `ℝ²` represents the orientation `ε [bE]` exactly when `ε` times its
determinant is positive. -/
private lemma orientation_eq_ite_iff₂ (b : Basis (Fin 2) ℝ E2) {ε : ℝ} (hsq : ε * ε = 1) :
    b.orientation = (if 0 < ε then bE.orientation else -bE.orientation) ↔
      0 < ε * bE.det b := by
  have hplus : b.orientation = bE.orientation ↔ 0 < bE.det b := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos]
  by_cases hε : 0 < ε
  · rw [if_pos hε, hplus, mul_pos_iff_of_pos_left hε]
  · have hneg : ε < 0 := lt_of_le_of_ne (not_lt.1 hε) fun h0 => by
      simp only [h0, mul_zero, zero_ne_one] at hsq
    have hdet : bE.det b ≠ 0 := (bE.isUnit_det b).ne_zero
    rw [if_neg hε, orientation_eq_neg_iff, hplus, not_lt]
    exact ⟨fun hle => mul_pos_of_neg_of_neg hneg (lt_of_le_of_ne hle hdet),
      fun hp => not_lt.1 fun hd => lt_asymm hp (mul_neg_of_neg_of_pos hneg hd)⟩

/-- Whether the chart of the square at `q` preserves (`1`) or reverses (`-1`) the orientation given
by `(∂/∂x, ∂/∂y)`. -/
private def squareSign (q : Sq) : ℝ := sgnB (side q.1) * sgnB (side q.2)

private lemma squareSign_sq (q : Sq) : squareSign q * squareSign q = 1 := by
  rw [squareSign]
  linear_combination sgnB (side q.2) * sgnB (side q.2) * sgnB_sq (side q.1) +
    sgnB_sq (side q.2)

/-- The coordinates of `(∂/∂x, ∂/∂y)` in the chart of the square at `q`, as a basis of `ℝ²`. -/
private def squareBasis (q : Sq) : Basis (Fin 2) ℝ E2 :=
  bE.unitsSMul fun i => Units.mk0 (sgnB (![side q.1, side q.2] i)) (sgnB_ne_zero _)

private lemma squareBasis_zero (q : Sq) : squareBasis q 0 = pt (sgnB (side q.1)) 0 := by
  rw [squareBasis, Basis.unitsSMul_apply, bE_zero, Units.smul_def, Units.val_mk0]
  exact PiLp.ext (Fin.forall_fin_two.2
    ⟨mul_one (sgnB (side q.1)), mul_zero (sgnB (side q.1))⟩)

private lemma squareBasis_one (q : Sq) : squareBasis q 1 = pt 0 (sgnB (side q.2)) := by
  rw [squareBasis, Basis.unitsSMul_apply, bE_one, Units.smul_def, Units.val_mk0]
  exact PiLp.ext (Fin.forall_fin_two.2
    ⟨mul_zero (sgnB (side q.2)), mul_one (sgnB (side q.2))⟩)

private lemma squareBasis_det (q : Sq) : bE.det (squareBasis q) = squareSign q := by
  rw [bE_det, squareBasis_zero, squareBasis_one]
  simp only [pt_zero, pt_one, squareSign]
  ring

private lemma diagL_squareBasis (q₀ q : Sq) : ∀ i : Fin 2,
    diagL (sgnB (side q₀.1) * sgnB (side q.1)) (sgnB (side q₀.2) * sgnB (side q.2))
      (squareBasis q i) = squareBasis q₀ i := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    simp only [squareBasis_zero, squareBasis_one, diagL_apply, pt_zero, pt_one, mul_assoc,
      sgnB_sq, mul_one, mul_zero]

/-- The vector fields `∂/∂x` (`i = 0`) and `∂/∂y` (`i = 1`) on the square. -/
private def squareFrame (i : Fin 2) (q : Sq) : TangentBundle Q2 Sq := ⟨q, squareBasis q i⟩

private lemma continuous_squareFrame (i : Fin 2) : Continuous (squareFrame i) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  have hconst : ∀ q, (trivializationAt E2 (TangentSpace Q2 : Sq → Type) (squareFrame i q₀).proj
      (squareFrame i q)).2 = squareBasis q₀ i := by
    intro q
    exact (trivialization_S q₀ q (squareBasis q i)).trans (diagL_squareBasis q₀ q i)
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨?_, ?_⟩
  · change ContinuousAt (fun q : Sq => q) q₀
    exact continuousAt_id
  · simp only [hconst]
    exact continuousAt_const

/-- The usual orientation of the square `[0, 1]²`, for which `(∂/∂x, ∂/∂y)` is a positive frame at
every point. -/
def squareOrientation : TangentOrientation Q2 Sq 2 where
  toFun q := if 0 < squareSign q then bE.orientation else -bE.orientation
  exists_frame _ :=
    ⟨univ, Filter.univ_mem, squareFrame,
      fun i => (continuous_squareFrame i).continuousOn, true,
      fun q _ => ⟨squareBasis q, fun _ => ⟨rfl, rfl⟩,
        iff_of_true ((orientation_eq_ite_iff₂ (squareBasis q) (squareSign_sq q)).2 (by
          rw [squareBasis_det, squareSign_sq]
          exact zero_lt_one)) rfl⟩⟩

/-- The linear map `ℝ⁰ × ℝ¹ → ℝ²` onto the first axis that scales by `r`. -/
private def edgeL (r : ℝ) : (Ez × E1) →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => pt (r * w.2 0) 0
    map_add' := fun w w' => PiLp.ext <| Fin.forall_fin_two.2
      ⟨mul_add r (w.2 0) (w'.2 0), (add_zero (0:ℝ)).symm⟩
    map_smul' := fun s w => PiLp.ext <| Fin.forall_fin_two.2
      ⟨mul_left_comm r s (w.2 0), (mul_zero s).symm⟩ }

private lemma basis_coord_neg (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (h0 : WithLp.ofLp (b 0) 1 = 0) (h1 : WithLp.ofLp (b 1) 1 ≤ 0) :
    WithLp.ofLp (b 1) 1 < 0 := by
  refine lt_of_le_of_ne h1 fun hzero => (bE.isUnit_det b).ne_zero ?_
  have hfst : b 0 1 = 0 := h0
  have hsnd : b 1 1 = 0 := hzero
  rw [bE_det, hfst, hsnd]
  ring

/-- If the first vector of a basis is tangent to a horizontal edge and the second does not point
inwards, then the second points strictly outwards. -/
private lemma outward_neg_of_edge (b : Module.Basis (Fin 2) ℝ E2) (w : Ez × E1) {r : ℝ}
    {L : (Ez × E1) →L[ℝ] E2} (hL : L = edgeL r) (h0 : b 0 = L w)
    (h1 : WithLp.ofLp (b 1) 1 ≤ 0) : WithLp.ofLp (b 1) 1 < 0 := by
  refine basis_coord_neg b ?_ h1
  rw [h0, hL]
  rfl

private lemma chI_target_lt (d : Bool) (z : EuclideanHalfSpace 1) (hz : z ∈ (chI d).target) :
    z.1 0 < 1 := by
  have hlt : z.1 0 < 1 - 0 := by
    cases d <;> exact hz
  rwa [sub_zero] at hlt

private lemma hasMFDerivAt_edge (d : Bool) (p : Iv) :
    HasMFDerivAt 𝓑₀ Q2 (edge false d) p (edgeL (sgnB (side p.2) * sgnB (sd p.2))) := by
  -- In charts the edge is an affine map.
  have hread : ∀ w : Ez × E1, w ∈ range 𝓑₀ → w.2 0 ≤ 1 →
      writtenInExtChartAt 𝓑₀ Q2 p (edge false d) w =
        pt (jj (side p.2) (jj (sd p.2) 0)) 0 + edgeL (sgnB (side p.2) * sgnB (sd p.2)) w := by
    rintro _ ⟨a, rfl⟩ ha
    have hlong := chI_symm_val (sd p.2) (z := a.2) ha
    change ((chartS (side p.2) (side (endpt d))) (edge false d
      ((chartAt (ModelProd Ez (EuclideanHalfSpace 1)) p).symm ((𝓑₀).symm (𝓑₀ a))))).1 = _
    rw [ModelWithCorners.left_inv, chartAt_Iv]
    change pt (jj (side p.2) ((chI (sd p.2)).symm a.2 : ℝ)) (jj (side (endpt d)) (endpt d)) = _
    rw [hlong, side_endpt, jj_endpt]
    exact PiLp.ext (Fin.forall_fin_two.2
      ⟨jj_jj_eq (side p.2) (sd p.2) (a.2.1 0), (add_zero (0:ℝ)).symm⟩)
  have hchart : (chartAt (EuclideanHalfSpace 1) p.2 p.2).1 0 < 1 := by
    have htgt := mem_chart_target (EuclideanHalfSpace 1) p.2
    rw [chartAt_Icc] at htgt ⊢
    exact chI_target_lt _ _ htgt
  have hp : (extChartAt 𝓑₀ p p).2 0 < 1 := hchart
  have hcoord : Continuous fun w : Ez × E1 => w.2 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_snd
  have hnear : ∀ᶠ w : Ez × E1 in 𝓝[range 𝓑₀] (extChartAt 𝓑₀ p p), w.2 0 < 1 :=
    (hcoord.tendsto _).mono_left nhdsWithin_le_nhds (Iio_mem_nhds hp)
  have haff : HasFDerivWithinAt (fun w : Ez × E1 => pt (jj (side p.2) (jj (sd p.2) 0)) 0 +
      edgeL (sgnB (side p.2) * sgnB (sd p.2)) w) (edgeL (sgnB (side p.2) * sgnB (sd p.2)))
      (range 𝓑₀) (extChartAt 𝓑₀ p p) :=
    ((edgeL (sgnB (side p.2) * sgnB (sd p.2))).hasFDerivAt.const_add _).hasFDerivWithinAt
  have hder : HasFDerivWithinAt (writtenInExtChartAt 𝓑₀ Q2 p (edge false d))
      (edgeL (sgnB (side p.2) * sgnB (sd p.2))) (range 𝓑₀) (extChartAt 𝓑₀ p p) := by
    refine haff.congr_of_eventuallyEq ?_
      (hread _ ⟨chartAt (ModelProd Ez (EuclideanHalfSpace 1)) p p, rfl⟩ hp.le)
    filter_upwards [hnear, self_mem_nhdsWithin] with w hlt hw
    exact hread w hw hlt.le
  exact ⟨(continuous_edge false d).continuousAt, hder⟩

private lemma mfderiv_edge (d : Bool) (p : Iv) (w : Ez × E1) :
    (mfderiv 𝓑₀ Q2 (edge false d) p w : E2) =
      pt (sgnB (side p.2) * sgnB (sd p.2) * w.2 0) 0 :=
  DFunLike.congr_fun (hasMFDerivAt_edge d p).mfderiv w

private lemma squareOrientation_iff (d : Bool) (p : Iv) (b : Basis (Fin 2) ℝ E2)
    (a : Basis (Fin 1) ℝ (Ez × E1)) (hb : b 0 = mfderiv 𝓑₀ Q2 (edge false d) p (a 0))
    (hout : b 1 1 < 0) :
    b.orientation = squareOrientation.toFun (edge false d p) ↔
      0 < -sgnB d * (sgnIcc p.2 * WithLp.ofLp (a 0).2 0) := by
  have hfst : b 0 = pt (sgnB (side p.2) * sgnB (sd p.2) * WithLp.ofLp (a 0).2 0) 0 :=
    hb.trans (mfderiv_edge d p (a 0))
  have hsign : squareSign (edge false d p) = sgnB (side p.2) * sgnB d := by
    change sgnB (side p.2) * sgnB (side (endpt d)) = _
    rw [side_endpt]
  have hprod : squareSign (edge false d p) * bE.det b =
      -(b 1 1) * (-sgnB d * (sgnIcc p.2 * WithLp.ofLp (a 0).2 0)) := by
    rw [hsign, bE_det, hfst, pt_zero, pt_one, sgnIcc_eq]
    linear_combination (sgnB d * sgnB (sd p.2) * WithLp.ofLp (a 0).2 0 * b 1 1) *
      sgnB_sq (side p.2)
  refine (orientation_eq_ite_iff₂ b (squareSign_sq (edge false d p))).trans ?_
  rw [hprod]
  exact mul_pos_iff_of_pos_left (neg_pos.2 hout)

private lemma squareOrientation_bottom (p : Iv) (b : Basis (Fin 2) ℝ E2)
    (a : Basis (Fin 1) ℝ (Ez × E1)) (hb : b 0 = mfderiv 𝓑₀ Q2 (edge false false) p (a 0))
    (hout : b 1 1 < 0) :
    b.orientation = squareOrientation.toFun (edge false false p) ↔
      a.orientation = -intervalOrientation.toFun p := by
  have hcoord : WithLp.ofLp (a 0).2 0 ≠ 0 := by
    rw [← b₀_det]
    exact (b₀.isUnit_det a).ne_zero
  have hne : sgnIcc p.2 * WithLp.ofLp (a 0).2 0 ≠ 0 := mul_ne_zero (sgnIcc_ne_zero _) hcoord
  refine (squareOrientation_iff false p b a hb hout).trans (Iff.trans ?_
    ((not_congr (intervalOrientation_iff p a)).symm.trans
      (orientation_eq_neg_iff a (intervalOrientation.toFun p)).symm))
  rw [show sgnB false = 1 from rfl, neg_one_mul, neg_pos, not_lt]
  exact ⟨fun hlt => hlt.le, fun hle => lt_of_le_of_ne hle hne⟩

private lemma squareOrientation_top (p : Iv) (b : Basis (Fin 2) ℝ E2)
    (a : Basis (Fin 1) ℝ (Ez × E1)) (hb : b 0 = mfderiv 𝓑₀ Q2 (edge false true) p (a 0))
    (hout : b 1 1 < 0) :
    b.orientation = squareOrientation.toFun (edge false true p) ↔
      a.orientation = intervalOrientation.toFun p := by
  have htop := squareOrientation_iff true p b a hb hout
  rw [show sgnB true = -1 from rfl, neg_neg, one_mul] at htop
  exact htop.trans (intervalOrientation_iff p a).symm

/-- The point `u` of `[0, 1]` is one of the two endpoints. -/
def IsEnd (u : Seg) : Prop :=
  ∃ c, u = endpt c

attribute [local instance]
  Classical.propDecidable

lemma endpt_ne : endpt false ≠ endpt true :=
  fun heq => Bool.false_ne_true (endpt_injective heq)

lemma cornerIndex_S (q : Sq) :
    ChartedSpace.cornerIndex (m := 2) q =
      (if IsEnd q.1 then 1 else 0) + (if IsEnd q.2 then 1 else 0) := by
  have hleft : jj (side q.1) q.1 = 0 ↔ IsEnd q.1 := jj_side_eq_zero_iff q.1
  have hright : jj (side q.2) q.2 = 0 ↔ IsEnd q.2 := jj_side_eq_zero_iff q.2
  change (Finset.univ.filter fun k : Fin 2 =>
    (chartAt (EuclideanQuadrant 2) q q).1 k = 0).card = _
  rw [Finset.card_filter]
  rw [Fin.sum_univ_two]
  change (if jj (side q.1) q.1 = 0 then 1 else 0) +
    (if jj (side q.2) q.2 = 0 then 1 else 0) = _
  by_cases h1 : IsEnd q.1 <;> by_cases h2 : IsEnd q.2 <;> simp [h1, h2, hleft, hright]

lemma cornerIndex_eq_one (q : Sq) :
    ChartedSpace.cornerIndex (m := 2) q = 1 ↔ (IsEnd q.1 ↔ ¬IsEnd q.2) := by
  rw [cornerIndex_S]
  by_cases h2 : IsEnd q.2 <;> by_cases h1 : IsEnd q.1 <;> simp [h1, h2]

/-- The coordinate of `q` transverse to the edges of direction `c`. -/
def across (c : Bool) (q : Sq) : Seg :=
  if c then q.1 else q.2

/-- The coordinate of `q` that runs along the edges of direction `c`. -/
def along (c : Bool) (q : Sq) : Seg :=
  if c then q.2 else q.1

lemma continuous_across (c : Bool) :
    Continuous fun q : Sq => (across c q : ℝ) := by
  cases c
  · exact continuous_subtype_val.comp continuous_snd
  · exact continuous_subtype_val.comp continuous_fst

lemma continuous_along (c : Bool) :
    Continuous fun q : Sq => (along c q : ℝ) := by
  cases c
  · exact continuous_subtype_val.comp continuous_fst
  · exact continuous_subtype_val.comp continuous_snd

lemma across_edge (c d : Bool) (a : Iv) :
    across c (edge c d a) = endpt d := by
  cases c <;> rfl

lemma along_edge (c d : Bool) (a : Iv) :
    along c (edge c d a) = a.2 := by
  cases c <;> rfl

lemma cornerIndex_eq_one' (c : Bool) (q : Sq) :
    ChartedSpace.cornerIndex (m := 2) q = 1 ↔
      (IsEnd (across c q) ↔ ¬IsEnd (along c q)) := by
  rw [cornerIndex_eq_one]
  have hcomm : (IsEnd q.1 ↔ ¬IsEnd q.2) ↔ (IsEnd q.2 ↔ ¬IsEnd q.1) := iff_not_comm
  cases c
  · exact hcomm
  · exact Iff.rfl

/-- The edge with its corners: the transverse coordinate equals the endpoint `d`. -/
def cEdge (c d : Bool) : Set Sq :=
  {q | across c q = endpt d}

/-- The edge without its corners: the transverse coordinate equals the endpoint `d`, and the
coordinate along the edge lies in `(0, 1)`. -/
def oEdge (c d : Bool) : Set Sq :=
  {q | across c q = endpt d ∧ ¬IsEnd (along c q)}

lemma range_edge (c d : Bool) :
    range (edge c d) = cEdge c d := by
  apply Subset.antisymm
  · rintro _ ⟨a, rfl⟩
    exact across_edge c d a
  · intro q hq
    refine ⟨(0, along c q), ?_⟩
    cases c
    · exact Prod.ext rfl hq.symm
    · exact Prod.ext hq.symm rfl

lemma isClosed_cEdge (c d : Bool) :
    IsClosed (cEdge c d) := by
  rw [← range_edge]
  exact (isCompact_range (continuous_edge c d)).isClosed

lemma not_isEnd_iff (u : Seg) :
    ¬IsEnd u ↔ 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
  constructor
  · intro hu
    constructor
    · exact lt_of_le_of_ne u.2.1 fun h0 => hu ⟨false, Subtype.ext h0.symm⟩
    · exact lt_of_le_of_ne u.2.2 fun h1 => hu ⟨true, Subtype.ext h1⟩
  · rintro ⟨hpos, hlt⟩ ⟨k, rfl⟩
    cases k
    · exact lt_irrefl (0:ℝ) hpos
    · exact lt_irrefl (1:ℝ) hlt

/-- An edge as a path in the square, with the real parameter clamped to `[0, 1]`. -/
def edgePath (c d : Bool) (s : ℝ) : Sq :=
  edge c d (0, projIcc 0 1 zero_le_one s)

lemma continuous_edgePath (c d : Bool) :
    Continuous (edgePath c d) := by
  have hpar : Continuous fun s : ℝ => ((0 : Ez), projIcc (0 : ℝ) 1 zero_le_one s) :=
    continuous_const.prodMk continuous_projIcc
  exact (continuous_edge c d).comp hpar

lemma oEdge_eq (c d : Bool) :
    oEdge c d = edgePath c d '' Ioo 0 1 := by
  apply Subset.antisymm
  · rintro q ⟨hq, hin⟩
    have hclamp : projIcc 0 1 zero_le_one (along c q : ℝ) = along c q := projIcc_val _ _
    refine ⟨along c q, (not_isEnd_iff _).1 hin, ?_⟩
    cases c
    · exact Prod.ext hclamp hq.symm
    · exact Prod.ext hq.symm hclamp
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨across_edge c d _, (not_isEnd_iff _).2 ?_⟩
    rw [edgePath, along_edge]
    change (0 : ℝ) < (projIcc 0 1 zero_le_one s : ℝ) ∧
      (projIcc 0 1 zero_le_one s : ℝ) < 1
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
    exact hs

lemma cEdge_eq (c d : Bool) :
    cEdge c d = edgePath c d '' Icc 0 1 := by
  apply Subset.antisymm
  · intro q hq
    have hclamp : projIcc 0 1 zero_le_one (along c q : ℝ) = along c q := projIcc_val _ _
    refine ⟨along c q, (along c q).2, ?_⟩
    cases c
    · exact Prod.ext hclamp hq.symm
    · exact Prod.ext hq.symm hclamp
  · rintro _ ⟨s, -, rfl⟩
    exact across_edge c d _

lemma closure_oEdge (c d : Bool) :
    closure (oEdge c d) = cEdge c d := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hq => hq.1) (isClosed_cEdge c d)
  · have hcont := continuous_edgePath c d
    rw [cEdge_eq, oEdge_eq, ← closure_Ioo (zero_ne_one' ℝ)]
    exact image_closure_subset_closure_image hcont

/-- The point halfway along an edge. -/
def midEdge (c d : Bool) : Sq :=
  edgePath c d (1 / 2)

lemma midEdge_mem (c d : Bool) :
    midEdge c d ∈ oEdge c d := by
  rw [oEdge_eq]
  exact ⟨1 / 2, ⟨one_half_pos, one_half_lt_one⟩, rfl⟩

/-- The locus of the square where the corner index equals `1`. -/
def C1 : Set Sq :=
  {q | ChartedSpace.cornerIndex (m := 2) q = 1}

lemma oEdge_subset (c d : Bool) :
    oEdge c d ⊆ C1 := by
  rintro q ⟨hq, hin⟩
  exact (cornerIndex_eq_one' c q).2 (iff_of_true ⟨d, hq⟩ hin)

/-- An open set around the open edge that is disjoint from the other three open edges. -/
def nbhd (c d : Bool) : Set Sq :=
  {q | jj d (across c q) < along c q ∧ jj d (across c q) < 1 - along c q}

lemma isOpen_nbhd (c d : Bool) : IsOpen (nbhd c d) := by
  have hdist : Continuous fun q : Sq => jj d (across c q) :=
    (continuous_jj d).comp (continuous_across c)
  exact (isOpen_lt hdist (continuous_along c)).inter
    (isOpen_lt hdist (continuous_const.sub (continuous_along c)))

lemma C1_inter_nbhd (c d : Bool) :
    C1 ∩ nbhd c d ⊆ oEdge c d := by
  have hfar : ∀ k l : Bool, k ≠ l → jj l (endpt k) = 1 := by
    intro k l hkl
    rw [endpt_val, jj]
    cases k <;> cases l <;> simp at hkl ⊢
  rintro q ⟨hC, h1, h2⟩
  have hnonneg : 0 ≤ jj d (across c q) := (jj_mem (across c q).2).1
  have hin : ¬IsEnd (along c q) := by
    refine (not_isEnd_iff _).2 ⟨?_, ?_⟩
    · linarith
    · linarith
  obtain ⟨k, hk⟩ := ((cornerIndex_eq_one' c q).1 hC).2 hin
  refine ⟨?_, hin⟩
  by_cases hkd : k = d
  · rw [hk, hkd]
  · exfalso
    rw [hk, hfar k d hkd] at h1
    linarith [(along c q).2.2]

lemma C1_inter_cEdge (c d : Bool) :
    C1 ∩ cEdge c d ⊆ nbhd c d := by
  rintro q ⟨hC, hq⟩
  have hin := (not_isEnd_iff _).1 (((cornerIndex_eq_one' c q).1 hC).1 ⟨d, hq⟩)
  have hzero : jj d (across c q) = 0 := by
    rw [show across c q = endpt d from hq, jj_endpt]
  change jj d (across c q) < along c q ∧ jj d (across c q) < 1 - along c q
  rw [hzero]
  exact ⟨hin.1, sub_pos.2 hin.2⟩

lemma connectedComponentIn_oEdge (c d : Bool) {q : Sq} (hq : q ∈ oEdge c d) :
    connectedComponentIn C1 q = oEdge c d := by
  have hconn : IsPreconnected (oEdge c d) := by
    rw [oEdge_eq]
    exact isPreconnected_Ioo.image _ (continuous_edgePath c d).continuousOn
  have hC := connectedComponentIn_subset C1 q
  have hcover : connectedComponentIn C1 q ⊆ nbhd c d ∪ (cEdge c d)ᶜ := by
    intro z hz
    by_cases hzc : z ∈ cEdge c d
    · exact Or.inl (C1_inter_cEdge c d ⟨hC hz, hzc⟩)
    · exact Or.inr hzc
  have hdisj : connectedComponentIn C1 q ∩ (nbhd c d ∩ (cEdge c d)ᶜ) = ∅ := by
    apply subset_empty_iff.1
    rintro z ⟨hz, hzn, hzc⟩
    exact absurd (C1_inter_nbhd c d ⟨hC hz, hzn⟩).1 hzc
  apply Subset.antisymm
  · rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn _ _
      (isOpen_nbhd c d) (isClosed_cEdge c d).isOpen_compl hcover hdisj with hnear | haway
    · intro z hz
      exact C1_inter_nbhd c d ⟨hC hz, hnear hz⟩
    · have hself := mem_connectedComponentIn (oEdge_subset c d hq)
      exact absurd hq.1 (haway hself)
  · exact hconn.subset_connectedComponentIn hq (oEdge_subset c d)

lemma mem_oEdge_of_C1 {q : Sq} (hq : q ∈ C1) :
    ∃ c d, q ∈ oEdge c d := by
  have hiff := (cornerIndex_eq_one q).1 hq
  by_cases h1 : IsEnd q.1
  · have hin := hiff.1 h1
    obtain ⟨d, hd⟩ := h1
    exact ⟨true, d, hd, hin⟩
  · have h2 : IsEnd q.2 := not_not.1 fun hn => h1 (hiff.2 hn)
    obtain ⟨d, hd⟩ := h2
    exact ⟨false, d, hd, h1⟩

lemma connectedFaces_S :
    ChartedSpace.connectedFaces (m := 2) Sq =
      range fun s : Bool × Bool => cEdge s.1 s.2 := by
  have hface : ∀ (c d : Bool) (q : Sq), q ∈ oEdge c d →
      cEdge c d = closure (connectedComponentIn C1 q) := by
    intro c d q hq
    rw [connectedComponentIn_oEdge c d hq, closure_oEdge]
  ext F
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨c, d, hcd⟩ := mem_oEdge_of_C1 hq
    exact ⟨(c, d), hface c d q hcd⟩
  · rintro ⟨⟨c, d⟩, rfl⟩
    exact ⟨midEdge c d, oEdge_subset c d (midEdge_mem c d), hface c d _ (midEdge_mem c d)⟩

lemma midEdge_not_isEnd (c d : Bool) :
    ¬IsEnd (along c (midEdge c d)) :=
  (midEdge_mem c d).2

lemma mem_cEdge_midEdge {c d c' d' : Bool} (hmid : midEdge c d ∈ cEdge c' d') :
    c = c' ∧ d = d' := by
  have hswap : ∀ k l : Bool, k ≠ l → ∀ q : Sq, along k q = across l q := by
    intro k l hkl q
    cases k <;> cases l <;> (first | rfl | exact absurd rfl hkl)
  have hopen := midEdge_mem c d
  by_cases hc : c = c'
  · subst hc
    exact ⟨rfl, endpt_injective (hopen.1.symm.trans hmid)⟩
  · exact (hopen.2 ⟨d', (hswap c c' hc _).trans hmid⟩).elim

lemma injective_cEdge :
    Function.Injective fun s : Bool × Bool => cEdge s.1 s.2 := by
  rintro ⟨c, d⟩ ⟨c', d'⟩ h
  have hsame : cEdge c d = cEdge c' d' := h
  have hmid : midEdge c d ∈ cEdge c' d' := by
    rw [← hsame]
    exact (midEdge_mem c d).1
  have hpair := mem_cEdge_midEdge hmid
  rw [hpair.1, hpair.2]

lemma sum_cEdge (c : Bool) (q : Sq) :
    (if q ∈ cEdge c true then 1 else 0) + (if q ∈ cEdge c false then 1 else 0) =
      if IsEnd (across c q) then 1 else 0 := by
  by_cases hq : IsEnd (across c q)
  · obtain ⟨k, hk⟩ := id hq
    cases k
    · have hin : q ∈ cEdge c false := hk
      have hout : q ∉ cEdge c true :=
        fun h : across c q = endpt true => endpt_ne (hk.symm.trans h)
      rw [if_neg hout, if_pos hin, if_pos hq]
    · have hin : q ∈ cEdge c true := hk
      have hout : q ∉ cEdge c false :=
        fun h : across c q = endpt false => endpt_ne (h.symm.trans hk)
      rw [if_pos hin, if_neg hout, if_pos hq]
  · have hout : ∀ k, q ∉ cEdge c k := fun k h => hq ⟨k, h⟩
    rw [if_neg (hout true), if_neg (hout false), if_neg hq]

lemma encard_connectedFaces_S (q : Sq) :
    {F ∈ ChartedSpace.connectedFaces (m := 2) Sq | q ∈ F}.encard =
      ChartedSpace.cornerIndex (m := 2) q := by
  rw [connectedFaces_S]
  have hfaces : {F ∈ range (fun s : Bool × Bool => cEdge s.1 s.2) | q ∈ F} =
      (fun s : Bool × Bool => cEdge s.1 s.2) ''
        ↑(Finset.univ.filter fun s : Bool × Bool => q ∈ cEdge s.1 s.2) := by
    ext F
    simp only [mem_ofPred_eq, mem_range, mem_image, Finset.coe_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨s, rfl⟩, hs⟩
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, rfl⟩, hs⟩
  rw [hfaces, injective_cEdge.encard_image, Set.encard_coe_eq_coe_finsetCard]
  rw [cornerIndex_S, Finset.card_filter, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Nat.cast_inj]
  dsimp only
  rw [sum_cEdge, sum_cEdge]
  rfl

lemma chart_self_S (q : Sq) :
    (chartAt (EuclideanQuadrant 2) q q).1 =
      pt (jj (side q.1) q.1) (jj (side q.2) q.2) :=
  rfl

lemma mem_boundary_S (q : Sq) :
    q ∈ Q2.boundary Sq ↔ IsEnd q.1 ∨ IsEnd q.2 := by
  have hleft : jj (side q.1) q.1 = 0 ↔ IsEnd q.1 := jj_side_eq_zero_iff q.1
  have hright : jj (side q.2) q.2 = 0 ↔ IsEnd q.2 := jj_side_eq_zero_iff q.2
  have hrange : range Q2 = {y : E2 | ∀ k, 0 ≤ y k} := Set.ext fun _ => mem_range_Q
  rw [← hleft, ← hright]
  change extChartAt Q2 q q ∈ frontier (range Q2) ↔ _
  rw [Q2.isClosed_range.frontier_eq, hrange, interior_euclideanQuadrant]
  change pt (jj (side q.1) q.1) (jj (side q.2) q.2) ∈ _ ↔ _
  have ha : 0 ≤ jj (side q.1) q.1 := (jj_mem q.1.2).1
  have hb : 0 ≤ jj (side q.2) q.2 := (jj_mem q.2.2).1
  generalize jj (side q.1) q.1 = a at ha ⊢
  generalize jj (side q.2) q.2 = b at hb ⊢
  simp only [Fin.forall_fin_two, Set.mem_sdiff]
  constructor
  · rintro ⟨-, hint⟩
    by_contra hne
    obtain ⟨ha0, hb0⟩ := not_or.1 hne
    exact hint ⟨lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0)⟩
  · rintro (h0 | h0)
    · exact ⟨⟨ha, hb⟩, fun hpos => hpos.1.ne' h0⟩
    · exact ⟨⟨ha, hb⟩, fun hpos => hpos.2.ne' h0⟩

/-- The two faces of the square: `∂₀` consists of the horizontal edges, `∂₁` of the vertical
edges. -/
def face2 (i : Fin 2) : Set Sq :=
  cEdge (decide (i = 1)) false ∪ cEdge (decide (i = 1)) true

lemma mem_cEdge_pair (c : Bool) (q : Sq) :
    q ∈ cEdge c false ∪ cEdge c true ↔ IsEnd (across c q) := by
  constructor
  · rintro (hlow | hhigh)
    · exact ⟨false, hlow⟩
    · exact ⟨true, hhigh⟩
  · rintro ⟨k, hk⟩
    cases k
    · exact Or.inl hk
    · exact Or.inr hk

lemma disjoint_cEdge (c : Bool) :
    Disjoint (cEdge c false) (cEdge c true) :=
  Set.disjoint_left.2 fun _ hlow hhigh => endpt_ne (hlow.symm.trans hhigh)

lemma isFace_pair (c : Bool) :
    ChartedSpace.IsFace (m := 2) Sq (cEdge c false ∪ cEdge c true) := by
  have hapart := disjoint_cEdge c
  refine ⟨{cEdge c false, cEdge c true}, ?_, ?_, ?_⟩
  · rw [connectedFaces_S]
    rintro _ (rfl | rfl)
    · exact ⟨(c, false), rfl⟩
    · exact ⟨(c, true), rfl⟩
  · exact Set.pairwise_pair.2 fun _ => ⟨hapart, hapart.symm⟩
  · exact (sUnion_pair _ _).symm

lemma iUnion_face2 :
    ⋃ k, face2 k = Q2.boundary Sq := by
  ext q
  have hhor : q ∈ face2 0 ↔ IsEnd q.2 := mem_cEdge_pair false q
  have hver : q ∈ face2 1 ↔ IsEnd q.1 := mem_cEdge_pair true q
  rw [mem_boundary_S, mem_iUnion, Fin.exists_fin_two, hhor, hver]
  exact ⟨Or.symm, Or.symm⟩

lemma along_eq_across_not (c : Bool) (q : Sq) :
    along c q = across (!c) q := by
  cases c <;> rfl

lemma not_subset_inter_S (k l : Fin 2) (hkl : k ≠ l) :
    ∀ F ∈ ChartedSpace.connectedFaces (m := 2) Sq, ¬F ⊆ face2 k ∩ face2 l := by
  have hdec : ∀ i j : Fin 2, decide (i = 1) = decide (j = 1) → i = j := by decide
  rw [connectedFaces_S]
  rintro _ ⟨⟨c, d⟩, rfl⟩ hsub
  -- A face through the midpoint of an edge has the direction of that edge.
  have hdirection : ∀ i : Fin 2, midEdge c d ∈ face2 i → decide (i = 1) = c := by
    rintro i (hmid | hmid)
    · exact (mem_cEdge_midEdge hmid).1.symm
    · exact (mem_cEdge_midEdge hmid).1.symm
  have hboth := hsub (midEdge_mem c d).1
  exact hkl (hdec k l ((hdirection k hboth.1).trans (hdirection l hboth.2).symm))

lemma range_union_edge (k : Fin 2) :
    range (edge (decide (k = 1)) false) ∪ range (edge (decide (k = 1)) true) = face2 k := by
  rw [face2, range_edge, range_edge]

lemma disjoint_range_edge (c : Bool) :
    Disjoint (range (edge c false)) (range (edge c true)) := by
  rw [range_edge, range_edge]
  exact disjoint_cEdge c

/-- The `⟨2⟩`-manifold structure on `[0, 1]²` whose face `∂₀` is the pair of horizontal edges and
whose face `∂₁` is the pair of vertical edges. -/
def squareJanich :
    ChartedSpace.JanichStructure (m := 2) Sq 2 :=
  .ofNotSubsetInter (face := face2)
    (encard_connectedFaces := encard_connectedFaces_S) (isFace := fun _ => isFace_pair _)
    (iUnion_face := iUnion_face2) (not_subset_inter := not_subset_inter_S)

/-- For `d = 2`, the cylinder `U(id) = (pt₊ × I) × I`, a 2-bordism `pt₊ × I ⇒ pt₊ × I` over
`h₀ = h₁ = id`. Its underlying manifold is the square `[0, 1]²`. The face `∂₀ = ∂₀,in ⊔ ∂₀,out`
is made of the bottom edge `g₀(s) = (s, 0)`, which is the source interval, and the top edge
`g₁(s) = (s, 1)`, which is the target interval; the face `∂₁` is made of the left edge
`f₀(t) = (0, t)` and the right edge `f₁(t) = (1, t)`. This is the `Y_in × I²` of Schommer-Pries
for `Y_in = pt₊` and `h = id`.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis),
Definition 3.18 and §3.1.4, prose on `U`. -/
def cylinderTwisted : TwistedTwoBordism interval interval
    (OrientedDiffeomorph.refl positivePoint) (OrientedDiffeomorph.refl positivePoint) :=
  { S := Sq, faces := squareJanich,
    g₀ := edge false false, g₁ := edge false true,
    f₀ := edge true false, f₁ := edge true true,
    isSmoothEmbedding_g₀ :=
      isSmoothEmbedding_edge false false,
    isSmoothEmbedding_g₁ :=
      isSmoothEmbedding_edge false true,
    isSmoothEmbedding_f₀ :=
      isSmoothEmbedding_edge true false,
    isSmoothEmbedding_f₁ :=
      isSmoothEmbedding_edge true true,
    range_g :=
      ⟨range_union_edge 0, disjoint_range_edge false⟩,
    range_f :=
      ⟨range_union_edge 1, disjoint_range_edge true⟩,
    g₀_inclIn := fun _ => rfl, g₀_inclOut := fun _ => rfl,
    g₁_inclIn := fun _ => rfl, g₁_inclOut := fun _ => rfl,
    exists_orientation := ⟨squareOrientation,
      fun p b a hb hout _ => squareOrientation_bottom p b a (hb 0)
        (outward_neg_of_edge b (a 0) (hasMFDerivAt_edge false p).mfderiv (by exact hb 0)
          (hout 1 ((jj_side_eq_zero_iff (endpt false)).2 ⟨false, rfl⟩))),
      fun p b a hb hout _ => squareOrientation_top p b a (hb 0)
        (outward_neg_of_edge b (a 0) (hasMFDerivAt_edge true p).mfderiv (by exact hb 0)
          (hout 1 ((jj_side_eq_zero_iff (endpt true)).2 ⟨true, rfl⟩)))⟩ }

/-- The square underlying `U(id)` has a point, for instance the midpoint of its bottom edge. -/
theorem nonempty_cylinderTwisted :
    Nonempty cylinderTwisted.S :=
  Nonempty.intro (midEdge false false)

/-- The class of the cylinder as a square of `(Cob₂)₁`:
`U(id) = (id, id, [(pt₊ × I) × I]) : pt₊ × I → pt₊ × I`, for which both `S(U(id))` and `T(U(id))`
are `id`.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis),
Definition 3.18 and §3.1.4, prose on `U`, `S`, `T`. -/
def cylinderSquare :
    CobordismSquare interval interval :=
  { left := OrientedDiffeomorph.refl positivePoint, right := OrientedDiffeomorph.refl positivePoint,
    cls := cylinderTwisted.toClass }

end QT.Witnesses.Geometry.Manifold.Bordism.DoubleCategory

