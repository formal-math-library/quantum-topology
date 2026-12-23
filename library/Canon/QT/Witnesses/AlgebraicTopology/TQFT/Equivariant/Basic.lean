import Canon.AlgebraicTopology.TQFT.Equivariant.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Topology.Homeomorph.Lemmas

open Set Topology Module
open Manifold CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.Equivariant.Basic

open _root_.ClosedOrientedManifold

private instance :
    Fact ((0:ℝ) < 1) where
  out := zero_lt_one

private lemma fderivWithin_Icc_affine (u : Icc (0:ℝ) 1) (m k : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 1))
    (hg : EqOn g (fun r => (m + k * r) • EuclideanSpace.single 0 1) (Icc 0 1)) :
    WithLp.ofLp (fderivWithin ℝ g (Icc 0 1) u 1) 0 = k := by
  have hd : HasFDerivWithinAt g
      ((k • (1 : ℝ →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) (Icc 0 1) u := by
    have haff : HasFDerivWithinAt
        (fun r : ℝ => (m + k * r) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        ((k • (1 : ℝ →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) (Icc 0 1) u :=
      ((((hasFDerivAt_id (u : ℝ)).const_smul k).const_add m).smul_const _).hasFDerivWithinAt
    exact haff.congr (fun _ hr => hg hr) (hg u.2)
  rw [hd.fderivWithin ((uniqueDiffOn_Icc zero_lt_one) u u.2)]
  simp only [PiLp.smul_apply, PiLp.single_eq_same, ContinuousLinearMap.smulRight_apply,
    smul_apply, one_apply_eq_self, mul_one, smul_eq_mul, Fin.isValue]

private lemma one_Icc_coord (u : Icc (0:ℝ) 1) :
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) u) 0 = if (u : ℝ) < 1 then 1 else -1 := by
  have hdiff := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1)
    u.1 u.2).mdifferentiableWithinAt one_ne_zero
  change WithLp.ofLp (oneTangentSpaceIcc u) 0 = _
  rw [oneTangentSpaceIcc_def, hdiff.mfderivWithin]
  simp only [projIcc_val, mfld_simps]
  rcases lt_or_ge (u : ℝ) 1 with hlt | hge
  · rw [if_pos hlt, Icc_chartedSpaceChartAt_of_le_top hlt]
    refine fderivWithin_Icc_affine u 0 1 _ fun r hr => ?_
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [projIcc_of_mem _ hr, IccLeftChart_apply, modelWithCornersEuclideanHalfSpace,
      ModelWithCorners.mk_coe, Function.comp_apply, chartAt_self_eq, id_eq,
      OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
      PiLp.single_eq_same, PiLp.smul_apply, smul_eq_mul, sub_zero, zero_add, one_mul, mul_one,
      Fin.isValue]
  · rw [if_neg (not_lt.2 hge), Icc_chartedSpaceChartAt_of_top_le hge]
    refine fderivWithin_Icc_affine u 1 (-1) _ fun r hr => ?_
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [projIcc_of_mem _ hr, IccRightChart_apply, modelWithCornersEuclideanHalfSpace,
      ModelWithCorners.mk_coe, Function.comp_apply, chartAt_self_eq, id_eq,
      OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
      PiLp.single_eq_same, PiLp.smul_apply, smul_eq_mul, sub_eq_add_neg, neg_mul, one_mul,
      mul_one, Fin.isValue]

local notation "E₀" =>
  (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))

/-- The coordinate, in the preferred chart at `u ∈ [0, 1]`, of the unit tangent vector `1` that
Mathlib puts there; it is a sign. -/
private def sgnIcc (u : Icc (0:ℝ) 1) : ℝ :=
  WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) u) 0

private lemma sgnIcc_sq (u : Icc (0:ℝ) 1) :
    sgnIcc u * sgnIcc u = 1 := by
  have hval : sgnIcc u = if (u : ℝ) < 1 then 1 else -1 := one_Icc_coord u
  rw [hval]
  split_ifs <;> norm_num

private lemma one_Icc_eq (u : Icc (0:ℝ) 1) :
    (1 : TangentSpace (𝓡∂ 1) u) = sgnIcc u • EuclideanSpace.single 0 1 := by
  have hone : sgnIcc u *
      WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = sgnIcc u := by
    rw [PiLp.single_eq_same, mul_one]
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  exact hone.symm

private def b₀ :
    Basis (Fin 1) ℝ E₀ :=
  (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.prod
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    |>.reindex (finSumFinEquiv.trans (Equiv.refl _))

private lemma b₀_det (v : Basis (Fin 1) ℝ E₀) :
    b₀.det v = WithLp.ofLp (v 0).2 0 := by
  have hix : (finSumFinEquiv.trans (Equiv.refl (Fin (0 + 1)))).symm (0 : Fin 1) = Sum.inr 0 :=
    rfl
  rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
  simp only [b₀, Basis.repr_reindex_apply, Fin.default_eq_zero]
  rw [hix, Basis.prod_repr_inr]
  simp only [EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis_repr_apply]

/-- For `δ = ±1`, a basis of `E₀` represents `δ [b₀]` exactly when `δ` times its only coordinate
is positive. -/
private lemma orientation_eq_ite_iff (v : Basis (Fin 1) ℝ E₀) {δ : ℝ} (hδ : δ * δ = 1) :
    v.orientation = (if 0 < δ then b₀.orientation else -b₀.orientation) ↔
      0 < δ * WithLp.ofLp (v 0).2 0 := by
  have hsame : 0 < WithLp.ofLp (v 0).2 0 ↔ b₀.orientation = v.orientation := by
    rw [← b₀_det v, Basis.orientation_eq_iff_det_pos]
  have hne : WithLp.ofLp (v 0).2 0 ≠ 0 := fun h0 =>
    (b₀.isUnit_det v).ne_zero ((b₀_det v).trans h0)
  rcases mul_self_eq_one_iff.1 hδ with rfl | rfl
  · rw [if_pos (zero_lt_one : (0:ℝ) < 1), one_mul]
    exact eq_comm.trans hsame.symm
  · rw [if_neg (by norm_num : ¬(0:ℝ) < -1), neg_one_mul, neg_pos]
    have hfin := Module.Finite.of_basis v
    have hsign := Orientation.eq_or_eq_neg v.orientation b₀.orientation
      (Module.finrank_eq_card_basis v).symm
    constructor
    · intro hm
      refine lt_of_le_of_ne (not_lt.1 fun hX => ?_) hne
      exact Module.Ray.ne_neg_self b₀.orientation ((hsame.1 hX).trans hm)
    · intro hX
      exact hsign.resolve_left fun he => lt_asymm hX (hsame.2 he.symm)

local notation "𝓙" =>
  ModelWithCorners.prod (𝓡 0) 𝓘(ℝ, ℝ)
local notation "𝓚" =>
  ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)

/-- Over the points of `ℝ⁰ × [0, 1]`, the tangent vector to `ℝ⁰ × ℝ` with constant value
`(0, 1)`. -/
private def σ₀ (p : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) : TangentBundle 𝓙
    (EuclideanSpace ℝ (Fin 0) × ℝ) :=
  ⟨(p.1, p.2.val),
    ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ))⟩

private lemma continuous_σ₀ :
    Continuous σ₀ := by
  have hfib : ∀ p q, (trivializationAt (EuclideanSpace ℝ (Fin 0) × ℝ)
      (TangentSpace 𝓙) (σ₀ p).proj (σ₀ q)).2 = ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) := by
    intro p q
    rewrite [TangentBundle.trivializationAt_apply]
    simp only [σ₀, id, range_id, Prod.map_id, chartAt_self_eq, prodChartedSpace_chartAt,
      OpenPartialHomeomorph.extend, OpenPartialHomeomorph.refl_partialEquiv,
      OpenPartialHomeomorph.refl_prod_refl, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      PartialEquiv.refl_trans, PartialEquiv.refl_prod_refl, modelWithCornersSelf_coe,
      modelWithCornersSelf_partialEquiv, modelWithCorners_prod_coe,
      modelWithCorners_prod_toPartialEquiv, CompTriple.comp_eq, fderiv_id, fderivWithin_univ,
      ContinuousLinearMap.id_apply]
  refine continuous_iff_continuousAt.2 fun p => ?_
  rewrite [FiberBundle.continuousAt_totalSpace]
  refine ⟨?_, ?_⟩
  · exact (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  · simp only [hfib p]
    exact continuousAt_const

private def F₀ :
    EuclideanSpace ℝ (Fin 0) × ℝ → EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1 :=
  Prod.map id <| projIcc 0 1 zero_le_one

private lemma contMDiffOn_F₀ : ContMDiffOn 𝓙 𝓚 ∞ F₀ (univ ×ˢ Icc 0 1) := by
  have hfst : ContMDiffOn (𝓡 0) (𝓡 0) ∞ (id : EuclideanSpace ℝ (Fin 0) → _) univ :=
    contMDiffOn_id
  exact hfst.prodMap contMDiffOn_projIcc

private lemma uniqueMDiffOn_S :
    UniqueMDiffOn 𝓙 ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc (0:ℝ) 1) := by
  have hfst := uniqueMDiffOn_univ (I := 𝓡 0) (M := EuclideanSpace ℝ (Fin 0))
  exact hfst.prod (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn

/-- The section of the tangent bundle of `ℝ⁰ × [0, 1]` that frames it by the vector `(0, 1)`. -/
private def frame₀ (p : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    TangentBundle 𝓚 (EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :=
  tangentMapWithin 𝓙 𝓚 F₀ (univ ×ˢ Icc 0 1) (σ₀ p)

private lemma continuous_frame₀ : Continuous frame₀ := by
  have hmap := ContMDiffOn.continuousOn_tangentMapWithin contMDiffOn_F₀ (by norm_num)
    uniqueMDiffOn_S
  exact hmap.comp_continuous continuous_σ₀ fun p => ⟨mem_univ _, p.2.2⟩

private lemma frame₀_proj (p : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    (frame₀ p).proj = p :=
  Prod.ext rfl (projIcc_val zero_le_one p.2)

private lemma frame₀_snd (p : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    (frame₀ p).2 =
      ((0 : EuclideanSpace ℝ (Fin 0)),
        sgnIcc p.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    Module.finrank_zero_iff.1 finrank_euclideanSpace_fin
  have hdiff := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1)
    _ p.2.2).mdifferentiableWithinAt one_ne_zero
  change mfderivWithin 𝓙 𝓚 F₀ (univ ×ˢ Icc 0 1) (p.1, p.2.val)
    ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) = _
  rw [F₀, mfderivWithin_prodMap mdifferentiableWithinAt_id hdiff (uniqueMDiffWithinAt_univ _)
    ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn _ p.2.2)]
  refine Prod.ext ?_ ?_
  · exact Subsingleton.elim _ _
  · change mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) p.2.val 1 = _
    erw [mfderivWithin_projIcc_one p.2.2, one_Icc_eq, projIcc_val]
    rfl

private lemma sgnIcc_ne_zero (u : Icc (0:ℝ) 1) : sgnIcc u ≠ 0 := by
  intro hz
  have hmul := sgnIcc_sq u
  rw [hz, mul_zero] at hmul
  exact absurd hmul zero_ne_one

private lemma b₀_zero :
    b₀ 0 = ((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single 0 1) := by
  have hix : (finSumFinEquiv (m := 0) (n := 1)).symm 0 = Sum.inr 0 := rfl
  simp only [b₀, Basis.coe_reindex, Basis.prod_apply, OrthonormalBasis.coe_toBasis,
    LinearMap.coe_inl, LinearMap.coe_inr, Equiv.trans_refl, Function.comp_apply,
    Nat.reduceAdd, Fin.isValue]
  rw [hix, Sum.elim_inr, Function.comp_apply, EuclideanSpace.basisFun_apply]

/-- The one-vector basis of `E₀` given by `(0, 1)` times the sign of the tangent vector `1`
at `u`. -/
private def frameBasis (u : Icc (0:ℝ) 1) : Basis (Fin 1) ℝ E₀ :=
  b₀.unitsSMul fun _ => Units.mk0 (sgnIcc u) (sgnIcc_ne_zero u)

private lemma frameBasis_zero (u : Icc (0:ℝ) 1) :
    frameBasis u 0 = ((0 : EuclideanSpace ℝ (Fin 0)), sgnIcc u • EuclideanSpace.single 0 1) := by
  rw [frameBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, b₀_zero, Prod.smul_mk,
    smul_zero]

private lemma frameBasis_coord (u : Icc (0:ℝ) 1) :
    WithLp.ofLp (frameBasis u 0).2 0 = sgnIcc u := by
  rw [frameBasis_zero]
  change sgnIcc u * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = _
  rw [PiLp.single_eq_same, mul_one]

/-- `ℝ⁰ × [0, 1]` with its usual orientation, the one for which `(0, 1)` is a positive frame. -/
private def ivOrientation :
    TangentOrientation 𝓚 (EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) 1 where
  toFun q := if 0 < sgnIcc q.2 then b₀.orientation else -b₀.orientation
  exists_frame _ :=
    ⟨univ, Filter.univ_mem, fun _ => frame₀,
      fun _ => continuous_frame₀.continuousOn, true, fun q _ =>
        ⟨frameBasis q.2,
          fun i => ⟨frame₀_proj q, by
            rw [Subsingleton.elim i 0]
            exact (frameBasis_zero _).trans (frame₀_snd q).symm⟩,
          iff_of_true
            ((orientation_eq_ite_iff _ (sgnIcc_sq _)).2 (by
              rw [frameBasis_coord, sgnIcc_sq]
              exact one_pos))
            rfl⟩⟩

private lemma ivOrientation_iff (p : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1)
    (v : Basis (Fin 1) ℝ E₀) :
    v.orientation = ivOrientation.toFun p ↔ 0 < sgnIcc p.2 * WithLp.ofLp (v 0).2 0 :=
  orientation_eq_ite_iff v (sgnIcc_sq p.2)

private lemma sgnIcc_bot :
    sgnIcc (⊥ : Icc (0:ℝ) 1) = 1 := by
  have hb : ((⊥ : Icc (0:ℝ) 1) : ℝ) < 1 := zero_lt_one
  rw [sgnIcc, one_Icc_coord, if_pos hb]

private lemma sgnIcc_top :
    sgnIcc (⊤ : Icc (0:ℝ) 1) = -1 := by
  have ht : ¬((⊤ : Icc (0:ℝ) 1) : ℝ) < 1 := lt_irrefl 1
  rw [sgnIcc, one_Icc_coord, if_neg ht]

/-- The one-point manifold `ℝ⁰`, given the positive orientation. -/
def pointObj :
    ClosedOrientedManifold.{0} 0 where
  carrier :=
    EuclideanSpace ℝ (Fin 0)
  orientation :=
    { toFun := fun _ => positiveOrientation
      exists_frame := fun _ => by
        refine ⟨univ, Filter.univ_mem, fun j => j.elim0, fun j => j.elim0, true, fun y _ => ?_⟩
        have hE : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
          Module.finrank_zero_iff.1 finrank_euclideanSpace_fin
        have hT : Subsingleton (TangentSpace (𝓡 0) y) := hE
        refine ⟨Basis.empty _, fun j => j.elim0, ?_⟩
        exact iff_of_true (Basis.orientation_isEmpty _) rfl }

private instance :
    Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
  Module.finrank_zero_iff.1 finrank_euclideanSpace_fin

private lemma isSmoothEmbedding_end (u : Icc (0:ℝ) 1)
    (hu : (chartAt (EuclideanHalfSpace 1) u).extend (𝓡∂ 1) u = 0) :
    IsSmoothEmbedding (𝓡 0) 𝓚 ∞ (fun q : EuclideanSpace ℝ (Fin 0) => (q, u)) := by
  have hincl : Continuous (fun q : EuclideanSpace ℝ (Fin 0) => (q, u)) :=
    continuous_id.prodMk continuous_const
  exact ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun q =>
    IsImmersionAtOfComplement.mk_of_continuousAt hincl.continuousAt
      (ContinuousLinearEquiv.refl ℝ E₀) (chartAt _ q) (chartAt _ (q, u))
      (mem_chart_source _ _) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
      fun _ _ => Prod.ext (Subsingleton.elim _ _) hu, isEmbedding_prodMkLeft u⟩

private lemma extend_bot :
    (chartAt (EuclideanHalfSpace 1) (⊥ : Icc (0:ℝ) 1)).extend
      (𝓡∂ 1) ⊥ = 0 := by
  have hb : ((⊥ : Icc (0:ℝ) 1) : ℝ) < 1 := zero_lt_one
  rw [Icc_chartedSpaceChartAt_of_le_top hb]
  exact IccLeftChart_extend_bot

private lemma extend_top :
    (chartAt (EuclideanHalfSpace 1) (⊤ : Icc (0:ℝ) 1)).extend
      (𝓡∂ 1) ⊤ = 0 := by
  have ht : (1:ℝ) ≤ ((⊤ : Icc (0:ℝ) 1) : ℝ) := le_refl (1:ℝ)
  rw [Icc_chartedSpaceChartAt_of_top_le ht]
  exact IccRightChart_extend_top

/-- The cylinder `ℝ⁰ × [0, 1]`, regarded as a cobordism whose two ends are both the positive
point. -/
def interval :
    Cobordism pointObj pointObj where
  W :=
    EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1
  orientation := ivOrientation
  inclIn a := (a, ⊥)
  inclOut a := (a, ⊤)
  isSmoothEmbedding_inclIn :=
    isSmoothEmbedding_end ⊥ extend_bot
  isSmoothEmbedding_inclOut :=
    isSmoothEmbedding_end ⊤ extend_top
  disjoint_range := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha⟩ ⟨b, hb⟩
    -- comparing the second coordinates would give `1 = 0`
    have key := congrArg (fun q : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1 => (q.2 : ℝ))
      (hb.trans ha.symm)
    exact one_ne_zero key
  range_union := by
    rw [boundary_product]
    ext p
    constructor
    · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨mem_univ _, Or.inl rfl⟩
      · exact ⟨mem_univ _, Or.inr rfl⟩
    · obtain ⟨a, t⟩ := p
      rintro ⟨-, ht | ht⟩
      · have hbot : t = ⊥ := ht
        exact Or.inl ⟨a, Prod.ext rfl (show ⊥ = t from hbot.symm)⟩
      · have htop : t = ⊤ := ht
        exact Or.inr ⟨a, Prod.ext rfl (show ⊤ = t from htop.symm)⟩
  isBoundaryOrientation_in a c e _ hn := by
    refine iff_of_false (fun h => lt_asymm hn ?_) ?_
    · have hpos := (ivOrientation_iff _ c).1 h
      rw [sgnIcc_bot, one_mul] at hpos
      exact hpos
    · rw [Basis.orientation_isEmpty]
      exact Module.Ray.ne_neg_self _
  isBoundaryOrientation_out a v e _ hneg := by
    refine iff_of_true ?_ (Basis.orientation_isEmpty _)
    refine (ivOrientation_iff _ v).2 ?_
    rw [sgnIcc_top, neg_mul, one_mul]
    exact neg_pos.mpr hneg

/-- The cyclic group of order two, in multiplicative notation. -/
abbrev Z2 : Type :=
  Multiplicative (ZMod 2)

instance :
    TopologicalSpace Z2 :=
  ⊥

instance :
    DiscreteTopology Z2 where
  eq_bot := rfl

/-- The nontrivial element `σ` of `ℤ/2`. -/
def σ : Z2 :=
  Multiplicative.ofAdd 1

theorem σ_ne_one : σ ≠ 1 := by
  decide

/-- The positive point together with the trivial `ℤ/2`-torsor over it, an object
`(pt, pt × ℤ/2)` of `S_{ℤ/2}`. -/
def pointWithBundle :
    ClosedOrientedManifold.WithGBundle.{0} Z2 0 :=
  ⟨pointObj,
    PrincipalBundle.product Z2 pointObj⟩

/-- A representative of a morphism `(pt, ℤ/2) → (pt, ℤ/2)` in `S_{ℤ/2}`. The underlying cobordism
is `ℝ⁰ × [0, 1]` and its bundle is the product `[0, 1] × ℤ/2`. At the incoming end the torsor is
glued by `(y, k) ↦ ((y, 0), k)`; at the outgoing end it is glued through the gauge transformation
`(y, k) ↦ ((y, 1), σ k)`. -/
def intervalWithBundle :
    Cobordism.WithGBundle pointWithBundle pointWithBundle where
  toCobordism := interval
  bundle :=
    PrincipalBundle.product Z2 interval.W
  mapIn := ⟨fun q : pointObj × Z2 => (interval.inclIn q.1, q.2),
    (interval.isSmoothEmbedding_inclIn.isEmbedding.continuous.comp
      continuous_fst).prodMk continuous_snd⟩
  mapOut := ⟨fun q : pointObj × Z2 => (interval.inclOut q.1, σ * q.2),
    (interval.isSmoothEmbedding_inclOut.isEmbedding.continuous.comp
      continuous_fst).prodMk (continuous_const.mul continuous_snd)⟩
  proj_mapIn _ := rfl
  proj_mapOut _ := rfl
  mapIn_smul _ _ := rfl
  mapOut_smul k q := Prod.ext rfl
    (show σ * (q.2 * k.unop) = σ * q.2 * k.unop from (mul_assoc _ _ _).symm)

/-- The outgoing end of `intervalWithBundle` is glued in a twisted way: the point `(y, 1)` lands
at fibre coordinate `σ`, whereas the product gluing would leave it at `1`. -/
theorem intervalWithBundle_mapOut
    (q : pointObj) :
    (intervalWithBundle.mapOut (q, 1) : interval.W × Z2).2 = σ :=
  show σ * 1 = σ from mul_one σ

/-- The HQFT that sees nothing: each `A_M` is `K`, and every `f_#` and every `τ(W)` is the
identity map. -/
def trivialHQFT (X : Type) [TopologicalSpace X] (x : X) (n : ℕ) (K : Type) [CommRing K] :
    HQFT.{0} X x n K where
  space _ := ModuleCat.of K K
  act _ := LinearEquiv.refl K K
  τ _ := LinearMap.id
  projective _ :=
    inferInstanceAs (Module.Projective K K)
  finite _ :=
    inferInstanceAs (Module.Finite K K)
  act_comp _ _ _ _ := rfl
  act_isotopic _ _ _ := rfl
  tensorIso _ :=
    (TensorProduct.lid K K).symm
  tensorIso_natural := fun _ _ _ _ _ _ _ => by
    ext
    simp only [LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.comp_id,
      LinearMap.id_comp, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply]
  tensorIso_swap _ _ _ _ := by
    ext
    simp
  tensorIso_assoc _ _ _ _ _ _ _ := by
    ext
    simp
  unitIso := fun _ _ => LinearEquiv.refl K K
  tensorIso_unit_right _ _ _ _ := by
    ext
    simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.lid_symm_apply,
      TensorProduct.map_id, LinearMap.id_apply, TensorProduct.rid_tmul, one_smul]
  tensorIso_unit_left _ _ _ _ := by
    ext
    simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.lid_symm_apply,
      TensorProduct.map_id, LinearMap.id_apply, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  τ_natural _ := rfl
  τ_disjointUnion _ := by
    ext
    simp only [TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp,
      LinearEquiv.coe_coe, TensorProduct.lid_symm_apply]
  τ_gluing _ _ := rfl
  τ_cylinder _ := rfl
  τ_homotopy := fun _ _ _ _ _ _ _ _ _ => rfl

/-- The trivial HQFT with target a point, over `ℚ`: a `2`-dimensional TQFT, defined on closed
oriented `1`-manifolds. -/
def trivialTQFT :
    HQFT.TQFT.{0} 1 ℚ :=
  trivialHQFT PUnit PUnit.unit 1 ℚ

/-- The conjugation action `α : S₃ → Aut(ℚ[S₃])`, determined by `α_h (g) = h g h⁻¹` for `g ∈ S₃`,
where the group algebra carries its grading by group elements. -/
def conjActionPerm : GroupGrading.ConjAction
    (MonoidAlgebra.grade ℚ (A := ℚ) (Equiv.Perm (Fin 3))) :=
  ⟨(MonoidAlgebra.domCongrAut (R := ℚ) (A := ℚ)).comp
      MulAut.conj, by
    rintro k g _ ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply,
      MonoidAlgebra.domCongrAut_apply, MonoidAlgebra.domCongr_single, MulAut.conj_apply]⟩

/-- On the basis of group elements, `α_h` is conjugation by `h`. -/
theorem conjActionPerm_single (a b : Equiv.Perm (Fin 3)) :
    conjActionPerm.toMonoidHom a (MonoidAlgebra.single b 1) =
      MonoidAlgebra.single (a * b * a⁻¹) 1 := by
  simp only [conjActionPerm, Function.comp_apply, MonoidHom.coe_comp, MulAut.conj_apply,
    MonoidAlgebra.domCongrAut_apply, MonoidAlgebra.domCongr_single]

/-- The transposition `(0 1)` acts nontrivially, since `α_{(0 1)}` sends `(0 2)` to `(1 2)`. -/
theorem conjActionPerm_ne_one :
    conjActionPerm.toMonoidHom (Equiv.swap 0 1) ≠ 1 := by
  intro htriv
  have key := conjActionPerm_single (Equiv.swap 0 1) (Equiv.swap 0 2)
  rw [htriv, AlgEquiv.one_apply, MonoidAlgebra.single_left_inj one_ne_zero] at key
  exact absurd key (by decide)

end
  QT.Witnesses.AlgebraicTopology.TQFT.Equivariant.Basic
