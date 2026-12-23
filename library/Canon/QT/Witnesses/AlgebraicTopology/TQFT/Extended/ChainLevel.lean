import Canon.AlgebraicTopology.TQFT.Extended.ChainLevel
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open Set Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.ChainLevel

open ClosedOrientedManifold

instance : Fact ((0:ℝ) < 1) where
  out := one_pos

lemma fderivWithin_Icc_affine (x : Icc (0:ℝ) 1) (p m : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 1))
    (hg : EqOn g (fun r => (p + m * r) • EuclideanSpace.single 0 1) (Icc 0 1)) :
    WithLp.ofLp (fderivWithin ℝ g (Icc 0 1) x 1) 0 = m := by
  have haff : HasFDerivWithinAt
      (fun r : ℝ => (p + m * r) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      ((m • (1 : ℝ →L[ℝ] ℝ)).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (Icc 0 1) x :=
    ((((hasFDerivAt_id (x : ℝ)).const_smul m).const_add p).smul_const _).hasFDerivWithinAt
  have huniq : UniqueDiffWithinAt ℝ (Icc (0:ℝ) 1) (x : ℝ) :=
    uniqueDiffOn_Icc zero_lt_one x x.2
  have hder := (haff.congr (fun r hr => hg hr) (hg x.2)).fderivWithin huniq
  rw [hder]
  simp only [Fin.isValue, ContinuousLinearMap.smulRight_apply, smul_apply,
    one_apply_eq_self, smul_eq_mul, mul_one, PiLp.smul_apply,
    PiLp.single_eq_same]

lemma one_Icc_coord (x : Icc (0:ℝ) 1) :
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) x) 0 =
      if (x : ℝ) < 1 then 1 else -1 := by
  have hdiff := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1)
    x.1 x.2).mdifferentiableWithinAt one_ne_zero
  change WithLp.ofLp (oneTangentSpaceIcc x) 0 = _
  rw [oneTangentSpaceIcc_def, hdiff.mfderivWithin]
  simp only [projIcc_val, mfld_simps]
  split_ifs with hx
  -- Left chart: the coordinate is `r` itself.
  · rw [Icc_chartedSpaceChartAt_of_le_top hx]
    refine fderivWithin_Icc_affine x 0 1 _ fun r hr => ?_
    ext k
    rw [Subsingleton.elim k 0]
    simp only [modelWithCornersEuclideanHalfSpace, Fin.isValue,
      ModelWithCorners.mk_coe, Function.comp_apply, IccLeftChart_apply, sub_zero, one_mul,
      zero_add, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one,
      chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, projIcc_of_mem _ hr]
  -- Right chart: the coordinate is `1 - r`.
  · rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hx)]
    refine fderivWithin_Icc_affine x 1 (-1) _ fun r hr => ?_
    ext k
    rw [Subsingleton.elim k 0]
    simp only [modelWithCornersEuclideanHalfSpace, Fin.isValue,
      ModelWithCorners.mk_coe, Function.comp_apply, IccRightChart_apply, neg_mul, one_mul,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one,
      chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, projIcc_of_mem _ hr, sub_eq_add_neg]

local notation "E₀" =>
  (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))

/-- Mathlib's unit tangent vector `1` at a point `x` of `[0, 1]` has a single coordinate in the
preferred chart at `x`; this is that coordinate, which is `1` or `-1`. -/
def sgnIcc (x : Icc (0:ℝ) 1) : ℝ :=
  WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) x) 0

lemma sgnIcc_sq (x : Icc (0:ℝ) 1) :
    sgnIcc x * sgnIcc x = 1 := by
  rw [show sgnIcc x = if (x : ℝ) < 1 then 1 else -1 from one_Icc_coord x]
  split_ifs <;> norm_num

lemma one_Icc_eq (x : Icc (0:ℝ) 1) :
    (1 : TangentSpace (𝓡∂ 1) x) = sgnIcc x • EuclideanSpace.single 0 1 := by
  refine PiLp.ext fun k => ?_
  rw [Subsingleton.elim k 0]
  change sgnIcc x = sgnIcc x * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  rw [PiLp.single_eq_same, mul_one]

lemma eq_smul_one_Icc (x : Icc (0:ℝ) 1) (v : EuclideanSpace ℝ (Fin 1)) :
    v = (sgnIcc x * WithLp.ofLp v 0) • (1 : TangentSpace (𝓡∂ 1) x) := by
  refine PiLp.ext fun k => ?_
  rw [Subsingleton.elim k 0]
  change WithLp.ofLp v 0 = sgnIcc x * WithLp.ofLp v 0 * sgnIcc x
  rw [mul_right_comm, sgnIcc_sq, one_mul]

def b₀ : Basis (Fin 1) ℝ E₀ :=
  (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.prod
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis |>.reindex
    (finSumFinEquiv.trans (Equiv.refl _))

lemma b₀_det (u : Basis (Fin 1) ℝ E₀) :
    b₀.det u = WithLp.ofLp (u 0).2 0 := by
  have hinr :
      (finSumFinEquiv.trans (Equiv.refl (Fin (0 + 1)))).symm (0 : Fin 1) = Sum.inr 0 := rfl
  rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
  simp only [Fin.default_eq_zero, b₀, Basis.repr_reindex_apply]
  rw [hinr, Basis.prod_repr_inr]
  simp only [EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis_repr_apply]

/-- Let `s = ±1`. The orientation `s [b₀]` is the one given by a basis of `E₀` if and only if the
coordinate of the single basis vector becomes positive after multiplication by `s`. -/
lemma orientation_eq_ite_iff (u : Basis (Fin 1) ℝ E₀) {s : ℝ} (hs : s * s = 1) :
    u.orientation = (if 0 < s then b₀.orientation else -b₀.orientation) ↔
      0 < s * WithLp.ofLp (u 0).2 0 := by
  have hplus : u.orientation = b₀.orientation ↔ 0 < WithLp.ofLp (u 0).2 0 := by
    rw [← b₀_det u, eq_comm, Basis.orientation_eq_iff_det_pos]
  have hnz : WithLp.ofLp (u 0).2 0 ≠ 0 := fun h0 =>
    (b₀.isUnit_det u).ne_zero ((b₀_det u).trans h0)
  rcases lt_trichotomy s 0 with hlt | hzero | hgt
  · have hfin := Module.Finite.of_basis u
    have hray := Orientation.eq_or_eq_neg u.orientation
      b₀.orientation (Module.finrank_eq_card_basis u).symm
    rw [if_neg (lt_asymm hlt)]
    refine ⟨fun hu => ?_, fun hprod => ?_⟩
    · refine mul_pos_of_neg_of_neg hlt (lt_of_le_of_ne (not_lt.1 fun hx => ?_) hnz)
      refine Module.Ray.ne_neg_self b₀.orientation ?_
      exact (hplus.2 hx).symm.trans hu
    · refine hray.resolve_left fun hu => ?_
      exact lt_asymm hprod (mul_neg_of_neg_of_pos hlt (hplus.1 hu))
  · rw [hzero, mul_zero] at hs
    exact absurd hs zero_ne_one
  · rw [if_pos hgt, mul_pos_iff_of_pos_left hgt]
    exact hplus

/-- The self-map of `[0, 1]` with formula `x ↦ p + m x`. It has this meaning only for those `p`
and `m` that keep the values inside `[0, 1]`. -/
def affIcc (p m : ℝ) : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 :=
  projIcc 0 1 zero_le_one ∘ (fun r => p + m * r) ∘ Subtype.val

section affIcc

variable {a c : ℝ}
  (hstay : ∀ y ∈ Icc (0:ℝ) 1, a + c * y ∈ Icc (0:ℝ) 1)
include hstay

lemma affIcc_val (x : Icc (0:ℝ) 1) :
    (affIcc a c x : ℝ) = a + c * x := by
  change ((projIcc (0:ℝ) 1 zero_le_one (a + c * (x : ℝ)) : Icc (0:ℝ) 1) : ℝ) = _
  rw [projIcc_of_mem _ (hstay x x.2)]

lemma contMDiff_affIcc :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (affIcc a c) := by
  have hpoly : ContDiff ℝ ∞ (fun r : ℝ => a + c * r) :=
    contDiff_const.add <| contDiff_const.mul contDiff_id
  exact contMDiffOn_projIcc.comp_contMDiff
    (hpoly.contMDiff.comp contMDiff_subtypeVal_Icc) fun x => hstay x x.2

lemma mfderiv_affIcc (x : Icc (0:ℝ) 1) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (affIcc a c) x 1 =
      c • (1 : TangentSpace (𝓡∂ 1) (affIcc a c x)) := by
  have hpoly : ContDiff ℝ 1 (fun r : ℝ => a + c * r) :=
    contDiff_const.add <| contDiff_const.mul contDiff_id
  have hincl : ContMDiff (𝓡∂ 1) 𝓘(ℝ) 1 (fun z : Icc (0:ℝ) 1 => (z : ℝ)) :=
    contMDiff_subtypeVal_Icc
  have hcomp : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) ((fun r : ℝ => a + c * r) ∘ Subtype.val) x :=
    (hpoly.contMDiff.mdifferentiableAt one_ne_zero).comp _
      (hincl.mdifferentiableAt one_ne_zero)
  have hclamp := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1)
    _ (hstay x x.2)).mdifferentiableWithinAt one_ne_zero
  have hslope : (fderiv ℝ (fun r : ℝ => a + c * r) x) 1 = c • (1 : ℝ) := by
    rw [fderiv_const_add,
      fderiv_const_mul differentiableAt_id, fderiv_fun_id]
    simp only [ContinuousLinearMap.id_apply, smul_apply, mul_one, smul_eq_mul]
  -- Differentiate the composite from the outside in.
  rw [← mfderivWithin_univ, affIcc,
    mfderivWithin_comp (u := Icc (0:ℝ) 1) x hclamp hcomp.mdifferentiableWithinAt
      (fun y _ => show a + c * (y : ℝ) ∈ Icc (0:ℝ) 1 from hstay y y.2)
      (uniqueMDiffWithinAt_univ _),
    mfderivWithin_univ, ContinuousLinearMap.comp_apply,
    mfderiv_comp x (hpoly.contMDiff.mdifferentiableAt one_ne_zero)
      (hincl.mdifferentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, mfderiv_subtypeVal_Icc_one,
    mfderiv_eq_fderiv]
  erw [hslope, map_smul, mfderivWithin_projIcc_one (hstay x x.2)]

lemma mfderiv_affIcc_coord (x : Icc (0:ℝ) 1) (v : EuclideanSpace ℝ (Fin 1)) :
    WithLp.ofLp (mfderiv (𝓡∂ 1) (𝓡∂ 1) (affIcc a c) x v) 0 =
      c * sgnIcc x * sgnIcc (affIcc a c x) * WithLp.ofLp v 0 := by
  conv_lhs => rw [eq_smul_one_Icc x v]
  rw [map_smul, mfderiv_affIcc hstay x, smul_smul]
  change (sgnIcc x * WithLp.ofLp v 0 * c) * sgnIcc (affIcc a c x) = _
  ring

end affIcc

local notation "𝓙" =>
  ModelWithCorners.prod (𝓡 0) 𝓘(ℝ, ℝ)
local notation "𝓚" =>
  ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)

/-- The tangent vector `(0, 1)` of the ambient `ℝ⁰ × ℝ`, based at a given point of
`ℝ⁰ × [0, 1]`. -/
def σ₀ (q : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) : TangentBundle 𝓙
    (EuclideanSpace ℝ (Fin 0) × ℝ) :=
  ⟨(q.1, q.2.val),
    ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ))⟩

lemma continuous_σ₀ : Continuous σ₀ := continuous_iff_continuousAt.2 fun q => by
  -- The trivialization at `σ₀ q` sees a constant fibre component.
  have hfibre : ∀ r, (trivializationAt (EuclideanSpace ℝ (Fin 0) × ℝ)
      (TangentSpace 𝓙) (σ₀ q).proj (σ₀ r)).2 = ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) := by
    intro r
    rewrite [TangentBundle.trivializationAt_apply]
    simp only [OpenPartialHomeomorph.extend, σ₀, prodChartedSpace_chartAt,
      chartAt_self_eq, OpenPartialHomeomorph.refl_prod_refl,
      OpenPartialHomeomorph.refl_partialEquiv, modelWithCorners_prod_toPartialEquiv,
      modelWithCornersSelf_partialEquiv, PartialEquiv.refl_prod_refl, PartialEquiv.refl_trans,
      PartialEquiv.refl_coe, PartialEquiv.refl_symm, CompTriple.comp_eq,
      modelWithCorners_prod_coe, modelWithCornersSelf_coe, Prod.map_id, range_id, id,
      fderivWithin_univ, fderiv_id, ContinuousLinearMap.id_apply]
  rewrite [FiberBundle.continuousAt_totalSpace]
  refine ⟨?_, ?_⟩
  · exact (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousAt
  · simp only [hfibre]
    exact continuousAt_const

def F₀ : EuclideanSpace ℝ (Fin 0) × ℝ →
    EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1 :=
  Prod.map id <| projIcc 0 1 zero_le_one

lemma contMDiffOn_F₀ :
    ContMDiffOn 𝓙 𝓚 ∞ F₀ (univ ×ˢ Icc 0 1) := by
  have hpoint : ContMDiffOn (𝓡 0) (𝓡 0) ∞
      (id : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) univ := contMDiffOn_id
  exact hpoint.prodMap contMDiffOn_projIcc

lemma uniqueMDiffOn_S :
    UniqueMDiffOn 𝓙 ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc (0:ℝ) 1) := by
  have hseg : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (0:ℝ) 1) := (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  have hpoint : UniqueMDiffOn (𝓡 0) (univ : Set (EuclideanSpace ℝ (Fin 0))) :=
    uniqueMDiffOn_univ
  exact hpoint.prod hseg

/-- The framing of the interval: the vector `(0, 1)` regarded as a section of the tangent bundle
of `ℝ⁰ × [0, 1]`. -/
def frame₀ (q : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    TangentBundle 𝓚 (EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :=
  tangentMapWithin 𝓙 𝓚 F₀ (univ ×ˢ Icc 0 1) (σ₀ q)

lemma continuous_frame₀ : Continuous frame₀ := by
  have hcont := ContMDiffOn.continuousOn_tangentMapWithin contMDiffOn_F₀
    (by norm_num) uniqueMDiffOn_S
  exact hcont.comp_continuous continuous_σ₀ fun q => ⟨mem_univ _, q.2.2⟩

lemma frame₀_proj (q : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    (frame₀ q).proj = q := by
  refine Prod.ext rfl ?_
  exact projIcc_val zero_le_one q.2

lemma frame₀_snd (q : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    (frame₀ q).2 =
      ((0 : EuclideanSpace ℝ (Fin 0)),
        sgnIcc q.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  have hclamp := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1)
    _ q.2.2).mdifferentiableWithinAt one_ne_zero
  have htriv : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    Module.finrank_zero_iff.1 finrank_euclideanSpace_fin
  change mfderivWithin 𝓙 𝓚 F₀ (univ ×ˢ Icc 0 1) (q.1, q.2.val)
    ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) = _
  rw [F₀, mfderivWithin_prodMap mdifferentiableWithinAt_id hclamp
    (uniqueMDiffWithinAt_univ _) ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn _ q.2.2)]
  refine Prod.ext ?_ ?_
  · exact Subsingleton.elim _ _
  · change mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) q.2.val 1 = _
    erw [mfderivWithin_projIcc_one q.2.2, one_Icc_eq, projIcc_val]
    rfl

lemma sgnIcc_ne_zero (x : Icc (0:ℝ) 1) : sgnIcc x ≠ 0 := by
  intro h0
  have hone := sgnIcc_sq x
  rw [h0, mul_zero] at hone
  exact zero_ne_one hone

lemma b₀_zero :
    b₀ 0 = ((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single 0 1) := by
  have hinr : (finSumFinEquiv (m := 0) (n := 1)).symm 0 = Sum.inr 0 := rfl
  simp only [b₀, Nat.reduceAdd, Equiv.trans_refl, Fin.isValue,
    Basis.coe_reindex, Function.comp_apply, Basis.prod_apply, LinearMap.coe_inl,
    OrthonormalBasis.coe_toBasis, LinearMap.coe_inr]
  rw [hinr, Sum.elim_inr, Function.comp_apply, EuclideanSpace.basisFun_apply]

/-- The basis of `E₀` whose only vector is `sgnIcc x` times `(0, 1)`. -/
def frameBasis (x : Icc (0:ℝ) 1) : Basis (Fin 1) ℝ E₀ :=
  b₀.unitsSMul fun _ => Units.mk0 (sgnIcc x) (sgnIcc_ne_zero x)

lemma frameBasis_zero (x : Icc (0:ℝ) 1) :
    frameBasis x 0 =
      ((0 : EuclideanSpace ℝ (Fin 0)), sgnIcc x • EuclideanSpace.single 0 1) := by
  rw [frameBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
    b₀_zero, Prod.smul_mk, smul_zero]

lemma frameBasis_coord (x : Icc (0:ℝ) 1) :
    WithLp.ofLp (frameBasis x 0).2 0 = sgnIcc x := by
  rw [frameBasis_zero]
  change sgnIcc x * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = _
  rw [PiLp.single_eq_same, mul_one]

/-- `ℝ⁰ × [0, 1]` oriented so that `(0, 1)` is a positive vector everywhere. -/
def ivOrientation :
    TangentOrientation 𝓚 (EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) 1 where
  toFun q := if 0 < sgnIcc q.2 then b₀.orientation else -b₀.orientation
  exists_frame _ := by
    refine ⟨univ, Filter.univ_mem, fun _ => frame₀,
      fun _ => continuous_frame₀.continuousOn, true,
      fun q _ => ⟨frameBasis q.2, fun k => ⟨frame₀_proj q, ?_⟩, iff_of_true ?_ rfl⟩⟩
    · rw [Subsingleton.elim k 0]
      exact (frameBasis_zero _).trans (frame₀_snd q).symm
    · refine (orientation_eq_ite_iff _ (sgnIcc_sq _)).2 ?_
      rw [frameBasis_coord, sgnIcc_sq]
      exact one_pos

lemma ivOrientation_iff
    (q : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) (u : Basis (Fin 1) ℝ E₀) :
    u.orientation = ivOrientation.toFun q ↔
      0 < sgnIcc q.2 * WithLp.ofLp (u 0).2 0 :=
  orientation_eq_ite_iff u (sgnIcc_sq _)

lemma sgnIcc_bot : sgnIcc (⊥ : Icc (0:ℝ) 1) = 1 := by
  have hlt : ((⊥ : Icc (0:ℝ) 1) : ℝ) < 1 := zero_lt_one
  exact (one_Icc_coord ⊥).trans (if_pos hlt)

lemma sgnIcc_top : sgnIcc (⊤ : Icc (0:ℝ) 1) = -1 := by
  have hnlt : ¬((⊤ : Icc (0:ℝ) 1) : ℝ) < 1 := lt_irrefl 1
  exact (one_Icc_coord ⊤).trans (if_neg hnlt)

/-- The point with its positive orientation, as a closed oriented `0`-manifold. -/
def pointObj : ClosedOrientedManifold.{0} 0 :=
  { carrier := EuclideanSpace ℝ (Fin 0)
    orientation := ⟨fun _ => positiveOrientation, fun _ => ⟨univ, Filter.univ_mem,
      fun k => k.elim0, fun k => k.elim0, true, fun y _ =>
        haveI : Subsingleton (TangentSpace (𝓡 0) y) :=
          ⟨fun ξ η => (Module.finrank_zero_iff.mp finrank_euclideanSpace_fin :
            Subsingleton (EuclideanSpace ℝ (Fin 0))).elim ξ η⟩
        ⟨Basis.empty _, fun k => k.elim0,
          iff_of_true (Basis.orientation_isEmpty _) rfl⟩⟩⟩ }

instance :
    Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
  Module.finrank_zero_iff.1 finrank_euclideanSpace_fin

lemma isSmoothEmbedding_end (e : Icc (0:ℝ) 1)
    (he : (chartAt (EuclideanHalfSpace 1) e).extend (𝓡∂ 1) e = 0) :
    IsSmoothEmbedding (𝓡 0) 𝓚 ∞ (fun p : EuclideanSpace ℝ (Fin 0) => (p, e)) := by
  have hslice : Continuous (fun p : EuclideanSpace ℝ (Fin 0) => (p, e)) :=
    continuous_id.prodMk continuous_const
  refine ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun y => ?_,
    isEmbedding_prodMkLeft e⟩
  exact IsImmersionAtOfComplement.mk_of_continuousAt hslice.continuousAt
    (ContinuousLinearEquiv.refl ℝ E₀) (chartAt _ y) (chartAt _ (y, e))
    (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
    fun _ _ => Prod.ext (Subsingleton.elim _ _) he

lemma extend_bot :
    (chartAt (EuclideanHalfSpace 1) (⊥ : Icc (0:ℝ) 1)).extend
      (𝓡∂ 1) ⊥ = 0 := by
  have hlt : ((⊥ : Icc (0:ℝ) 1) : ℝ) < 1 := zero_lt_one
  rw [Icc_chartedSpaceChartAt_of_le_top hlt]
  exact IccLeftChart_extend_bot

lemma extend_top :
    (chartAt (EuclideanHalfSpace 1) (⊤ : Icc (0:ℝ) 1)).extend
      (𝓡∂ 1) ⊤ = 0 := by
  have hge : (1:ℝ) ≤ ((⊤ : Icc (0:ℝ) 1) : ℝ) := le_refl 1
  rw [Icc_chartedSpaceChartAt_of_top_le hge]
  exact IccRightChart_extend_top

/-- The cylinder `ℝ⁰ × [0, 1]` over the positive point, a cobordism from that point to itself. -/
def interval :
    Cobordism pointObj pointObj where
  W :=
    EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1
  orientation := ivOrientation
  inclIn p := (p, ⊥)
  inclOut p := (p, ⊤)
  isSmoothEmbedding_inclIn := isSmoothEmbedding_end _ extend_bot
  isSmoothEmbedding_inclOut := isSmoothEmbedding_end _ extend_top
  disjoint_range := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hends := congrArg (fun z : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1 => (z.2 : ℝ)) hq
    exact one_ne_zero hends
  range_union := by
    rw [boundary_product]
    ext ⟨p, s⟩
    constructor
    · rintro (⟨q, hq⟩ | ⟨q, hq⟩)
      · exact ⟨mem_univ _, Or.inl (congrArg Prod.snd hq).symm⟩
      · exact ⟨mem_univ _, Or.inr (congrArg Prod.snd hq).symm⟩
    · rintro ⟨-, hs | hs⟩
      · exact Or.inl ⟨p, Prod.ext rfl (show ⊥ = s from hs.symm)⟩
      · exact Or.inr ⟨p, Prod.ext rfl (show ⊤ = s from (show s = ⊤ from hs).symm)⟩
  isBoundaryOrientation_in _ u _ _ hneg := by
    refine iff_of_false ?_ ?_
    · intro hu
      have hpos := (ivOrientation_iff _ u).1 hu
      rw [sgnIcc_bot, one_mul] at hpos
      exact lt_asymm hneg hpos
    · rw [Basis.orientation_isEmpty]
      exact Module.Ray.ne_neg_self _
  isBoundaryOrientation_out _ u _ _ hneg := by
    refine iff_of_true ?_ (Basis.orientation_isEmpty _)
    refine (ivOrientation_iff _ u).2 ?_
    rw [sgnIcc_top, neg_one_mul]
    exact neg_pos.2 hneg

/-- The map `(y, t) ↦ (y, a + t / 2)`, which shrinks the interval onto a half of itself. -/
def half (c : ℝ) :
    EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1 → EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1 :=
  Prod.map id <| affIcc c (1 / 2)

section half

variable {c : ℝ}
  (hstay : ∀ s ∈ Icc (0:ℝ) 1, c + 1 / 2 * s ∈ Icc (0:ℝ) 1)
include hstay

lemma contMDiff_half :
    ContMDiff 𝓚 𝓚 ∞ (half c) :=
  contMDiff_id.prodMap <| contMDiff_affIcc hstay

lemma half_coord (q : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) (ξ : E₀) :
    WithLp.ofLp (mfderiv 𝓚 𝓚 (half c) q ξ).2 0 =
      1 / 2 * sgnIcc q.2 * sgnIcc (affIcc c (1 / 2) q.2) * WithLp.ofLp ξ.2 0 := by
  have hsmooth : ContMDiff (𝓡∂ 1) (𝓡∂ 1) 1 (affIcc c (1 / 2)) :=
    (contMDiff_affIcc hstay).of_le (by norm_num)
  have hdiff : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (affIcc c (1 / 2)) q.2 :=
    hsmooth.mdifferentiableAt one_ne_zero
  rw [half, mfderiv_prodMap mdifferentiableAt_id hdiff]
  exact mfderiv_affIcc_coord hstay q.2 ξ.2

lemma injective_mfderiv_half (q : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1) :
    Function.Injective (mfderiv 𝓚 𝓚 (half c) q) := by
  intro ξ η hξη
  have hfac : 1 / 2 * sgnIcc q.2 * sgnIcc (affIcc c (1 / 2) q.2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (sgnIcc_ne_zero _)) (sgnIcc_ne_zero _)
  have hcoord := congrArg (fun z : E₀ => WithLp.ofLp z.2 0) hξη
  refine Prod.ext (Subsingleton.elim _ _) (PiLp.ext fun k => ?_)
  rw [Subsingleton.elim k 0]
  exact mul_left_cancel₀ hfac
    ((half_coord hstay q ξ).symm.trans (hcoord.trans (half_coord hstay q η)))

lemma isClosedEmbedding_half : Topology.IsClosedEmbedding (half c) := by
  have hinj : Function.Injective (affIcc c (1 / 2)) := by
    intro s t hst
    have hval := congrArg Subtype.val hst
    rw [affIcc_val hstay, affIcc_val hstay] at hval
    exact Subtype.ext (by linarith)
  exact (contMDiff_half hstay).continuous.isClosedEmbedding (Function.injective_id.prodMap hinj)

lemma isPreservedBy_half : ivOrientation.IsPreservedBy ivOrientation (half c) := by
  intro q u u' hu
  refine (ivOrientation_iff q u).trans (Iff.trans ?_ (ivOrientation_iff _ u').symm)
  have himage : WithLp.ofLp (u' 0).2 0 =
      1 / 2 * sgnIcc q.2 * sgnIcc (affIcc c (1 / 2) q.2) * WithLp.ofLp (u 0).2 0 :=
    (congrArg (fun z : E₀ => WithLp.ofLp z.2 0) (hu 0)).trans
      (half_coord hstay q (u 0))
  have hsign : sgnIcc (affIcc c (1 / 2) q.2) * (1 / 2 * sgnIcc q.2 *
      sgnIcc (affIcc c (1 / 2) q.2) * WithLp.ofLp (u 0).2 0) =
        1 / 2 * (sgnIcc q.2 * WithLp.ofLp (u 0).2 0) := by
    have hsq := sgnIcc_sq (affIcc c (1 / 2) q.2)
    linear_combination (1 / 2 * (sgnIcc q.2 * WithLp.ofLp (u 0).2 0)) * hsq
  erw [himage]
  change _ ↔ 0 < sgnIcc (affIcc c (1 / 2) q.2) * _
  rw [hsign]
  exact (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 1 / 2)).symm

end half

lemma hm₀ : ∀ r ∈ Icc (0:ℝ) 1, 0 + 1 / 2 * r ∈ Icc (0:ℝ) 1 := by
  rintro r ⟨hr0, hr1⟩
  refine ⟨?_, ?_⟩ <;> linarith

lemma hm₁ : ∀ r ∈ Icc (0:ℝ) 1, 1 / 2 + 1 / 2 * r ∈ Icc (0:ℝ) 1 := by
  rintro r ⟨hr0, hr1⟩
  refine ⟨?_, ?_⟩ <;> linarith

lemma half_seam : half 0 ∘ interval.inclOut = half (1 / 2) ∘ interval.inclIn := by
  have hmid : affIcc 0 (1 / 2) ⊤ = affIcc (1 / 2) (1 / 2) ⊥ := by
    refine Subtype.ext ((affIcc_val hm₀ ⊤).trans (Eq.trans ?_ (affIcc_val hm₁ ⊥).symm))
    have htop : ((⊤ : Icc (0:ℝ) 1) : ℝ) = 1 := rfl
    have hbot : ((⊥ : Icc (0:ℝ) 1) : ℝ) = 0 := rfl
    rw [htop, hbot]
    norm_num
  exact funext fun _ => Prod.ext rfl hmid

/-- An instance of the field `exists_isGluing` in `Cob(1)`: two copies of the interval, a
cobordism from the positive point to itself, glue along the point `1/2` to the interval again. -/
theorem exists_isGluing_interval :
    ∃ (M : ClosedOrientedManifold.{0} 0) (B : Cobordism M M),
      Nonempty M ∧ B.IsGluing B B := by
  refine ⟨pointObj, interval, ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩,
    half 0, half (1 / 2), contMDiff_half hm₀,
    isClosedEmbedding_half hm₀, injective_mfderiv_half hm₀, contMDiff_half hm₁,
    isClosedEmbedding_half hm₁, injective_mfderiv_half hm₁, isPreservedBy_half hm₀,
    isPreservedBy_half hm₁, ?cover, ?overlap, half_seam, ?bottom, ?top⟩
  -- the two halves cover the interval
  case cover =>
    refine eq_univ_of_forall fun ⟨p, s⟩ => ?_
    rcases le_total (s : ℝ) (1 / 2) with hs | hs
    · refine Or.inl ⟨(p, ⟨2 * s, by constructor <;> linarith [s.2.1]⟩), Prod.ext rfl
        (Subtype.ext ?_)⟩
      change ((affIcc 0 (1 / 2) _ : Icc (0:ℝ) 1) : ℝ) = s
      rw [affIcc_val hm₀]
      ring
    · refine Or.inr ⟨(p, ⟨2 * s - 1, by constructor <;> linarith [s.2.2]⟩), Prod.ext rfl
        (Subtype.ext ?_)⟩
      change ((affIcc (1 / 2) (1 / 2) _ : Icc (0:ℝ) 1) : ℝ) = s
      rw [affIcc_val hm₁]
      ring
  -- they meet only in the seam
  case overlap =>
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨⟨p, s⟩, hps⟩, ⟨⟨q, t⟩, hqt⟩⟩
      have hval := congrArg (fun u : EuclideanSpace ℝ (Fin 0) × Icc (0:ℝ) 1 => (u.2 : ℝ))
        (hps.trans hqt.symm)
      change ((affIcc 0 (1 / 2) s : Icc (0:ℝ) 1) : ℝ) = affIcc (1 / 2) (1 / 2) t at hval
      rw [affIcc_val hm₀, affIcc_val hm₁] at hval
      have hs : s = ⊤ := Subtype.ext (by
        change (s : ℝ) = 1
        linarith [s.2.2, t.2.1])
      exact ⟨p, by rw [← hps, hs]; rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨⟨_, rfl⟩, ⟨interval.inclIn p, (congrFun half_seam p).symm⟩⟩
  -- the outer ends go to the ends of the interval
  case bottom =>
    have hfix : affIcc 0 (1 / 2) ⊥ = ⊥ := Subtype.ext <| by
      have hbot : ((⊥ : Icc (0:ℝ) 1) : ℝ) = 0 := rfl
      rw [affIcc_val hm₀, hbot]
      norm_num
    exact funext fun _ => Prod.ext rfl hfix
  case top =>
    have hfix : affIcc (1 / 2) (1 / 2) ⊤ = ⊤ := Subtype.ext <| by
      have htop : ((⊤ : Icc (0:ℝ) 1) : ℝ) = 1 := rfl
      rw [affIcc_val hm₁, htop]
      norm_num
    exact funext fun _ => Prod.ext rfl hfix

/-- The cobordism `interval : + → +` is not empty. Any `C : OrientedBordismCategory 0` has its
class as a morphism of `Cob(1)`, and must compose that class with itself by gluing. -/
theorem nonempty_interval_W :
    Nonempty interval.W :=
  ⟨((0 : EuclideanSpace ℝ (Fin 0)), (⊤ : Icc (0:ℝ) 1))⟩

end Extended.ChainLevel
end QT.Witnesses.AlgebraicTopology.TQFT

