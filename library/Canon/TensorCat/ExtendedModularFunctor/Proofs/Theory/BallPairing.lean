/-
The pairing of balls with drawings.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CylinderCut
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.BallModels
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.CapBall
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.SphereValue

/-!
# The pairing of two balls with drawings

A ball with a drawing followed by the ball read backwards with a drawing is the 3-sphere showing
in one slab the composite of the drawings, so its value is `D⁻¹` times the trace of the evaluations.
The trace pairing has no kernel.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.value_drawnBall_comp_drawnCap`.
* `BordismPresentation.ModularFunctor.InvariantData.exists_trace_ne_zero`.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function
open DGGPR DGGPR.Spanning TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor

variable (M : CGP.UnitBall.Model)

/-- A point of the sphere in space has norm one. -/
theorem sqRadius_spacePoint (y : (ClosedOrientedManifold.sphere 2).carrier) :
    sqRadius (spacePoint y) = 1 := by
  have h : ‖y.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 y.2, one_pow]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three] at h
  simpa [sqRadius, spacePoint] using h

theorem sqRadius_smul_spacePoint (t : ℝ) (y : (ClosedOrientedManifold.sphere 2).carrier) :
    sqRadius (t • spacePoint y) = t ^ 2 := by
  have h := sqRadius_spacePoint y
  simp only [sqRadius] at h
  simp only [sqRadius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination t ^ 2 * h

theorem eq_of_smul_spacePoint {t t' : ℝ} {q q' : ℝ × ℝ} (ht : 0 < t) (ht' : 0 < t')
    (h : t • spacePoint (facePoint q) = t' • spacePoint (facePoint q')) : t = t' ∧ q = q' := by
  have h2 := congrArg sqRadius h
  rw [sqRadius_smul_spacePoint, sqRadius_smul_spacePoint,
    pow_left_inj₀ ht.le ht'.le two_ne_zero] at h2
  subst h2
  have he := (smul_right_injective (ℝ × ℝ × ℝ) ht.ne') h
  refine ⟨rfl, injective_facePoint (Subtype.ext (WithLp.ofLp_injective _ (funext fun i => ?_)))⟩
  simp only [spacePoint, Prod.mk.injEq] at he
  fin_cases i
  exacts [he.1, he.2.1, he.2.2]

/-- The cube in the ball is read radially. -/
theorem ι_faceChart {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    M.ι (faceChart M p) = p.2.2 • spacePoint (facePoint (p.1, p.2.1)) := by
  have h : ballCone true (turnSpace p) = p.2.2 • spacePoint (facePoint (p.1, p.2.1)) := by
    rw [ballCone_eq]
    simp [coneTime, facePoint, squarePoint, quarterTurn, turnSpace]
  rw [faceChart, ballChart, h]
  refine M.ι_σ ((sqRadius_smul_spacePoint _ _).trans_le ?_)
  nlinarith [hp.1, hp.2]

/-- The cube in the ball read backwards is read radially. -/
theorem ι_capChart {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    M.ι (capChart M p) = (1 - p.2.2) • spacePoint (facePoint (p.1, p.2.1)) := by
  have h : ballCone false (turnSpace p) = (1 - p.2.2) • spacePoint (facePoint (p.1, p.2.1)) := by
    rw [ballCone_eq]
    simp [coneTime, facePoint, squarePoint, quarterTurn, turnSpace]
  rw [capChart, ballChart, h]
  refine M.ι_σ ((sqRadius_smul_spacePoint _ _).trans_le ?_)
  nlinarith [hp.1, hp.2]

theorem ι_outCollar_halfLineMk {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1 / 8)
    (y : (ClosedOrientedManifold.sphere 2).carrier) :
    M.ι (M.W.outCollar (Manifold.halfLineMk u, y)) = (1 - u) • spacePoint y := by
  have hc : (Manifold.halfLineMk u).1 0 = u := by simp [Manifold.halfLineMk, hu]
  rw [M.ι_outCollar _ (by rw [hc]; exact hu'), hc]
  simp [spacePoint]

theorem faceChart_top (q : ℝ × ℝ) :
    faceChart M (q.1, q.2, 1) = M.W.outEnd (facePoint q) :=
  M.isSpaceModel.2.1 ((ι_faceChart M (right_mem_Icc.2 zero_le_one)).trans
    (by rw [M.ι_outEnd]; simp [spacePoint]))

theorem capChart_bottom (q : ℝ × ℝ) :
    capChart M (q.1, q.2, 0) = M.W.outEnd (facePoint q) :=
  M.isSpaceModel.2.1 ((ι_capChart M (left_mem_Icc.2 zero_le_one)).trans
    (by rw [M.ι_outEnd]; simp [spacePoint]))

/-- The map of space to a neighbourhood of the seam. -/
def seamMap (p : ℝ × ℝ × ℝ) : ℝ × (ClosedOrientedManifold.sphere 2).carrier :=
  (2 * p.2.2 - 1, facePoint (p.1, p.2.1))

/-- The coordinates of the seam, height first. -/
def seamCoord : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)⟯ ℝ × (ℝ × ℝ) where
  toFun p := (2 * p.2.2 - 1, p.1, p.2.1)
  invFun q := (q.2.1, q.2.2, (q.1 + 1) / 2)
  left_inv p := by simp
  right_inv q := Prod.ext (by ring) rfl
  contMDiff_toFun :=
    (ContDiff.contMDiff (f := fun p : ℝ × ℝ × ℝ => 2 * p.2.2 - 1) (by fun_prop)).prodMk
      (ContDiff.contMDiff (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (by fun_prop))
  contMDiff_invFun :=
    (contDiff_fst.contMDiff.comp contMDiff_snd).prodMk_space
      ((contDiff_snd.contMDiff.comp contMDiff_snd).prodMk_space
        ((ContDiff.contMDiff (f := fun t : ℝ => (t + 1) / 2) (by fun_prop)).comp contMDiff_fst))

theorem isLocalDiffeomorphAt_seamMap (p : ℝ × ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ seamMap p := by
  have hf : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ facePoint q := fun q =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun _ => contMDiff_facePoint.contMDiffAt)
      ⟨injective_mfderiv_facePoint q, by
        let L : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) facePoint q).toLinearMap
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by simp)).1
          (injective_mfderiv_facePoint q)⟩
  exact (seamCoord.isLocalDiffeomorph p).comp _ _
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _ |>.prodMap (hf (p.1, p.2.1)))

/-- The inverse of a retraction onto a half of the cube as a diffeomorphism of space. -/
def halfStretch (top : Bool) : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun := unsqueeze top
  invFun := squeeze top
  left_inv := squeeze_unsqueeze top
  right_inv := unsqueeze_squeeze top
  contMDiff_toFun := (contDiff_unsqueeze top).contMDiff
  contMDiff_invFun := (contDiff_squeeze top).contMDiff

theorem preservesAt_unsqueeze (top : Bool) (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (unsqueeze top) p := by
  refine preservesAt_space_of_det3_pos ?_
  have h : HasFDerivAt (unsqueeze top)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p (hasFDerivAt_snd (𝕜 := ℝ))).prodMk
      (((hasFDerivAt_snd.comp p (hasFDerivAt_snd (𝕜 := ℝ))).const_mul 2).sub_const _))
  rw [h.fderiv]
  simp [det3]

variable {X : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
  (j₁ : M.W.carrier → X.carrier) (j₂ : M.W.reverse.carrier → X.carrier)

/-- The cube in two glued balls: the lower half in the ball, the upper in the ball read
backwards. -/
def seamChart (p : ℝ × ℝ × ℝ) : X.carrier :=
  if p.2.2 ≤ 1 / 2 then j₁ (faceChart M (unsqueeze false p))
  else j₂ (capChart M (unsqueeze true p))

variable {j₁ j₂}

theorem seamChart_eq_bicollar {p : ℝ × ℝ × ℝ} (hp : |2 * p.2.2 - 1| < 1 / 8) :
    seamChart M j₁ j₂ p = bicollar M.W M.W.reverse j₁ j₂ (seamMap p) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hp
  by_cases h : p.2.2 ≤ 1 / 2
  · rw [seamChart, if_pos h, seamMap, bicollar_of_nonpos (by linarith)]
    refine congrArg j₁ (M.isSpaceModel.2.1 ?_)
    rw [ι_faceChart M ⟨by simp [unsqueeze, level]; linarith, by simp [unsqueeze, level]; linarith⟩,
      ι_outCollar_halfLineMk M (by linarith) (by linarith)]
    simp [unsqueeze, level]
  · rw [seamChart, if_neg h, seamMap, bicollar, if_neg (by simp; linarith)]
    refine congrArg j₂ (M.isSpaceModel.2.1 ?_)
    show _ = M.ι (M.W.outCollar _)
    rw [ι_capChart M ⟨by simp [unsqueeze, level]; linarith, by simp [unsqueeze, level]; linarith⟩,
      ι_outCollar_halfLineMk M (by linarith) (by linarith)]
    simp [unsqueeze, level]

/-- The retraction to the lower half shows the ball. -/
theorem seamChart_squeeze_false {p : ℝ × ℝ × ℝ} (hp : p.2.2 ≤ 1) :
    seamChart M j₁ j₂ (squeeze false p) = j₁ (faceChart M p) := by
  rw [seamChart, if_pos (by simp [squeeze, level]; linarith), unsqueeze_squeeze]

theorem faceChart_notMem {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    faceChart M p ∉ M.W.outCollar '' {q | q.1.1 0 = 0} := by
  rintro ⟨⟨u, y⟩, hu, he⟩
  have h := congrArg sqRadius (congrArg M.ι he)
  rw [ι_faceChart M (Ioo_subset_Icc_self hp), sqRadius_smul_spacePoint,
    M.ι_outCollar u (by rw [show u.1 0 = 0 from hu]; norm_num), show u.1 0 = 0 from hu] at h
  simp only [sub_zero, one_mul] at h
  exact (pow_lt_one₀ hp.1.le hp.2 two_ne_zero).ne' ((sqRadius_spacePoint y).symm.trans h)

theorem capChart_notMem {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    capChart M p ∉ M.W.reverse.inCollar '' {q | q.1.1 0 = 0} := by
  rintro ⟨⟨u, y⟩, hu, he⟩
  have h : sqRadius (M.ι (M.W.outCollar (u, y))) = sqRadius (M.ι (capChart M p)) :=
    congrArg sqRadius (congrArg M.ι he)
  rw [ι_capChart M (Ioo_subset_Icc_self hp), sqRadius_smul_spacePoint,
    M.ι_outCollar u (by rw [show u.1 0 = 0 from hu]; norm_num), show u.1 0 = 0 from hu] at h
  simp only [sub_zero, one_mul] at h
  exact (pow_lt_one₀ (by linarith [hp.2]) (by linarith [hp.1]) two_ne_zero).ne'
    ((sqRadius_spacePoint y).symm.trans h)

variable (hg : BordismB.IsGluing M.W M.W.reverse X j₁ j₂)
include hg

/-- The retraction to the upper half shows the ball read backwards. -/
theorem seamChart_squeeze_true {p : ℝ × ℝ × ℝ} (hp : 0 ≤ p.2.2) :
    seamChart M j₁ j₂ (squeeze true p) = j₂ (capChart M p) := by
  rcases hp.eq_or_lt with h | h
  · obtain ⟨x, y, z⟩ := p
    obtain rfl : z = 0 := h.symm
    rw [show squeeze true (x, y, 0) = squeeze false (x, y, 1) by simp [squeeze, level],
      seamChart_squeeze_false M le_rfl]
    exact (hg.eq_iff _ _).2 ⟨facePoint (x, y), faceChart_top M (x, y), capChart_bottom M (x, y)⟩
  · rw [seamChart, if_neg (by simp [squeeze, level]; linarith), unsqueeze_squeeze]

/-- Inside the ball the seam is not met. -/
theorem left_notMem_seam {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    j₁ (faceChart M p) ∉ range (j₁ ∘ M.W.outEnd) := by
  rintro ⟨y, hy⟩
  exact faceChart_notMem M hp ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk],
    hg.injective_left hy⟩

/-- Inside the ball read backwards the seam is not met. -/
theorem right_notMem_seam {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    j₂ (capChart M p) ∉ range (j₁ ∘ M.W.outEnd) := by
  rintro ⟨y, hy⟩
  obtain ⟨y', -, hy'⟩ := (hg.eq_iff _ _).1 hy
  exact capChart_notMem M hp ⟨(Manifold.halfLineMk 0, y'), by simp [Manifold.halfLineMk],
    hy'.symm⟩

/-- At every point of the slab the chart is a positive local diffeomorphism. -/
theorem seamChart_spec {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (seamChart M j₁ j₂) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt X.orientation
        (seamChart M j₁ j₂) p := by
  have hlo : ∀ q : ℝ × ℝ × ℝ, 0 < q.2.2 → q.2.2 < 1 / 2 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (seamChart M j₁ j₂) q ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt X.orientation
          (seamChart M j₁ j₂) q := fun q h0 h1 => by
    have hq : unsqueeze false q ∈ coneSlab := by
      simp [coneSlab, unsqueeze, level]; constructor <;> linarith
    have hev : (j₁ ∘ faceChart M) ∘ unsqueeze false =ᶠ[𝓝 q] seamChart M j₁ j₂ := by
      filter_upwards [((continuous_snd.comp continuous_snd).continuousAt.eventually_lt
        continuousAt_const h1)] with r hr
      exact (if_pos (le_of_lt hr)).symm
    have hs := preservesAt_unsqueeze false q
    have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (unsqueeze false) q :=
      (halfStretch false).isLocalDiffeomorph q
    have hf := (DGGPR.isLocalDiffeomorphAt_chart isOpen_coneSlab (contMDiffOn_faceChart M)
      (fun _ h => preservesAt_faceChart M h) hq).1
    have hj := hg.isLocalDiffeomorphAt_left _ (faceChart_notMem M hq)
    exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hd.comp _ _ (hf.comp _ _ hj))
        hev,
      (((hg.preservesAt_left _ (faceChart_notMem M hq)).comp (preservesAt_faceChart M hq)
        (hj.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))).comp hs
        ((hf.comp _ _ hj).mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev⟩
  rcases lt_trichotomy p.2.2 (1 / 2) with h | h | h
  · exact hlo p hp.1 h
  · have hev : bicollar M.W M.W.reverse j₁ j₂ ∘ seamMap =ᶠ[𝓝 p] seamChart M j₁ j₂ := by
      filter_upwards [((continuous_abs.comp ((continuous_const.mul (continuous_snd.comp
        continuous_snd)).sub continuous_const)).continuousAt.eventually_lt continuousAt_const
          (show |2 * p.2.2 - 1| < 1 / 8 by rw [h]; norm_num))] with r hr
      exact (seamChart_eq_bicollar M hr).symm
    have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (seamChart M j₁ j₂) p :=
      Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((isLocalDiffeomorphAt_seamMap p).comp _ _ (by
          have := hg.isLocalDiffeomorphAt_bicollar (facePoint (p.1, p.2.1))
          simpa [seamMap, h] using this)) hev
    refine ⟨hd, Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
      (by simp) hd (mem_closure_of_tendsto (f := fun t : ℝ => (p.1, p.2.1, t)) (b := 𝓝[<] (1 / 2))
        ?_ ?_)⟩
    · exact (((continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto'
        (1 / 2 : ℝ) p (by rw [← h]; rfl)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      exact (hlo (p.1, p.2.1, t) ht.1 ht.2).2
  · have hq : unsqueeze true p ∈ coneSlab := by
      have := hp.2
      simp [coneSlab, unsqueeze, level]; constructor <;> linarith
    have hev : (j₂ ∘ capChart M) ∘ unsqueeze true =ᶠ[𝓝 p] seamChart M j₁ j₂ := by
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_snd.comp continuous_snd).continuousAt h] with r hr
      exact (if_neg (not_le.2 hr)).symm
    have hs := preservesAt_unsqueeze true p
    have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (unsqueeze true) p :=
      (halfStretch true).isLocalDiffeomorph p
    have hf := (DGGPR.isLocalDiffeomorphAt_chart (B := M.W.reverse) isOpen_coneSlab
      (contMDiffOn_capChart M)
      (fun _ h => preservesAt_capChart M h) hq).1
    have hj := hg.isLocalDiffeomorphAt_right _ (capChart_notMem M hq)
    exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hd.comp _ _ (hf.comp _ _ hj))
        hev,
      (((hg.preservesAt_right _ (capChart_notMem M hq)).comp (preservesAt_capChart M hq)
        (hj.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))).comp hs
        ((hf.comp _ _ hj).mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev⟩

theorem injOn_seamChart : InjOn (seamChart M j₁ j₂) coneSlab := by
  have key : ∀ p ∈ coneSlab, p.2.2 ≤ 1 / 2 → ∀ q ∈ coneSlab, 1 / 2 < q.2.2 →
      seamChart M j₁ j₂ p ≠ seamChart M j₁ j₂ q := fun p _ h q hq h' e => by
    have hq' : unsqueeze true q ∈ coneSlab := by
      have := hq.2
      simp [coneSlab, unsqueeze, level]; constructor <;> linarith
    rw [seamChart, if_pos h, seamChart, if_neg (not_le.2 h')] at e
    obtain ⟨y, -, hy⟩ := (hg.eq_iff _ _).1 e
    exact capChart_notMem M hq' ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk],
      hy.symm⟩
  intro p hp q hq e
  have h01 := hp.1; have h02 := hp.2; have h03 := hq.1; have h04 := hq.2
  by_cases h : p.2.2 ≤ 1 / 2 <;> by_cases h' : q.2.2 ≤ 1 / 2
  · rw [seamChart, if_pos h, seamChart, if_pos h'] at e
    have e' := congrArg M.ι (hg.injective_left e)
    rw [ι_faceChart M (by simp [unsqueeze, level]; constructor <;> linarith),
      ι_faceChart M (by simp [unsqueeze, level]; constructor <;> linarith)] at e'
    obtain ⟨ht, hy⟩ := eq_of_smul_spacePoint (by simp [unsqueeze, level]; linarith)
      (by simp [unsqueeze, level]; linarith) e'
    simp only [unsqueeze, level, Bool.false_eq_true, if_false] at ht hy
    exact Prod.ext (Prod.mk.inj hy).1 (Prod.ext (Prod.mk.inj hy).2 (by linarith))
  · exact absurd e (key p hp h q hq (not_le.1 h'))
  · exact absurd e.symm (key q hq h' p hp (not_le.1 h))
  · rw [seamChart, if_neg h, seamChart, if_neg h'] at e
    refine (halfStretch true).injective (show unsqueeze true p = unsqueeze true q from ?_)
    exact (injOn_capChart M (by simp [coneSlab, unsqueeze, level]; constructor <;> linarith)
        (by simp [coneSlab, unsqueeze, level]; constructor <;> linarith) (hg.injective_right e))

/-- The chart is smooth. -/
theorem contMDiffOn_seamChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (seamChart M j₁ j₂) coneSlab := fun _ hp =>
  (seamChart_spec M hg hp).1.contMDiffAt.contMDiffWithinAt

omit hg

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A point of a drawing outside the open cube is the place of a point of a face. -/
theorem exists_eq_of_notMem_openCube {A B : Boundary C} (D : Diagram A B) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ D.support) (hcube : q ∉ openCube) :
    ∃ top, ∃ a ∈ (if top then B else A).pts, q = (a.1.1, a.1.2, level top) := by
  rcases hq with hq | hq
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨e, he, rfl⟩ : ∃ e, D.graph.IsFree (r, e) ∧ s = level e := by
      by_contra h
      exact hcube (D.strand_mem_openCube r s hs fun e he hse => h ⟨e, he, hse⟩)
    obtain ⟨top, a, ha, -, -, hv⟩ := D.free_end (r, e) he
    exact ⟨top, a, ha, hv.1⟩
  · obtain ⟨c, q', hq', rfl⟩ := mem_iUnion.1 hq
    exact absurd (D.plaque_mem_openCube c q' hq') hcube

theorem snd_snd_mem_Icc {A B : Boundary C} (D : Diagram A B) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ D.support) : q.2.2 ∈ Icc (0 : ℝ) 1 := by
  by_cases h : q ∈ openCube
  · exact Ioo_subset_Icc_self h.2
  · obtain ⟨top, a, -, rfl⟩ := exists_eq_of_notMem_openCube D hq h
    cases top <;> simp [level]

variable {B : Boundary C} (Da : Diagram (Boundary.empty : Boundary C) B)
  (Db : Diagram B (Boundary.empty : Boundary C))

theorem image_support_bottom :
    faceChart M '' Da.support =
      faceChart M '' (Da.support ∩ openCube) ∪
        M.W.outEnd '' (MarkedPoint.pt '' (faceSphere B).marks) := by
  refine Set.Subset.antisymm ?_ (union_subset (image_mono inter_subset_left) ?_)
  · rintro _ ⟨q, hq, rfl⟩
    by_cases h : q ∈ openCube
    · exact Or.inl ⟨q, ⟨hq, h⟩, rfl⟩
    · obtain ⟨top, a, ha, rfl⟩ := exists_eq_of_notMem_openCube Da hq h
      cases top
      · exact ha.elim
      · exact Or.inr ⟨_, mem_image_of_mem _ ⟨⟨a, ha⟩, rfl⟩, (faceChart_top M a.1).symm⟩
  · rintro _ ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, Da.pt_mem_support true a.2, faceChart_top M a.1.1⟩

theorem image_support_top :
    capChart M '' Db.support =
      capChart M '' (Db.support ∩ openCube) ∪
        M.W.outEnd '' (MarkedPoint.pt '' (faceSphere B).marks) := by
  refine Set.Subset.antisymm ?_ (union_subset (image_mono inter_subset_left) ?_)
  · rintro _ ⟨q, hq, rfl⟩
    by_cases h : q ∈ openCube
    · exact Or.inl ⟨q, ⟨hq, h⟩, rfl⟩
    · obtain ⟨top, a, ha, rfl⟩ := exists_eq_of_notMem_openCube Db hq h
      cases top
      · exact Or.inr ⟨_, mem_image_of_mem _ ⟨⟨a, ha⟩, rfl⟩, (capChart_bottom M a.1).symm⟩
      · exact ha.elim
  · rintro _ ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, Db.pt_mem_support false a.2, capChart_bottom M a.1.1⟩

include hg

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The retracted point, shown by the chart, is shown by the ball. -/
theorem pushPoint_seamChart_false {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z.1 ∈ openCube) :
    pushPoint (seamChart M j₁ j₂) (squeeze false z.1, fderiv ℝ (squeeze false) z.1 z.2.1,
        fderiv ℝ (squeeze false) z.1 z.2.2.1, z.2.2.2) =
      pushPoint (j₁ ∘ faceChart M) z := by
  have hs : squeeze false z.1 ∈ coneSlab := by
    have := hz.2
    simp [coneSlab, squeeze, level]; constructor <;> linarith [this.1, this.2]
  rw [← pushPoint_comp z ((seamChart_spec M hg hs).1.mdifferentiableAt (by simp))
    ((contDiff_squeeze false).differentiable (by simp) _)]
  refine pushPoint_congr z ?_
  filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually_lt
    continuousAt_const hz.2.2] with r hr
  exact seamChart_squeeze_false M (le_of_lt hr)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The retracted point, shown by the chart, is shown by the ball read backwards. -/
theorem pushPoint_seamChart_true {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z.1 ∈ openCube) :
    pushPoint (seamChart M j₁ j₂) (squeeze true z.1, fderiv ℝ (squeeze true) z.1 z.2.1,
        fderiv ℝ (squeeze true) z.1 z.2.2.1, z.2.2.2) =
      pushPoint (j₂ ∘ capChart M) z := by
  have hs : squeeze true z.1 ∈ coneSlab := by
    have := hz.2
    simp [coneSlab, squeeze, level]; constructor <;> linarith [this.1, this.2]
  rw [← pushPoint_comp z ((seamChart_spec M hg hs).1.mdifferentiableAt (by simp))
    ((contDiff_squeeze true).differentiable (by simp) _)]
  refine pushPoint_congr z ?_
  filter_upwards [continuousAt_const.eventually_lt
    (continuous_snd.comp continuous_snd).continuousAt hz.2.1] with r hr
  exact seamChart_squeeze_true M hg (le_of_lt hr)

/-- The stack shown by the chart is a gluing of the ball with its drawing and the ball read
backwards with its drawing. -/
theorem exists_isGluing_seamGraph (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hG : G.figure = Da.figure.map (squeeze false) ⊔ Db.figure.map (squeeze true)) :
    ∃ T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := (DecoratedSurface.empty : DecoratedSurface C)) X,
      T.figure = Figure.image (𝓡∂ (2 + 1)) (seamChart M j₁ j₂) G.figure ∧
        (drawnBall M Da).IsGluing (drawnCap M Db) ⟨X, T, 0⟩ := by
  have hsub : G.support ⊆ openCube := support_subset_openCube_of_pts_eq_empty G rfl rfl
  have hne : coneSlab.Nonempty := ⟨(0, 0, 1 / 2), by norm_num [coneSlab]⟩
  let T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := (DecoratedSurface.empty : DecoratedSurface C)) X :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := G
      nhd := coneSlab
      chart := fun _ => seamChart M j₁ j₂
      isOpen_nhd := isOpen_coneSlab
      support_subset_nhd := fun _ hp => hp.2.2
      contMDiffOn_chart := fun _ => contMDiffOn_seamChart M hg
      injOn_chart := fun _ => injOn_seamChart M hg
      preservesAt_chart := fun _ p hp => (seamChart_spec M hg hp).2
      bottom_end := fun a ha => ha.elim
      marks_bottom := fun p hp => hp.elim
      top_end := fun a ha => ha.elim
      marks_top := fun p hp => hp.elim }
  have hfig : T.figure = Figure.image (𝓡∂ (2 + 1)) (seamChart M j₁ j₂) G.figure := by
    have : Nonempty T.nhd.Nonempty := ⟨hne⟩
    refine (iSup_const (a := Figure.image (𝓡∂ (2 + 1)) (seamChart M j₁ j₂)
      ({z ∈ G.figure.1 | z.1 ∈ openCube}, G.figure.2))).trans ?_
    rw [show {z ∈ G.figure.1 | z.1 ∈ openCube} = G.figure.1 from
      sep_eq_self_iff_mem_true.2 fun z hz => hsub (G.fst_mem_support_of_mem_figure hz)]
  refine ⟨T, hfig, j₁, j₂, hg, ?_, ?_, ?_, ?_⟩
  · -- support
    have hsupp : T.support = seamChart M j₁ j₂ '' G.support := by
      show (⋃ _ : T.nhd.Nonempty, seamChart M j₁ j₂ '' (G.support ∩ openCube)) ∪
        _ '' (_ '' ∅) ∪ _ '' (_ '' ∅) = _
      have : Nonempty T.nhd.Nonempty := ⟨hne⟩
      simp [iUnion_const, inter_eq_left.2 hsub]
    have hGs : G.support = squeeze false '' Da.support ∪ squeeze true '' Db.support := by
      simp only [Diagram.support_eq_figure, hG, Figure.map, Prod.fst_sup, Prod.snd_sup,
        sup_eq_union, image_union, image_iUnion, biUnion_union, biUnion_image, range_comp,
        image_image]
      ac_rfl
    rw [hsupp, hGs, image_union, image_image, image_image]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · rw [image_congr fun q hq => seamChart_squeeze_false M (snd_snd_mem_Icc Da hq).2,
        ← image_image j₁, image_support_bottom M Da]
      refine congrArg (j₁ '' ·) ?_
      show _ = (⋃ _ : coneSlab.Nonempty, faceChart M '' (Da.support ∩ openCube)) ∪
        M.W.inEnd '' (_ '' ∅) ∪ _
      have : Nonempty coneSlab.Nonempty := ⟨hne⟩
      rw [iUnion_const]
      exact congrArg (· ∪ _) (union_eq_left.2 (by rintro _ ⟨_, ⟨_, h, -⟩, -⟩; exact h.elim)).symm
    · rw [image_congr fun q hq => seamChart_squeeze_true M hg (snd_snd_mem_Icc Db hq).1]
      refine ((image_image j₂ (capChart M) Db.support).symm).trans
        (congrArg (j₂ '' ·) ((image_support_top M Db).trans ?_))
      show _ = (⋃ _ : coneSlab.Nonempty, capChart M '' (Db.support ∩ openCube)) ∪
        M.W.reverse.inEnd '' _ ∪ M.W.reverse.outEnd '' (_ '' ∅)
      have : Nonempty coneSlab.Nonempty := ⟨hne⟩
      rw [iUnion_const]
      exact (union_eq_left.2 (by rintro _ ⟨_, ⟨_, h, -⟩, -⟩; exact h.elim)).symm
  · -- points off the seam
    refine (congrArg (fun F : BordismFigure C X.carrier =>
      {z ∈ F.1 | z.1 ∉ range (j₁ ∘ M.W.outEnd)}) hfig).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ∪ ·)
      (figure_map_fst (drawnGraph M Da) (fun _ hp => hp.2) hne fun p hp =>
        (hg.isLocalDiffeomorphAt_left _ (faceChart_notMem M hp.2)).mdifferentiableAt (by simp)).symm
      (figure_map_fst (capDrawnGraph M Db) (fun _ hp => hp.2) hne fun p hp =>
        (hg.isLocalDiffeomorphAt_right _
          (capChart_notMem M hp.2)).mdifferentiableAt (by simp)).symm)
    rw [hG]
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hns⟩
      rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · by_cases h : v.1 ∈ openCube
        · exact Or.inl ⟨v, ⟨hv, h⟩, (pushPoint_seamChart_false M hg h).symm⟩
        · obtain ⟨top, a, ha, he⟩ :=
            exists_eq_of_notMem_openCube Da (Da.fst_mem_support_of_mem_figure hv) h
          cases top
          · exact ha.elim
          · refine absurd ⟨facePoint a.1, ?_⟩ hns
            show j₁ (M.W.outEnd _) = seamChart M j₁ j₂ (squeeze false v.1)
            rw [seamChart_squeeze_false M (by rw [he]; simp [level]), he]
            exact congrArg j₁ (faceChart_top M a.1).symm
      · by_cases h : v.1 ∈ openCube
        · exact Or.inr ⟨v, ⟨hv, h⟩, (pushPoint_seamChart_true M hg h).symm⟩
        · obtain ⟨top, a, ha, he⟩ :=
            exists_eq_of_notMem_openCube Db (Db.fst_mem_support_of_mem_figure hv) h
          cases top
          · refine absurd ⟨facePoint a.1, ?_⟩ hns
            show j₁ (M.W.outEnd _) = seamChart M j₁ j₂ (squeeze true v.1)
            rw [seamChart_squeeze_true M hg (by rw [he]; simp [level]), he]
            exact (hg.eq_iff _ _).2 ⟨facePoint a.1, rfl, capChart_bottom M a.1⟩
          · exact ha.elim
    · rintro (⟨v, ⟨hv, h⟩, rfl⟩ | ⟨v, ⟨hv, h⟩, rfl⟩)
      · exact ⟨⟨_, Or.inl ⟨v, hv, rfl⟩, pushPoint_seamChart_false M hg h⟩,
          left_notMem_seam M hg h.2⟩
      · exact ⟨⟨_, Or.inr ⟨v, hv, rfl⟩, pushPoint_seamChart_true M hg h⟩,
          right_notMem_seam M hg h.2⟩
  · -- coupons
    refine (congrArg Prod.snd hfig).trans (Eq.trans ?_ (congrArg₂ (· ∪ ·)
      (figure_map_snd (drawnGraph M Da) hne).symm (figure_map_snd (capDrawnGraph M Db) hne).symm))
    rw [hG]
    have hl : ∀ v ∈ Da.figure.2,
        seamChart M j₁ j₂ ∘ squeeze false ∘ v.1 = j₁ ∘ faceChart M ∘ v.1 := fun v hv =>
      funext fun q =>
        seamChart_squeeze_false M (snd_snd_mem_Icc Da (Da.apply_mem_support_of_mem_figure hv q)).2
    have hr : ∀ v ∈ Db.figure.2,
        seamChart M j₁ j₂ ∘ squeeze true ∘ v.1 = j₂ ∘ capChart M ∘ v.1 := fun v hv =>
      funext fun q => seamChart_squeeze_true M hg
        (snd_snd_mem_Icc Db (Db.apply_mem_support_of_mem_figure hv q)).1
    ext z
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩, h1, h2⟩
      · exact Or.inl ⟨v, hv, h1, hl v hv ▸ h2⟩
      · exact Or.inr ⟨v, hv, h1, hr v hv ▸ h2⟩
    · rintro (⟨v, hv, h1, h2⟩ | ⟨v, hv, h1, h2⟩)
      · exact ⟨_, Or.inl ⟨v, hv, rfl⟩, h1, (hl v hv).symm ▸ h2⟩
      · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, h1, (hr v hv).symm ▸ h2⟩
  · -- weight
    obtain ⟨β, hβ, -⟩ := (faceSphere B).isLagrangian
    refine ⟨β, hβ, ?_⟩
    have : Subsingleton (singularCohomologyB ℝ (faceSphere B).surface.carrier ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton]
    simp [drawnBall, drawnCap]

omit hg

section Value

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The pairing of balls.**  A ball with the drawing of `a` followed by the ball read backwards
with the drawing of `b` has the value `D⁻¹` times the trace of `b` followed by `a`. -/
theorem HasInvariantValue.value_drawnBall_comp_drawnCap (h : IsModular ℂ θ)
    {I : InvariantData θ} {D : ℂ} {T : GraphTheory C} (hT : HasInvariantValue I D T)
    {R : FreeMonoidalCategory (C × Bool)} (hR : RibbonDiagramB.ends R ≠ [])
    (a : RibbonDiagramB C FreeMonoidalCategory.unit R)
    (b : RibbonDiagramB C R FreeMonoidalCategory.unit)
    (Da : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary R))
    (Db : Diagram (RibbonDiagramB.boundary R) (Boundary.empty : Boundary C))
    (ha : Da.figure = a.figure) (hb : Db.figure = b.figure)
    (hA : (drawnBall M Da).IsAdmissible) :
    T.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C)))
        (T := ⟨faceSphere (RibbonDiagramB.boundary R)⟩) (drawnBall M Da) hA ≫
      Cob.homMk (S := ⟨faceSphere (RibbonDiagramB.boundary R)⟩) (T := 𝟙_ _) (drawnCap M Db)
        (isAdmissible_drawnCap M Db)) =
      D⁻¹ * I.modTrace ⟨RibbonDiagramB.obj R, allProjective h _⟩
        (RibbonDiagramB.eval θ b ≫ RibbonDiagramB.eval θ a) := by
  obtain ⟨X, j₁, j₂, hg⟩ := BordismB.exists_isGluing M.W M.W.reverse
  obtain ⟨G, h1, h2⟩ := Da.exists_isStack Db
  have hG : G.figure = Da.figure.map (squeeze false) ⊔ Db.figure.map (squeeze true) :=
    Prod.ext h1 h2
  obtain ⟨T', hfig, hgl⟩ := exists_isGluing_seamGraph M hg Da Db G hG
  have hX : (⟨X, T', 0⟩ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty).IsAdmissible :=
    hgl.isAdmissible hA (isAdmissible_drawnCap M Db)
  refine (congrArg T.value (Cob.homMk_comp hA (isAdmissible_drawnCap M Db) hX hgl)).trans ?_
  obtain ⟨e, he⟩ := exists_diffeomorph_twoBalls M hg
  exact hT.value_sphere h ⟨X, T', 0⟩ hX rfl e he (contMDiffOn_seamChart M hg)
    (injOn_seamChart M hg) (fun p hp => (seamChart_spec M hg hp).2) (G := G) hfig hR a b
    (by rw [hG, ha, hb]; rfl)

/-- **The trace pairing has no kernel.** -/
theorem InvariantData.exists_trace_ne_zero
    (h : IsModular ℂ θ) (I : InvariantData θ) {X : C} {g : 𝟙_ C ⟶ X} (hg : g ≠ 0) :
    ∃ f : X ⟶ 𝟙_ C, I.modTrace ⟨X, allProjective h X⟩ (f ≫ g) ≠ 0 := by
  have := h.1.1
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  obtain ⟨_, ha⟩ := (inferInstance : IsLocallyFinite ℂ C).abelian
  subst ha
  have : Mono g := mono_of_nonzero_from_simple hg
  have hs := IsSemisimple.isSplitMono_of_mono g
  refine ⟨retraction g, fun h0 => ?_⟩
  rw [I.isTrace.2.2.1 ⟨X, allProjective h X⟩ ⟨𝟙_ C, allProjective h _⟩ (retraction g) g,
    IsSplitMono.id] at h0
  have h2 := I.trace_smul_id ⟨𝟙_ C, allProjective h _⟩ (𝟙 _)
  rw [h0, zero_smul, show ribbonTrace θ (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) from
    ribbonDim_unit θ h.1.2.1.app_unit] at h2
  exact id_nonzero (𝟙_ C) h2.symm

end Value

end BordismPresentation.ModularFunctor

end
