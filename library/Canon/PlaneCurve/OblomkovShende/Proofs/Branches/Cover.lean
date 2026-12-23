/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Branches.RootDisc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# The branches over a half plane

Over the half plane of the logarithms `ζ` of the small `x ≠ 0` the zeros `(exp ζ, v exp ζ)` with
`‖v‖ ≤ C` form a finite covering, and as the half plane is simply connected they are the values
of finitely many holomorphic functions `v i`, pairwise different at every point, which the shift
by `2 π I` permutes.

## Main declarations

* `SkeinStructure.PlaneCurve.RootDisc.Branches`: such a family of functions.
* `SkeinStructure.PlaneCurve.RootDisc.exists_branches`: it exists.
* `SkeinStructure.PlaneCurve.RootDisc.Branches.norm_deriv_lt_one`: far to the left the functions
  vary slowly.
-/

open Metric Set Complex Topology
open scoped ContDiff

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The local homeomorphism `q ↦ (q.1, Φ q)` at a point where the derivative of `Φ` in the second
variable is not zero. -/
theorem exists_implicit_chart {𝕜 : Type*} [RCLike 𝕜] {Φ : 𝕜 × 𝕜 → 𝕜} {W : Set (𝕜 × 𝕜)}
    (hW : IsOpen W)
    (hΦ : ContDiffOn 𝕜 ∞ Φ W) {p : 𝕜 × 𝕜} (hp : p ∈ W) (hne : fderiv 𝕜 Φ p (0, 1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (𝕜 × 𝕜) (𝕜 × 𝕜), p ∈ e.source ∧ e.source ⊆ W ∧
      (∀ q, e q = (q.1, Φ q)) ∧ ContDiffAt 𝕜 ∞ e.symm (p.1, Φ p) := by
  have hd : ContDiffAt 𝕜 ∞ Φ p := hΦ.contDiffAt (hW.mem_nhds hp)
  have hΨ : ContDiffAt 𝕜 ∞ (fun q : 𝕜 × 𝕜 => (q.1, Φ q)) p := contDiffAt_fst.prodMk hd
  set A := fderiv 𝕜 Φ p with hA
  set L : 𝕜 × 𝕜 →L[𝕜] 𝕜 × 𝕜 := (ContinuousLinearMap.fst 𝕜 𝕜 𝕜).prod A with hL
  set M : 𝕜 × 𝕜 →L[𝕜] 𝕜 × 𝕜 := (ContinuousLinearMap.fst 𝕜 𝕜 𝕜).prod
    ((A (0, 1))⁻¹ • (ContinuousLinearMap.snd 𝕜 𝕜 𝕜 -
      A (1, 0) • ContinuousLinearMap.fst 𝕜 𝕜 𝕜)) with hM
  have hsplit : ∀ a b : 𝕜, A (a, b) = a * A (1, 0) + b * A (0, 1) := fun a b => by
    rw [show ((a, b) : 𝕜 × 𝕜) = a • (1, 0) + b • (0, 1) by simp, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
  let E : (𝕜 × 𝕜) ≃L[𝕜] 𝕜 × 𝕜 := ContinuousLinearEquiv.equivOfInverse L M
    (fun q => by
      obtain ⟨a, b⟩ := q
      simp [hL, hM, hsplit a b]
      field_simp
      ring)
    (fun q => by
      obtain ⟨a, b⟩ := q
      simp [hL, hM, hsplit a]
      field_simp
      ring)
  have hder : HasFDerivAt (fun q : 𝕜 × 𝕜 => (q.1, Φ q)) (E : 𝕜 × 𝕜 →L[𝕜] 𝕜 × 𝕜) p :=
    hasFDerivAt_fst.prodMk (hd.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨(hΨ.toOpenPartialHomeomorph _ hder hn).restrOpen W hW, ?_, ?_, fun q => rfl, ?_⟩
  · exact ⟨hΨ.mem_toOpenPartialHomeomorph_source hder hn, hp⟩
  · exact inter_subset_right
  · exact hΨ.to_localInverse hder hn

namespace RootDisc

variable {G : ℂ × ℂ → ℂ} (D : RootDisc G)

/-- The logarithms of the points of the punctured disc. -/
def halfPlane : Set ℂ := {ζ | ζ.re < Real.log D.δ}

/-- The half plane of the branches is open. -/
theorem isOpen_halfPlane : IsOpen D.halfPlane := isOpen_lt continuous_re continuous_const

/-- The half plane of the branches is convex. -/
theorem convex_halfPlane : Convex ℝ D.halfPlane := convex_halfSpace_re_lt _

/-- On the half plane the exponential is small. -/
theorem norm_exp_lt {ζ : ℂ} (hζ : ζ ∈ D.halfPlane) : ‖exp ζ‖ < D.δ := by
  rw [norm_exp]
  exact (Real.lt_log_iff_exp_lt D.δ_pos).1 hζ

/-- The point with logarithm `ζ` and slope `v`. -/
def point (q : ℂ × ℂ) : ℂ × ℂ := (exp q.1, q.2 * exp q.1)

/-- The equation of the slopes over the logarithms. -/
def slopeEq (_D : RootDisc G) (q : ℂ × ℂ) : ℂ := G (point q)

/-- A point of bounded slope over the half plane is near the origin. -/
theorem norm_point_lt {q : ℂ × ℂ} (hζ : q.1 ∈ D.halfPlane) (hv : ‖q.2‖ ≤ D.C) :
    ‖point q‖ < D.C * D.δ := by
  have h := D.norm_exp_lt hζ
  have hC : 0 < D.C := lt_of_lt_of_le one_pos D.one_le
  refine max_lt ?_ ?_
  · exact h.trans_le (le_mul_of_one_le_left D.δ_pos.le D.one_le)
  · show ‖q.2 * exp q.1‖ < _
    rw [norm_mul]
    calc ‖q.2‖ * ‖exp q.1‖ ≤ D.C * ‖exp q.1‖ := by gcongr
      _ < D.C * D.δ := mul_lt_mul_of_pos_left h hC

/-- A point over the half plane is not the origin. -/
theorem point_ne_zero (q : ℂ × ℂ) : point q ≠ 0 :=
  fun h => exp_ne_zero q.1 (congrArg Prod.fst h)

/-- A root of the slope equation lies strictly inside the bound on the slopes. -/
theorem norm_slope_lt {q : ℂ × ℂ} (hζ : q.1 ∈ D.halfPlane) (hv : ‖q.2‖ ≤ D.C)
    (h0 : D.slopeEq q = 0) : ‖q.2‖ < D.C := by
  have h := D.cone _ (point_ne_zero q) (D.norm_point_lt hζ hv) h0
  simp only [point, norm_mul] at h
  exact lt_of_mul_lt_mul_right h (norm_nonneg _)

/-- The open set of logarithms and slopes. -/
def window : Set (ℂ × ℂ) := D.halfPlane ×ˢ ball 0 D.C

/-- The window of the slope equation is open. -/
theorem isOpen_window : IsOpen D.window := D.isOpen_halfPlane.prod isOpen_ball

/-- The point of a logarithm and a slope depends holomorphically on them. -/
theorem contDiff_point : ContDiff ℂ ∞ point :=
  contDiff_fst.cexp.prodMk (contDiff_snd.mul contDiff_fst.cexp)

/-- The slope equation is holomorphic on the window. -/
theorem contDiffOn_slopeEq : ContDiffOn ℂ ∞ D.slopeEq D.window :=
  D.contDiffOn.comp contDiff_point.contDiffOn fun _ hq => mem_ball_zero_iff.2
    (D.norm_point_lt hq.1 (mem_ball_zero_iff.1 hq.2).le)

/-- The roots of the slope equation are simple. -/
theorem fderiv_slopeEq_ne_zero {q : ℂ × ℂ} (hζ : q.1 ∈ D.halfPlane) (hv : ‖q.2‖ ≤ D.C)
    (h0 : D.slopeEq q = 0) : fderiv ℂ D.slopeEq q (0, 1) ≠ 0 := by
  have hp := D.norm_point_lt hζ hv
  have hG : DifferentiableAt ℂ G (point q) :=
    (D.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp))).differentiableAt
      (by simp)
  have hpt : HasFDerivAt point
      ((exp q.1 • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (q.2 • exp q.1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
          exp q.1 • ContinuousLinearMap.snd ℂ ℂ ℂ)) q :=
    hasFDerivAt_fst.cexp.prodMk (hasFDerivAt_snd.mul hasFDerivAt_fst.cexp)
  show fderiv ℂ (G ∘ point) q (0, 1) ≠ 0
  rw [(hG.hasFDerivAt.comp q hpt).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, zero_add, mul_one]
  rw [show ((0, exp q.1) : ℂ × ℂ) = exp q.1 • (0, 1) by simp, map_smul, smul_eq_mul]
  exact mul_ne_zero (exp_ne_zero _) (D.regular _ (point_ne_zero q) hp h0)

/-- Holomorphic slopes of all the zeros over the half plane, pairwise different at every point,
with their permutation under the shift by `2 π I`. -/
structure Branches where
  /-- The number of branches. -/
  m : ℕ
  /-- The slopes. -/
  v : Fin m → ℂ → ℂ
  /-- The permutation of a turn about the origin. -/
  monodromy : Equiv.Perm (Fin m)
  m_pos : 0 < m
  contDiffOn : ∀ i, ContDiffOn ℂ ∞ (v i) D.halfPlane
  norm_lt : ∀ i, ∀ ζ ∈ D.halfPlane, ‖v i ζ‖ < D.C
  slopeEq_eq_zero : ∀ i, ∀ ζ ∈ D.halfPlane, D.slopeEq (ζ, v i ζ) = 0
  injective : ∀ i j, ∀ ζ ∈ D.halfPlane, v i ζ = v j ζ → i = j
  exhaust : ∀ ζ ∈ D.halfPlane, ∀ c : ℂ, ‖c‖ ≤ D.C → D.slopeEq (ζ, c) = 0 → ∃ i, v i ζ = c
  shift : ∀ i, ∀ ζ ∈ D.halfPlane, v i (ζ + 2 * Real.pi * I) = v (monodromy i) ζ

/-- The zeros over the half plane. -/
def roots : Set (D.halfPlane × closedBall (0 : ℂ) D.C) := {q | D.slopeEq (q.1, q.2) = 0}

/-- The projection of the zeros to the half plane. -/
def rootProj (e : D.roots) : D.halfPlane := e.1.1

/-- The projection of the roots is continuous. -/
theorem continuous_rootProj : Continuous D.rootProj := continuous_fst.comp continuous_subtype_val

/-- The set of roots is closed. -/
theorem isClosed_roots : IsClosed D.roots := by
  refine isClosed_eq ?_ continuous_const
  exact D.contDiffOn.continuousOn.comp_continuous
    (contDiff_point.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))
    fun q => mem_ball_zero_iff.2 (D.norm_point_lt q.1.2 (mem_closedBall_zero_iff.1 q.2.2))

/-- The projection of the roots is a closed map. -/
theorem isClosedMap_rootProj : IsClosedMap D.rootProj := by
  have : CompactSpace (closedBall (0 : ℂ) D.C) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact isClosedMap_fst_of_compactSpace.comp
    D.isClosed_roots.isClosedEmbedding_subtypeVal.isClosedMap

/-- A root stays a root over the same point of the half plane. -/
theorem slopeEq_congr {q : ℂ × ℂ} {ζ : ℂ} (h : q.1 = ζ) (h0 : D.slopeEq q = 0) :
    D.slopeEq (ζ, q.2) = 0 := by
  rw [← h]
  exact h0

/-- The projection of the roots is a local homeomorphism. -/
theorem isLocalHomeomorph_rootProj : IsLocalHomeomorph D.rootProj := by
  intro x
  obtain ⟨⟨ζ₀, c₀⟩, hx⟩ := x
  have hc : ‖(c₀ : ℂ)‖ ≤ D.C := mem_closedBall_zero_iff.1 c₀.2
  obtain ⟨e, hmem, hsub, he, -⟩ := exists_implicit_chart D.isOpen_window D.contDiffOn_slopeEq
    (p := ((ζ₀ : ℂ), (c₀ : ℂ))) ⟨ζ₀.2, mem_ball_zero_iff.2 (D.norm_slope_lt
      (q := ((ζ₀ : ℂ), (c₀ : ℂ))) ζ₀.2 hc hx)⟩
    (D.fderiv_slopeEq_ne_zero (q := ((ζ₀ : ℂ), (c₀ : ℂ))) ζ₀.2 hc hx)
  have hinv : ∀ ζ : D.halfPlane, ((ζ : ℂ), (0 : ℂ)) ∈ e.target →
      (e.symm ((ζ : ℂ), 0)).1 = ζ ∧ D.slopeEq (e.symm ((ζ : ℂ), 0)) = 0 := fun ζ hζ => by
    have h := e.right_inv hζ
    rw [he, Prod.ext_iff] at h
    exact h
  have hin : ∀ ζ : D.halfPlane, ((ζ : ℂ), (0 : ℂ)) ∈ e.target →
      (e.symm ((ζ : ℂ), 0)).2 ∈ closedBall (0 : ℂ) D.C := fun ζ hζ =>
    ball_subset_closedBall (hsub (e.map_target hζ)).2
  classical
  let back : D.halfPlane → D.roots := fun ζ =>
    if hζ : ((ζ : ℂ), (0 : ℂ)) ∈ e.target then
      ⟨(ζ, ⟨(e.symm ((ζ : ℂ), 0)).2, hin ζ hζ⟩), by
        show D.slopeEq ((ζ : ℂ), (e.symm ((ζ : ℂ), 0)).2) = 0
        exact slopeEq_congr D (hinv ζ hζ).1 (hinv ζ hζ).2⟩
    else ⟨(ζ₀, c₀), hx⟩
  have hback : ∀ (ζ : D.halfPlane) (hζ : ((ζ : ℂ), (0 : ℂ)) ∈ e.target), back ζ =
      ⟨(ζ, ⟨(e.symm ((ζ : ℂ), 0)).2, hin ζ hζ⟩),
        slopeEq_congr D (hinv ζ hζ).1 (hinv ζ hζ).2⟩ := fun ζ hζ => dif_pos hζ
  have hmap : ∀ y : D.roots, ((y.1.1 : ℂ), (y.1.2 : ℂ)) ∈ e.source →
      ((y.1.1 : ℂ), (0 : ℂ)) ∈ e.target := fun y hy => by
    have h := e.map_source hy
    rw [he] at h
    rwa [show D.slopeEq ((y.1.1 : ℂ), (y.1.2 : ℂ)) = 0 from y.2] at h
  let φ : OpenPartialHomeomorph D.roots D.halfPlane :=
    { toFun := D.rootProj
      invFun := back
      source := {y | ((y.1.1 : ℂ), (y.1.2 : ℂ)) ∈ e.source}
      target := {ζ | ((ζ : ℂ), (0 : ℂ)) ∈ e.target}
      map_source' := hmap
      map_target' := fun ζ (hζ : ((ζ : ℂ), (0 : ℂ)) ∈ e.target) => by
        simp only [back, dif_pos hζ]
        show ((ζ : ℂ), (e.symm ((ζ : ℂ), 0)).2) ∈ e.source
        convert e.map_target hζ using 1
        exact Prod.ext (hinv ζ hζ).1.symm rfl
      left_inv' := fun y (hy : ((y.1.1 : ℂ), (y.1.2 : ℂ)) ∈ e.source) => by
        simp only [back, rootProj, dif_pos (hmap y hy)]
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        have h := e.left_inv hy
        rw [he, show D.slopeEq ((y.1.1 : ℂ), (y.1.2 : ℂ)) = 0 from y.2] at h
        exact congrArg Prod.snd h
      right_inv' := fun ζ (hζ : ((ζ : ℂ), (0 : ℂ)) ∈ e.target) => by
        simp only [back, rootProj, dif_pos hζ]
      open_source := e.open_source.preimage (by fun_prop)
      open_target := e.open_target.preimage (by fun_prop)
      continuousOn_toFun := D.continuous_rootProj.continuousOn
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hs : Continuous fun ζ : {ζ : D.halfPlane | ((ζ : ℂ), (0 : ℂ)) ∈ e.target} =>
            (e.symm ((ζ.1 : ℂ), 0)).2 :=
          continuous_snd.comp (e.continuousOn_symm.comp_continuous (by fun_prop) fun ζ => ζ.2)
        refine Continuous.congr (Continuous.subtype_mk (continuous_subtype_val.prodMk
          (hs.subtype_mk fun ζ => hin ζ.1 ζ.2)) (fun ζ => ?_)) fun ζ => ?_
        · show D.slopeEq ((ζ.1 : ℂ), (e.symm ((ζ.1 : ℂ), 0)).2) = 0
          exact slopeEq_congr D (hinv ζ.1 ζ.2).1 (hinv ζ.1 ζ.2).2
        · exact (hback ζ.1 ζ.2).symm }
  exact ⟨φ, hmem, rfl⟩

/-- Only finitely many roots lie over one point. -/
theorem finite_fibre (ζ : D.halfPlane) : (D.rootProj ⁻¹' {ζ}).Finite := by
  have : CompactSpace (closedBall (0 : ℂ) D.C) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine IsCompact.finite ?_ (.of_openPartialHomeomorph D.rootProj subset_rfl fun e _ => ?_)
  · have h : IsCompact (({ζ} : Set D.halfPlane) ×ˢ (Set.univ : Set (closedBall (0 : ℂ) D.C))) :=
      isCompact_singleton.prod isCompact_univ
    convert D.isClosed_roots.isClosedEmbedding_subtypeVal.isCompact_preimage h using 1
    ext y
    simp [rootProj]
  · obtain ⟨φ, hφ, heq⟩ := D.isLocalHomeomorph_rootProj e
    exact ⟨φ, hφ, heq.symm⟩

/-- The roots form a covering of the half plane. -/
theorem isCoveringMap_rootProj : IsCoveringMap D.rootProj := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact D.isClosedMap_rootProj.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun ζ _ => D.finite_fibre ζ) D.isLocalHomeomorph_rootProj.isLocalHomeomorphOn

/-- Through every zero runs a unique continuous section. -/
theorem existsUnique_section (e : D.roots) :
    ∃! F : C(D.halfPlane, D.roots), F (D.rootProj e) = e ∧ ∀ ζ, D.rootProj (F ζ) = ζ := by
  have : ContractibleSpace D.halfPlane := D.convex_halfPlane.contractibleSpace ⟨_, (D.rootProj e).2⟩
  have : LocallyPathConnectedSpace D.halfPlane := D.isOpen_halfPlane.locallyPathConnectedSpace
  obtain ⟨F, ⟨h1, h2⟩, huniq⟩ := D.isCoveringMap_rootProj.existsUnique_continuousMap_lifts
    (ContinuousMap.id _) (D.rootProj e) e rfl
  exact ⟨F, ⟨h1, congrFun h2⟩, fun F' h => huniq F' ⟨h.1, funext h.2⟩⟩

/-- Two sections that agree at one point agree. -/
theorem section_ext {F F' : C(D.halfPlane, D.roots)} (hF : ∀ ζ, D.rootProj (F ζ) = ζ)
    (hF' : ∀ ζ, D.rootProj (F' ζ) = ζ) {ζ : D.halfPlane} (h : F ζ = F' ζ) : F = F' :=
  (D.existsUnique_section (F ζ)).unique ⟨by rw [hF], hF⟩ ⟨by rw [hF, ← h], hF'⟩

/-- The half plane is invariant under one period. -/
theorem add_period_mem_halfPlane {ζ : ℂ} (hζ : ζ ∈ D.halfPlane) :
    ζ + 2 * Real.pi * I ∈ D.halfPlane := by
  show (ζ + 2 * Real.pi * I).re < _
  rw [show (ζ + 2 * Real.pi * I).re = ζ.re by simp]
  exact hζ

/-- The slope equation is periodic. -/
theorem slopeEq_add_period (ζ c : ℂ) :
    D.slopeEq (ζ + 2 * Real.pi * I, c) = D.slopeEq (ζ, c) := by
  simp [slopeEq, point, exp_add]

/-- Every point of the half plane has a root over it. -/
theorem exists_zero_over {ζ : ℂ} (hζ : ζ ∈ D.halfPlane) :
    ∃ c : ℂ, ‖c‖ ≤ D.C ∧ D.slopeEq (ζ, c) = 0 := by
  obtain ⟨y, hy, hG⟩ := D.exists_root (exp ζ) (exp_ne_zero _) (D.norm_exp_lt hζ)
  refine ⟨y / exp ζ, ?_, ?_⟩
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (exp_ne_zero _))]
    exact hy
  · show G (exp ζ, y / exp ζ * exp ζ) = 0
    rwa [div_mul_cancel₀ _ (exp_ne_zero _)]

/-- **The branches exist.** -/
theorem exists_branches : Nonempty D.Branches := by
  classical
  obtain ⟨ζ₀, hζ₀⟩ : ∃ ζ : ℂ, ζ ∈ D.halfPlane :=
    ⟨((Real.log D.δ - 1 : ℝ) : ℂ), by simp [halfPlane]⟩
  set b : D.halfPlane := ⟨ζ₀, hζ₀⟩
  have : Finite (D.rootProj ⁻¹' {b} : Set D.roots) := D.finite_fibre b
  obtain ⟨m, ⟨idx⟩⟩ := Finite.exists_equiv_fin (D.rootProj ⁻¹' {b} : Set D.roots)
  have hsec : ∀ i : Fin m, ∃ F : C(D.halfPlane, D.roots),
      F b = (idx.symm i).1 ∧ ∀ ζ, D.rootProj (F ζ) = ζ := fun i => by
    obtain ⟨F, ⟨h1, h2⟩, -⟩ := D.existsUnique_section (idx.symm i).1
    rw [show D.rootProj (idx.symm i).1 = b from (idx.symm i).2] at h1
    exact ⟨F, h1, h2⟩
  choose F hFb hF using hsec
  let v : Fin m → ℂ → ℂ := fun i ζ => if hζ : ζ ∈ D.halfPlane then ((F i ⟨ζ, hζ⟩).1.2 : ℂ) else 0
  have hv : ∀ i ζ (hζ : ζ ∈ D.halfPlane), v i ζ = ((F i ⟨ζ, hζ⟩).1.2 : ℂ) :=
    fun i ζ hζ => dif_pos hζ
  have hmemv : ∀ i ζ, ζ ∈ D.halfPlane → ‖v i ζ‖ ≤ D.C ∧ D.slopeEq (ζ, v i ζ) = 0 := by
    intro i ζ hζ
    rw [hv i ζ hζ]
    refine ⟨mem_closedBall_zero_iff.1 (F i ⟨ζ, hζ⟩).1.2.2, ?_⟩
    have h := (F i ⟨ζ, hζ⟩).2
    change D.slopeEq (((F i ⟨ζ, hζ⟩).1.1 : ℂ), _) = 0 at h
    rwa [show (F i ⟨ζ, hζ⟩).1.1 = ⟨ζ, hζ⟩ from hF i _] at h
  have hinj : ∀ i j ζ, ζ ∈ D.halfPlane → v i ζ = v j ζ → i = j := by
    intro i j ζ hζ h
    rw [hv i ζ hζ, hv j ζ hζ] at h
    have he : F i ⟨ζ, hζ⟩ = F j ⟨ζ, hζ⟩ :=
      Subtype.ext (Prod.ext ((hF i _).trans (hF j _).symm) (Subtype.ext h))
    have := D.section_ext (hF i) (hF j) he
    apply idx.symm.injective
    exact Subtype.ext (by rw [← hFb i, ← hFb j, this])
  have hex : ∀ ζ, ζ ∈ D.halfPlane → ∀ c : ℂ, ‖c‖ ≤ D.C → D.slopeEq (ζ, c) = 0 → ∃ i, v i ζ = c := by
    intro ζ hζ c hc h0
    obtain ⟨S, ⟨hS1, hS2⟩, -⟩ :=
      D.existsUnique_section ⟨(⟨ζ, hζ⟩, ⟨c, mem_closedBall_zero_iff.2 hc⟩), h0⟩
    refine ⟨idx ⟨S b, hS2 b⟩, ?_⟩
    have : F (idx ⟨S b, hS2 b⟩) = S :=
      D.section_ext (hF _) hS2 (ζ := b) (by rw [hFb, Equiv.symm_apply_apply])
    rw [hv _ ζ hζ, this]
    exact congrArg (fun y : D.roots => (y.1.2 : ℂ)) hS1
  have hcont : ∀ i, ContinuousOn (v i) D.halfPlane := fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_subtype_val.comp (F i).continuous))) fun ζ => ?_
    rw [Set.domRestrict_apply, hv i ζ.1 ζ.2]
    rfl
  have hsmooth : ∀ i, ContDiffOn ℂ ∞ (v i) D.halfPlane := by
    intro i ζ hζ
    obtain ⟨hc, h0⟩ := hmemv i ζ hζ
    obtain ⟨e, hmem, -, he, hdiff⟩ := exists_implicit_chart D.isOpen_window D.contDiffOn_slopeEq
      (p := (ζ, v i ζ)) ⟨hζ, mem_ball_zero_iff.2 (D.norm_slope_lt (q := (ζ, v i ζ)) hζ hc h0)⟩
      (D.fderiv_slopeEq_ne_zero (q := (ζ, v i ζ)) hζ hc h0)
    rw [h0] at hdiff
    have hev : ∀ᶠ ζ' in 𝓝 ζ, (e.symm (ζ', (0 : ℂ))).2 = v i ζ' := by
      have hnhds := D.isOpen_halfPlane.mem_nhds hζ
      have hpair : ContinuousAt (fun ζ' => (ζ', v i ζ')) ζ :=
        continuousAt_id.prodMk ((hcont i).continuousAt hnhds)
      filter_upwards [hnhds, hpair.preimage_mem_nhds (e.open_source.mem_nhds hmem)] with ζ' h' hs
      have h := e.left_inv hs
      rw [he, show D.slopeEq (ζ', v i ζ') = 0 from (hmemv i ζ' h').2] at h
      exact congrArg Prod.snd h
    exact ((contDiffAt_snd.comp ζ
      (hdiff.comp ζ (contDiffAt_id.prodMk contDiffAt_const))).congr_of_eventuallyEq
      (hev.mono fun _ h => h.symm)).contDiffWithinAt
  have hturn : ∀ i, ∃ j, ∀ ζ, ζ ∈ D.halfPlane → v i (ζ + 2 * Real.pi * I) = v j ζ := by
    intro i
    have hS0 : ∀ ζ : D.halfPlane, (ζ, (⟨v i (ζ.1 + 2 * Real.pi * I),
        mem_closedBall_zero_iff.2 (hmemv i _ (D.add_period_mem_halfPlane ζ.2)).1⟩ :
          closedBall (0 : ℂ) D.C)) ∈ D.roots := fun ζ => by
      show D.slopeEq (ζ.1, v i _) = 0
      rw [← slopeEq_add_period]
      exact (hmemv i _ (D.add_period_mem_halfPlane ζ.2)).2
    let S : C(D.halfPlane, D.roots) :=
      ⟨fun ζ => ⟨_, hS0 ζ⟩, (continuous_id.prodMk (((hcont i).comp_continuous
        (continuous_subtype_val.add continuous_const)
          fun ζ => D.add_period_mem_halfPlane ζ.2).subtype_mk _)).subtype_mk hS0⟩
    refine ⟨idx ⟨S b, rfl⟩, fun ζ hζ => ?_⟩
    have hS : F (idx ⟨S b, rfl⟩) = S :=
      D.section_ext (hF _) (fun _ => rfl) (ζ := b) (by rw [hFb, Equiv.symm_apply_apply])
    rw [hv _ ζ hζ, hS]
    rfl
  choose σ hσ using hturn
  have hσinj : Function.Injective σ := fun i j h =>
    hinj i j _ (D.add_period_mem_halfPlane hζ₀) (by rw [hσ i ζ₀ hζ₀, hσ j ζ₀ hζ₀, h])
  obtain ⟨c, hc, h0⟩ := D.exists_zero_over hζ₀
  refine ⟨⟨m, v, Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσinj),
    Fin.pos_iff_nonempty.2 ⟨(hex ζ₀ hζ₀ c hc h0).choose⟩, hsmooth, fun i ζ hζ =>
      D.norm_slope_lt (q := (ζ, v i ζ)) hζ (hmemv i ζ hζ).1 (hmemv i ζ hζ).2,
    fun i ζ hζ => (hmemv i ζ hζ).2, hinj, hex, fun i ζ hζ => hσ i ζ hζ⟩⟩

variable {D}

namespace Branches

variable (B : D.Branches)

/-- The slope of a branch is holomorphic on the half plane. -/
theorem differentiableOn (i : Fin B.m) : DifferentiableOn ℂ (B.v i) D.halfPlane :=
  (B.contDiffOn i).differentiableOn (by simp)

/-- Far to the left the slopes vary slowly. -/
theorem norm_deriv_lt_one (i : Fin B.m) {ζ : ℂ} (hζ : ζ.re + D.C + 1 < Real.log D.δ) :
    ‖deriv (B.v i) ζ‖ < 1 := by
  have hC : 0 < D.C := lt_of_lt_of_le one_pos D.one_le
  have hr : 0 < D.C + 1 := by linarith
  have hsub : closedBall ζ (D.C + 1) ⊆ D.halfPlane := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    show z.re < _
    have := (abs_re_le_norm (z - ζ)).trans hz
    rw [sub_re] at this
    linarith [le_abs_self (z.re - ζ.re)]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ fun z hz =>
    (B.norm_lt i z (hsub (sphere_subset_closedBall hz))).le).trans_lt ?_
  · refine DifferentiableOn.diffContOnCl ((B.differentiableOn i).mono ?_)
    rw [closure_ball _ hr.ne']
    exact hsub
  · rw [div_lt_one hr]
    linarith

end Branches

end RootDisc

end SkeinStructure.PlaneCurve
