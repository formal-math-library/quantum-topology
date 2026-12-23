import Canon.Other.Proofs.Skein.Stated.Bigon
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Strip coordinates on the bigon

The punctured bigon is a strip: the point with coordinates `(x, y)`, `x` between `0` and `1` and
`y` any number, lies on the chord through the disc at height `y / √(1 + y²)`, at time `x`. The
left edge is `x = 0`, the right edge `x = 1`.
-/

noncomputable section

open Set Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Bigon

open SmoothDisc

/-- The factor `1 / √(1 + y²)` of the strip coordinates. -/
def stripScale (y : ℝ) : ℝ := (√(1 + y ^ 2))⁻¹

lemma stripScale_pos (y : ℝ) : 0 < stripScale y := inv_pos.2 (Real.sqrt_pos.2 (by positivity))

lemma stripScale_sq (y : ℝ) : stripScale y ^ 2 * (1 + y ^ 2) = 1 := by
  rw [stripScale, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀]
  positivity

lemma sq_mul_stripScale_lt (y : ℝ) : (y * stripScale y) ^ 2 < 1 := by
  nlinarith [stripScale_sq y, stripScale_pos y]

lemma contDiff_stripScale : ContDiff ℝ ∞ stripScale :=
  ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ => by positivity).inv
    fun _ => (Real.sqrt_pos.2 (by positivity)).ne'

lemma hasDerivAt_stripScale (y : ℝ) :
    HasDerivAt stripScale (-y * stripScale y ^ 3) y := by
  have h : 0 < 1 + y ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h
  refine ((((hasDerivAt_id y).pow 2).const_add 1).sqrt h.ne').inv hs.ne' |>.congr_deriv ?_
  simp only [stripScale, id_eq]
  field_simp
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_div_assoc]
  rw [div_self (by positivity), mul_one]

/-- Strip coordinates in the plane of the disc. -/
def stripPlane (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Canon.planePoint ((2 * x - 1) * stripScale y) (y * stripScale y)

/-- The point of the bigon with the given strip coordinates. -/
def stripPoint (x y : ℝ) : bigon.punctured :=
  ⟨clamp (stripPlane x y), mem_punctured (sq_point_lt (sq_mul_stripScale_lt y))⟩

lemma norm_stripPlane_sq (x y : ℝ) :
    ‖stripPlane x y‖ ^ 2 = 1 - 4 * x * (1 - x) * stripScale y ^ 2 := by
  rw [norm_sq_plane]
  simp only [stripPlane, planePoint_zero, planePoint_one]
  linear_combination stripScale_sq y

lemma norm_stripPlane_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) : ‖stripPlane x y‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_stripPlane_sq]
  nlinarith [mul_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2)) (sq_nonneg (stripScale y))]

lemma val_stripPoint {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    SmoothDisc.val (stripPoint x y).1 = stripPlane x y :=
  val_clamp (norm_stripPlane_le hx y)

lemma mul_stripScale_injective : Function.Injective fun y : ℝ => y * stripScale y := by
  intro a b h
  simp only at h
  have e : stripScale a = stripScale b := by
    have h2 : stripScale a ^ 2 = stripScale b ^ 2 := by
      linear_combination stripScale_sq a - stripScale_sq b -
        (a * stripScale a + b * stripScale b) * h
    exact (sq_eq_sq₀ (stripScale_pos a).le (stripScale_pos b).le).1 h2
  rw [e] at h
  exact mul_right_cancel₀ (stripScale_pos b).ne' h

lemma stripPoint_inj {x x' y y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (h : stripPoint x y = stripPoint x' y') : x = x' ∧ y = y' := by
  have h' := congrArg (fun p : bigon.punctured => SmoothDisc.val p.1) h
  simp only [val_stripPoint hx, val_stripPoint hx', stripPlane] at h'
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'
  simp only [planePoint_zero, planePoint_one] at h0 h1
  obtain rfl := mul_stripScale_injective h1
  exact ⟨by linarith [mul_right_cancel₀ (stripScale_pos y).ne' h0], rfl⟩

lemma isBoundaryPoint_stripPoint {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    (𝓡∂ 2).IsBoundaryPoint (stripPoint x y) ↔ x = 0 ∨ x = 1 := by
  have key : ‖SmoothDisc.val (stripPoint x y).1‖ = 1 ↔ x = 0 ∨ x = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, val_stripPoint hx,
      norm_stripPlane_sq, sub_eq_self]
    simp [(stripScale_pos y).ne', sub_eq_zero, eq_comm (a := (1 : ℝ))]
  exact (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (x := stripPoint x y)).trans
    (SmoothDisc.mem_boundary_iff.trans key)

lemma isInteriorPoint_stripPoint {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    (𝓡∂ 2).IsInteriorPoint (stripPoint x y) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    isBoundaryPoint_stripPoint (Ioo_subset_Icc_self hx)]
  rintro (rfl | rfl)
  exacts [lt_irrefl _ hx.1, lt_irrefl _ hx.2]

lemma eq_of_sameBoundaryEdge_stripPoint {x x' y y' : ℝ} (hx : x = 0 ∨ x = 1)
    (hx' : x' = 0 ∨ x' = 1) (h : SameBoundaryEdge (stripPoint x y) (stripPoint x' y')) :
    x = x' := by
  by_contra hne
  set B := (𝓡∂ 2).boundary bigon.punctured
  let f : bigon.punctured → ℝ := fun p => SmoothDisc.val p.1 0
  have hB : stripPoint x y ∈ B := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  have hc : Continuous f :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_val).comp continuous_subtype_val
  have hp := (isPreconnected_connectedComponentIn (F := B) (x := stripPoint x y)).image f
    hc.continuousOn
  have m1 : f (stripPoint x y) ∈ f '' connectedComponentIn B (stripPoint x y) :=
    ⟨_, mem_connectedComponentIn hB, rfl⟩
  have m2 : f (stripPoint x' y') ∈ f '' connectedComponentIn B (stripPoint x y) := ⟨_, h, rfl⟩
  have e : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → f (stripPoint a b) = (2 * a - 1) * stripScale b :=
    fun ha => by simp [f, val_stripPoint ha, stripPlane]
  have h0 : (0 : ℝ) ∈ f '' connectedComponentIn B (stripPoint x y) := by
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> try exact absurd rfl hne
    · exact hp.Icc_subset m1 m2 ⟨by rw [e (by simp)]; linarith [stripScale_pos y],
        by rw [e (by simp)]; linarith [stripScale_pos y']⟩
    · exact hp.Icc_subset m2 m1 ⟨by rw [e (by simp)]; linarith [stripScale_pos y'],
        by rw [e (by simp)]; linarith [stripScale_pos y]⟩
  obtain ⟨p, hp, hp0⟩ := h0
  have hb : ‖SmoothDisc.val p.1‖ = 1 := SmoothDisc.mem_boundary_iff.1
    ((ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (x := p)).1
      (connectedComponentIn_subset B _ hp))
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_plane] at hb
  simp only [f] at hp0
  classical
  have key : ∀ w : SmoothDisc, w.val 0 = 0 → w.val 1 = 1 ∨ w.val 1 = -1 →
      w ∈ ({clamp (Canon.planePoint 0 1), clamp (Canon.planePoint 0 (-1))} :
        Finset SmoothDisc) := by
    intro w h0 h1
    simp only [Finset.mem_insert, Finset.mem_singleton, ← val_injective.eq_iff]
    rw [val_clamp_planePoint (by norm_num), val_clamp_planePoint (by norm_num)]
    exact h1.imp (fun e => plane_ext h0 e) fun e => plane_ext h0 e
  rw [hp0] at hb
  exact p.2 (key p.1 hp0 (sq_eq_one_iff.1 (by linarith)))

/-! ### Smooth curves -/

section Smooth

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x y : P → ℝ} {s : Set P}

lemma contMDiffOn_stripPoint (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (h01 : ∀ p ∈ s, x p ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, P) (𝓡∂ 2) ∞ (fun p => stripPoint (x p) (y p)) s := by
  intro p₀ hp₀
  have hw := contDiff_stripScale.comp hy
  have hc : ∀ p, ContDiffAt ℝ ∞ (fun p => stripPlane (x p) (y p)) p := fun p =>
    contDiffAt_planePoint (((contDiffAt_const.mul hx.contDiffAt).sub contDiffAt_const).mul
      hw.contDiffAt) (hy.contDiffAt.mul hw.contDiffAt)
  have hp : Continuous fun p => clamp (stripPlane (x p) (y p)) :=
    continuous_clamp.comp (continuous_iff_continuousAt.2 fun p => (hc p).continuousAt)
  set z := clamp (stripPlane (x p₀) (y p₀))
  have hJ : ContDiffAt ℝ ∞ (chartFun (chartIndex z)) (stripPlane (x p₀) (y p₀)) := by
    rw [← val_stripPoint (h01 p₀ hp₀)]
    exact contDiffAt_chartFun (mem_chartDomain_chartIndex _)
  have he : extChartAt (𝓡∂ 2) (stripPoint (x p₀) (y p₀)) ∘ (fun p => stripPoint (x p) (y p))
      =ᶠ[𝓝[s] p₀] chartFun (chartIndex z) ∘ fun p => stripPlane (x p) (y p) := by
    filter_upwards [nhdsWithin_le_nhds ((continuous_val.comp hp).continuousAt.preimage_mem_nhds
        ((isOpen_chartDomain _).mem_nhds (mem_chartDomain_chartIndex z))),
      self_mem_nhdsWithin] with p hp hp'
    exact (coe_extChartAt hp).trans (congrArg _ (val_stripPoint (h01 p hp') _))
  refine contMDiffWithinAt_iff_target.2 ⟨(hp.subtype_mk _).continuousWithinAt, ?_⟩
  exact ((hJ.comp p₀ (hc p₀)).contMDiffAt |>.contMDiffWithinAt).congr_of_eventuallyEq he
    (he.self_of_nhdsWithin hp₀)

end Smooth

/-- The framed point over the strip point `(x, y)` at height `z`, with vertical vector of length
`r`. -/
def stripFrame (x y z r : ℝ) : FramedPoint bigon.punctured :=
  ⟨(stripPoint x y, z), ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩

lemma contMDiffOn_stripFrame {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x y z r : P → ℝ} {s : Set P} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hz : ContDiff ℝ ∞ z) (hr : ContDiff ℝ ∞ r) (h01 : ∀ p ∈ s, x p ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞
      (fun p => stripFrame (x p) (y p) (z p) (r p)) s := by
  have h₁ : ContMDiffOn 𝓘(ℝ, P) (𝓡∂ 2).tangent ∞
      (fun p => zeroSection (EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓡∂ 2) : bigon.punctured → Type _) (stripPoint (x p) (y p))) s :=
    (contMDiff_zeroSection ℝ _).comp_contMDiffOn (contMDiffOn_stripPoint hx hy h01)
  have h₂ : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, ℝ).tangent ∞
      (fun p => (⟨z p, r p⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    intro p
    rw [contMDiffAt_totalSpace]
    exact ⟨hz.contMDiff p, by
      simpa [TangentBundle.trivializationAt_apply] using! hr.contMDiff p⟩
  exact contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (h₁.prodMk h₂.contMDiffOn)

/-! ### Velocities -/

/-- The velocity of a curve in strip coordinates, read in the plane of the disc. -/
def stripVelocity (x y x' y' : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Canon.planePoint (2 * x' * stripScale y - (2 * x - 1) * y * stripScale y ^ 3 * y')
    (y' * stripScale y ^ 3)

lemma hasDerivAt_stripPlane {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun u => stripPlane (x u) (y u)) (stripVelocity (x t) (y t) x' y') t := by
  have hw := (hasDerivAt_stripScale (y t)).comp t hy
  have h0 : HasDerivAt (fun u => (2 * x u - 1) * stripScale (y u))
      (2 * x' * stripScale (y t) - (2 * x t - 1) * y t * stripScale (y t) ^ 3 * y') t :=
    (((hx.const_mul 2).sub_const 1).mul hw).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  have h1 : HasDerivAt (fun u => y u * stripScale (y u)) (y' * stripScale (y t) ^ 3) t :=
    (hy.mul hw).congr_deriv (by
      simp only [Function.comp_apply]
      linear_combination (-(y' * stripScale (y t))) * stripScale_sq (y t))
  have e : ∀ a b : ℝ, Canon.planePoint a b =
      a • Canon.planePoint 1 0 + b • Canon.planePoint 0 1 := fun a b => by
    refine plane_ext ?_ ?_ <;> simp
  simp only [stripPlane, stripVelocity]
  rw [e, show (fun u => Canon.planePoint ((2 * x u - 1) * stripScale (y u))
    (y u * stripScale (y u))) = _ from funext fun u => e _ _]
  exact (h0.smul_const _).add (h1.smul_const _)

lemma stripVelocity_ne_zero {x y x' y' : ℝ} (h : x' ≠ 0 ∨ y' ≠ 0) :
    stripVelocity x y x' y' ≠ 0 := by
  intro e
  have e1 : y' * stripScale y ^ 3 = 0 := by
    simpa [stripVelocity] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
  obtain rfl : y' = 0 := (mul_eq_zero.1 e1).resolve_right (pow_pos (stripScale_pos y) 3).ne'
  have e0 : 2 * x' * stripScale y = 0 := by
    simpa [stripVelocity] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
  simp [(stripScale_pos y).ne'] at e0
  exact h.elim (fun h => h e0) (fun h => h rfl)

variable {x y : ℝ → ℝ}

lemma hasMFDerivWithinAt_stripCurve (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) {s : Set ℝ}
    {t : ℝ} (ht : t ∈ s) (h01 : ∀ u ∈ s, x u ∈ Icc (0 : ℝ) 1) :
    HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun u => stripPoint (x u) (y u)) s t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (chartJac (stripPoint (x t) (y t)).1
        (stripVelocity (x t) (y t) (deriv x t) (deriv y t)))) := by
  refine ⟨((contMDiffOn_stripPoint hx hy h01) t ht).continuousWithinAt, ?_⟩
  set z := (stripPoint (x t) (y t)).1
  have hd := mem_chartDomain_chartIndex z
  have hJ : HasFDerivAt (chartFun (chartIndex z)) (chartJac z) (stripPlane (x t) (y t)) := by
    rw [← val_stripPoint (h01 t ht)]
    exact (hasUnitJacobian_chartFun hd).1.hasFDerivAt
  have hv := hasDerivAt_stripPlane (hx.differentiable (by simp) t).hasDerivAt
    (hy.differentiable (by simp) t).hasDerivAt
  have h := (hJ.comp_hasDerivAt t hv).hasDerivWithinAt (s := s)
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, preimage_id, inter_univ,
    Function.comp_id, id_eq]
  have he : extChartAt (𝓡∂ 2) (stripPoint (x t) (y t)) ∘ (fun u => stripPoint (x u) (y u))
      =ᶠ[𝓝[s] t] chartFun (chartIndex z) ∘ fun u => stripPlane (x u) (y u) := by
    filter_upwards [nhdsWithin_le_nhds ((continuous_val.comp (continuous_clamp.comp
        (continuous_iff_continuousAt.2 fun u => (hasDerivAt_stripPlane
          (hx.differentiable (by simp) u).hasDerivAt
          (hy.differentiable (by simp) u).hasDerivAt).continuousAt))).continuousAt.preimage_mem_nhds
        ((isOpen_chartDomain _).mem_nhds hd)), self_mem_nhdsWithin] with u hu hu'
    exact (coe_extChartAt hu).trans (congrArg _ (val_stripPoint (h01 u hu') _))
  exact h.hasFDerivWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin ht)

lemma chartJac_ne_zero (z : SmoothDisc) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    chartJac z v ≠ 0 := by
  intro h
  refine hv (plane_ext ?_ ?_)
  · have := cross_chartJac z v (Canon.planePoint 0 1)
    simp only [h, cross] at this
    simpa using this.symm
  · have := cross_chartJac z v (Canon.planePoint 1 0)
    simp only [h, cross] at this
    simpa using this.symm

/-- At the edges a curve meets the boundary transversally exactly if its first coordinate moves. -/
lemma chartJac_stripVelocity_end {x₀ : ℝ} (hx₀ : x₀ = 0 ∨ x₀ = 1) (y₀ : ℝ) {x' y' : ℝ}
    (h : x' ≠ 0) : chartJac (stripPoint x₀ y₀).1 (stripVelocity x₀ y₀ x' y') 0 ≠ 0 := by
  have hI : x₀ ∈ Icc (0 : ℝ) 1 := by rcases hx₀ with rfl | rfl <;> simp
  set z := (stripPoint x₀ y₀).1
  have hv : SmoothDisc.val z = stripPlane x₀ y₀ := val_stripPoint hI y₀
  have hd : HasFDerivAt (chartFun (chartIndex z)) (chartJac z) (stripPlane x₀ y₀) := by
    rw [← hv]
    exact (hasUnitJacobian_chartFun (mem_chartDomain_chartIndex z)).1.hasFDerivAt
  have h0 : HasDerivAt (fun u => chartFun (chartIndex z) (stripPlane (x₀ + u * x') (y₀ + u * y')) 0)
      (chartJac z (stripVelocity x₀ y₀ x' y') 0) 0 := by
    have hl : ∀ a b : ℝ, HasDerivAt (fun u => a + u * b) b 0 := fun a b => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    have hp := hasDerivAt_stripPlane (hl x₀ x') (hl y₀ y')
    simp only [zero_mul, add_zero] at hp
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd.comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp))
  have hn : ¬ ‖SmoothDisc.val z‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), hv, norm_stripPlane_sq]
    rcases hx₀ with rfl | rfl <;> simp
  have hs : ∀ b : ℝ, √(1 - (b * stripScale b) ^ 2) = stripScale b := fun b => by
    rw [show 1 - (b * stripScale b) ^ 2 = stripScale b ^ 2 by
      linear_combination (-1 : ℝ) * stripScale_sq b, Real.sqrt_sq (stripScale_pos b).le]
  have hlin : ∀ u : ℝ, HasDerivAt (fun u => stripScale (y₀ + u * y'))
      (deriv (fun u => stripScale (y₀ + u * y')) u) u := fun u =>
    ((hasDerivAt_stripScale _).differentiableAt.comp u (by fun_prop)).hasDerivAt
  intro hc
  rw [hc] at h0
  rcases hx₀ with rfl | rfl
  · have hi : chartIndex z = some 2 := by
      have h0' : SmoothDisc.val z 0 = -stripScale y₀ := by simp [hv, stripPlane]
      have := stripScale_pos y₀
      unfold chartIndex
      split_ifs with h₁ h₂ h₃ <;> first | rfl | exact absurd h₁ hn | linarith
    have e : ∀ u, chartFun (chartIndex z) (stripPlane (0 + u * x') (y₀ + u * y')) 0 =
        2 * (u * x') * stripScale (y₀ + u * y') := fun u => by
      simp [hi, chartFun, boundaryFold, planeTurn_apply, turnCos, turnSin, stripPlane, hs]
      ring
    have h1 := ((((hasDerivAt_id (0 : ℝ)).mul_const x').const_mul 2).mul (hlin 0))
    have := (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => (e u).symm)).unique h1
    simp [h, (stripScale_pos y₀).ne'] at this
  · have hi : chartIndex z = some 0 := by
      have h0' : SmoothDisc.val z 0 = stripScale y₀ := by
        rw [hv]; norm_num [stripPlane]
      have := stripScale_pos y₀
      unfold chartIndex
      split_ifs with h₁ h₂ h₃ <;> first | rfl | exact absurd h₁ hn | linarith
    have e : ∀ u, chartFun (chartIndex z) (stripPlane (1 + u * x') (y₀ + u * y')) 0 =
        -(2 * (u * x') * stripScale (y₀ + u * y')) := fun u => by
      rw [hi, chartFun_zero_of_right]; simp [stripPlane, hs]; ring
    have h1 := ((((hasDerivAt_id (0 : ℝ)).mul_const x').const_mul 2).mul (hlin 0)).neg
    have := (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => (e u).symm)).unique h1
    simp [h, (stripScale_pos y₀).ne'] at this

lemma arcVelocity_stripFrame {z : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hz : ContDiff ℝ ∞ z) (h01 : ∀ u ∈ Icc (0 : ℝ) 1, x u ∈ Icc (0 : ℝ) 1) (r : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    arcVelocity (fun u => (stripFrame (x u) (y u) (z u) r).proj) t =
      (chartJac (stripPoint (x t) (y t)).1
        (stripVelocity (x t) (y t) (deriv x t) (deriv y t)), deriv z t) := by
  have h := (hasMFDerivWithinAt_stripCurve hx hy ht h01).prodMk
    ((hz.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
      (s := Icc 0 1)).hasFDerivWithinAt.hasMFDerivWithinAt
  have hu := (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt (E := ℝ)
  show mfderivWithin 𝓘(ℝ) thickeningModel
    (fun u => (stripFrame (x u) (y u) (z u) r).proj) (Icc 0 1) t _ = _
  rw [show mfderivWithin 𝓘(ℝ) thickeningModel
    (fun u => (stripFrame (x u) (y u) (z u) r).proj) (Icc 0 1) t = _ from h.mfderivWithin hu]
  exact Prod.ext (one_smul ℝ _) (one_smul ℝ _)

lemma curveVelocity_stripFrame {z : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hz : ContDiff ℝ ∞ z) (h01 : ∀ u, x u ∈ Icc (0 : ℝ) 1) (r : ℝ) (t : ℝ) :
    curveVelocity thickeningModel (fun u => (stripFrame (x u) (y u) (z u) r).proj) t =
      (chartJac (stripPoint (x t) (y t)).1
        (stripVelocity (x t) (y t) (deriv x t) (deriv y t)), deriv z t) := by
  have h := (hasMFDerivWithinAt_univ.1 (hasMFDerivWithinAt_stripCurve hx hy (mem_univ t)
    (fun u _ => h01 u))).prodMk
    ((hz.differentiable (by simp) t).hasDerivAt.hasFDerivAt.hasMFDerivAt)
  show mfderiv 𝓘(ℝ) thickeningModel (fun u => (stripFrame (x u) (y u) (z u) r).proj) t _ = _
  rw [show mfderiv 𝓘(ℝ) thickeningModel
    (fun u => (stripFrame (x u) (y u) (z u) r).proj) t = _ from h.mfderiv]
  exact Prod.ext (one_smul ℝ _) (one_smul ℝ _)

end Canon.Skein.Bigon

end
