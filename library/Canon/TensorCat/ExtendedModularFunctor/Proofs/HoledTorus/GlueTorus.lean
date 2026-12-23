/-
The two ends of a sphere with holes, glued to a flat torus.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Collapse
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Coordinates

/-!
# The ends glued to the torus

For a strip of width one the two ends of the sphere with two ends and holes glue to the flat torus
with the same holes: a point `exp (2πζ)` of the sphere goes to the class of `ζ - 1/2`.

## Main results

* `StatementNotions.HoledTorus.range_map_eq_span`: a map which pinches the line `x = 1/2` of the
  torus and keeps the first coordinate.
* `StatementNotions.HoledTorus.exists_gluing_torus`
-/

open Set Metric Topology AlgebraicTopology
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open Manifold.FlatTorus FurtherTheory.SMoveTorus

noncomputable section

namespace StatementNotions.HoledTorus

/-- A map of the torus which is constant on the line `x = 1/2` and through which the first
coordinate factors has the first winding class and its multiples as image in cohomology. -/
theorem range_map_eq_span {X : Type} [TopologicalSpace X] (c : C(Manifold.FlatTorus 2, X)) {p : X}
    (hp : ∀ q ∈ coordinateLine 0, c q = p) (g : C(X, AddCircle (1 : ℝ)))
    (hg : ∀ q, g (c q) = q 0) :
    LinearMap.range (singularCohomologyB.map ℝ ℝ 1 c) = ℝ ∙ windingClassOne ℝ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    rw [← classesVanishingOn_line_zero, classesVanishingOn, LinearMap.mem_ker,
      ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show c.comp (subsetIncl (coordinateLine (0 : Fin 2))) = ContinuousMap.const _ p from
        ContinuousMap.ext fun q => hp q q.2, singularCohomologyB.map_const ℝ ℝ one_ne_zero]
    rfl
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨singularCohomologyB.map ℝ ℝ 1 (horizontalCircle.comp g) (windingClassOne ℝ), ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (horizontalCircle.comp g).comp c = toLine 1 from ContinuousMap.ext fun q => by
        refine (congrArg (fun a => coordPoint a _) (hg q)).trans ?_
        show coordPoint (q 0) _ = Function.update q 1 _
        funext i
        fin_cases i
        · exact (Function.update_of_ne (a' := (1 : Fin 2)) (a := (0 : Fin 2))
            (f := fun j => q j) (by decide) _).symm
        · exact (Function.update_self (1 : Fin 2) _ fun j => q j).symm]
    exact map_toLine_windingClassOne

/-! ### The gluing map -/

/-- The point of the torus over a point of the sphere between the ends. -/
def stripMap (p : StereoSphere.S2) : Manifold.FlatTorus 2 :=
  torusPoint (Complex.log (coordinate p) / (2 * Real.pi) - 1 / 2)

theorem stripMap_expPoint (ζ : ℂ) :
    stripMap (StereoSphere.model (expPoint ζ : OnePoint ℂ)) = torusPoint (ζ - 1 / 2) := by
  have h2 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  have e : expPoint (Complex.log (expPoint ζ) / (2 * Real.pi)) = expPoint ζ := by
    rw [expPoint, mul_div_cancel₀ _ h2]
    exact Complex.exp_log (Complex.exp_ne_zero _)
  obtain ⟨n, hn⟩ := expPoint_eq_iff.1 e
  refine (congrArg (fun w => torusPoint (Complex.log w / (2 * Real.pi) - 1 / 2))
    (coordinate_model _)).trans ?_
  exact torusPoint_sub_half_eq_iff.2 ⟨0, n, by rw [hn, Int.cast_zero, add_zero]⟩

/-- Near a finite point but zero the gluing map is a branch of the logarithm. -/
theorem exists_branch {w : ℂ} (hw : w ≠ 0) : ∃ L : ℂ → ℂ, ContinuousAt L w ∧
    IsOrientationPreservingAt L w ∧ ∀ᶠ v : ℂ in 𝓝 w,
      stripMap (StereoSphere.model (v : OnePoint ℂ)) = torusPoint (L v - 1 / 2) := by
  obtain ⟨ζ, hζ⟩ := exists_expPoint_eq hw
  have h2 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  let L : ℂ → ℂ := fun v => Complex.log (v / w) / (2 * Real.pi) + ζ
  have hslit : ∀ᶠ v in 𝓝 w, v / w ∈ Complex.slitPlane :=
    (continuous_id.div_const w).continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (by simp [div_self hw]))
  have hder : ∀ v, v / w ∈ Complex.slitPlane → HasDerivAt L (1 / w / (v / w) / (2 * Real.pi)) v :=
    fun v hv => ((((hasDerivAt_id v).div_const w).clog hv).div_const _).add_const ζ
  have h1 := hslit.self_of_nhds
  refine ⟨L, (hder w h1).continuousAt, Complex.isOrientationPreservingAt_of_hasDerivAt (hder w h1)
    (div_ne_zero (div_ne_zero (one_div_ne_zero hw) (div_ne_zero hw hw)) h2)
    (hslit.mono fun v hv => (hder v hv).continuousAt), ?_⟩
  filter_upwards [hslit] with v hv
  have e : expPoint (L v) = v := by
    have hv0 : v / w ≠ 0 := Complex.slitPlane_ne_zero hv
    rw [expPoint, show 2 * Real.pi * L v = Complex.log (v / w) + 2 * Real.pi * ζ by
      rw [mul_add, mul_div_cancel₀ _ h2], Complex.exp_add, Complex.exp_log hv0]
    exact (congrArg (v / w * ·) hζ).trans (div_mul_cancel₀ v hw)
  rw [← stripMap_expPoint, e]

theorem continuousAt_stripMap {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt stripMap (StereoSphere.model (w : OnePoint ℂ)) := by
  obtain ⟨L, hL, -, he⟩ := exists_branch hw
  refine ((StereoSphere.model.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).continuousAt_iff
    (g := stripMap) (x := w)).1 ?_
  exact (continuous_torusPoint.continuousAt.comp (hL.sub continuousAt_const)).congr
    (he.mono fun _ h => h.symm)

theorem preservesOrientationAt_stripMap {w : ℂ} (hw : w ≠ 0) :
    Surface.PreservesOrientationAt (Manifold.FlatTorus.orientation 2)
      (fun v : ℂ => stripMap (StereoSphere.model (v : OnePoint ℂ))) w := by
  obtain ⟨L, -, hL, he⟩ := exists_branch hw
  exact ((preservesOrientationAt_torusPoint _).comp_right (g := fun v => L v - 1 / 2)
    ((isOrientationPreservingAt_sub_half _).comp hL)).congr (he.mono fun _ h => h.symm)

variable {κ : Type} [Finite κ] (H : Holes 1 κ)

theorem continuousOn_stripMap : ContinuousOn stripMap (annulus H).body := fun x hx => by
  obtain ⟨ζ, rfl, -⟩ := (mem_body_annulus_iff H).1 hx
  exact (continuousAt_stripMap (Complex.exp_ne_zero _)).continuousWithinAt

theorem image_body_stripMap : stripMap '' (annulus H).body = (torus H).body := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ζ, rfl, h⟩ := (mem_body_annulus_iff H).1 hx
    exact (mem_body_torus_iff H).2 ⟨ζ, stripMap_expPoint ζ, h⟩
  · obtain ⟨ζ, rfl, h⟩ := (mem_body_torus_iff H).1 hq
    exact ⟨_, (mem_body_annulus_iff H).2 ⟨ζ, rfl, h⟩, stripMap_expPoint ζ⟩

/-- The two ends correspond. -/
theorem seam_expPoint {ζ : ℂ} (hζ : ζ.re = 0) : (annulus H).Seam (.inl false) (.inl true)
    (StereoSphere.model (expPoint ζ : OnePoint ℂ))
    (StereoSphere.model (expPoint (ζ + 1) : OnePoint ℂ)) :=
  ⟨expPoint ζ, by rw [mem_sphere_zero_iff_norm, norm_expPoint, hζ, mul_zero, Real.exp_zero], rfl,
    ((annulusDisc_right H hζ).trans (by rw [Complex.ofReal_one])).symm⟩

theorem stripMap_eq_of_seam {x y : StereoSphere.S2}
    (h : (annulus H).Seam (.inl false) (.inl true) x y) : stripMap x = stripMap y := by
  obtain ⟨u, hu, rfl, rfl⟩ := h
  rw [mem_sphere_zero_iff_norm] at hu
  obtain ⟨ζ, rfl⟩ := exists_expPoint_eq (norm_pos_iff.1 (hu ▸ one_pos))
  rw [norm_expPoint, Real.exp_eq_one_iff, mul_eq_zero_iff_left Real.two_pi_pos.ne'] at hu
  refine (stripMap_expPoint ζ).trans (Eq.trans ?_
    (congrArg stripMap (annulusDisc_right H hu)).symm)
  rw [stripMap_expPoint]
  exact torusPoint_sub_half_eq_iff.2 ⟨-1, 0, by push_cast; ring⟩

theorem stripMap_eq_iff {x y : StereoSphere.S2} (hx : x ∈ (annulus H).body)
    (hy : y ∈ (annulus H).body) : stripMap x = stripMap y ↔ x = y ∨
      (annulus H).Seam (.inl false) (.inl true) x y ∨
        (annulus H).Seam (.inl false) (.inl true) y x := by
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨ζ, rfl, ⟨h0, h1⟩, -⟩ := (mem_body_annulus_iff H).1 hx
    obtain ⟨ξ, rfl, ⟨k0, k1⟩, -⟩ := (mem_body_annulus_iff H).1 hy
    rw [stripMap_expPoint, stripMap_expPoint] at e
    obtain ⟨m, n, hn⟩ := torusPoint_sub_half_eq_iff.1 e
    have hr : ζ.re = ξ.re + m := by simpa using congrArg Complex.re hn
    have hm : -1 ≤ m ∧ m ≤ 1 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) ≤ m),
      by exact_mod_cast (by linarith : (m : ℝ) ≤ 1)⟩
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by omega
    · exact Or.inl (congrArg (fun w : ℂ => StereoSphere.model (w : OnePoint ℂ))
        (expPoint_eq_iff.2 ⟨n, by rw [hn, Int.cast_zero, add_zero]⟩))
    · push_cast at hr
      have e' : expPoint ζ = expPoint (ξ + 1) := expPoint_eq_iff.2 ⟨n, by rw [hn, Int.cast_one]⟩
      rw [e']
      exact Or.inr (Or.inr (seam_expPoint H (by linarith)))
    · push_cast at hr
      have e' : expPoint ξ = expPoint (ζ + 1) := expPoint_eq_iff.2 ⟨-n, by rw [hn]; push_cast; ring⟩
      rw [e']
      exact Or.inr (Or.inl (seam_expPoint H (by linarith)))
  · rintro (rfl | h | h)
    exacts [rfl, stripMap_eq_of_seam H h, (stripMap_eq_of_seam H h).symm]

/-! ### The first coordinate -/

/-- The part of the sphere between the ends. -/
def between : Set StereoSphere.S2 :=
  {p | ∃ ζ : ℂ, p = StereoSphere.model (expPoint ζ : OnePoint ℂ) ∧ ζ.re ∈ Icc (0 : ℝ) 1}

/-- The closed discs at the ends. -/
def ends : Set StereoSphere.S2 :=
  annulusDisc H (.inl false) '' closedBall 0 1 ∪ annulusDisc H (.inl true) '' closedBall 0 1

omit [Finite κ] in
theorem isClosed_ends : IsClosed (ends H) :=
  (((isCompact_closedBall _ _).image_of_continuousOn (continuousOn_annulusDisc H _)).union
    ((isCompact_closedBall _ _).image_of_continuousOn (continuousOn_annulusDisc H _))).isClosed

theorem isClosed_between : IsClosed between := by
  have e : between = (fun w : ℂ => StereoSphere.model (w : OnePoint ℂ)) ''
      (closedBall 0 (Real.exp (2 * Real.pi * 1)) \ ball 0 1) := by
    ext p
    constructor
    · rintro ⟨ζ, rfl, h0, h1⟩
      exact ⟨_, ⟨mem_closedBall_zero_iff.2 (norm_expPoint_le.2 h1), fun h =>
        (mem_ball_zero_iff.1 h).not_ge (one_le_norm_expPoint.2 h0)⟩, rfl⟩
    · rintro ⟨w, ⟨h1, h0⟩, rfl⟩
      rw [mem_ball_zero_iff, not_lt] at h0
      obtain ⟨ζ, rfl⟩ := exists_expPoint_eq (norm_pos_iff.1 (one_pos.trans_le h0))
      exact ⟨ζ, rfl, one_le_norm_expPoint.1 h0, norm_expPoint_le.1 (mem_closedBall_zero_iff.1 h1)⟩
  rw [e]
  exact (((isCompact_closedBall _ _).diff isOpen_ball).image
    (StereoSphere.model.continuous.comp OnePoint.continuous_coe)).isClosed

omit [Finite κ] in
theorem between_union_ends : between ∪ ends H = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨x, rfl⟩ := StereoSphere.model.surjective p
  induction x using OnePoint.rec with
  | infty =>
    refine Or.inr (Or.inr ⟨0, mem_closedBall_self zero_le_one, ?_⟩)
    rw [annulusDisc, mul_zero, StereoSphere.invert_model_zero]
  | coe w =>
    rcases le_total ‖w‖ 1 with h0 | h0
    · exact Or.inr (Or.inl ⟨w, mem_closedBall_zero_iff.2 h0, rfl⟩)
    obtain ⟨ζ, rfl⟩ := exists_expPoint_eq (norm_pos_iff.1 (one_pos.trans_le h0))
    rcases le_total ‖expPoint ζ‖ (Real.exp (2 * Real.pi * 1)) with h1 | h1
    · exact Or.inl ⟨ζ, rfl, one_le_norm_expPoint.1 h0, norm_expPoint_le.1 h1⟩
    · have hw : expPoint ζ ≠ 0 := Complex.exp_ne_zero _
      refine Or.inr (Or.inr ⟨-Real.exp (2 * Real.pi * 1) / expPoint ζ, ?_,
        invert_model_eq_iff.2 ?_⟩)
      · rw [mem_closedBall_zero_iff, norm_div, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, div_le_one (norm_pos_iff.2 hw)]
        exact h1
      · rw [mul_assoc, div_mul_cancel₀ _ hw, neg_mul_neg, ← Complex.ofReal_mul, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, Complex.ofReal_one]

omit [Finite κ] in
/-- On the circles at the ends the first coordinate is `1/2`. -/
theorem stripMap_zero_of_mem {p : StereoSphere.S2} (hp : p ∈ between) (he : p ∈ ends H) :
    stripMap p 0 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨ζ, rfl, h0, h1⟩ := hp
  have hre : ζ.re = 0 ∨ ζ.re = 1 := by
    rcases he with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · left
      rw [OnePoint.coe_injective (StereoSphere.model.injective e), mem_closedBall_zero_iff,
        norm_expPoint, Real.exp_le_one_iff] at hz
      nlinarith [Real.two_pi_pos]
    · right
      have := exp_le_norm_of_right H hz e
      rw [norm_expPoint, Real.exp_le_exp, mul_le_mul_iff_right₀ Real.two_pi_pos] at this
      linarith
  rw [stripMap_expPoint]
  change (((ζ - 1 / 2 : ℂ).re : ℝ) : AddCircle (1 : ℝ)) = _
  have e : (ζ - 1 / 2 : ℂ).re = ζ.re - 1 / 2 := by simp
  rw [e]
  rcases hre with h | h <;> rw [h]
  · refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_)
    exact ⟨-1, by norm_num⟩
  · norm_num

/-- The first coordinate of the torus on the sphere, with the value `1/2` on the ends. -/
def stripCoordinate (p : StereoSphere.S2) : AddCircle (1 : ℝ) :=
  open Classical in if p ∈ between then stripMap p 0 else ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

omit [Finite κ] in
theorem stripCoordinate_of_mem_ends {p : StereoSphere.S2} (he : p ∈ ends H) :
    stripCoordinate p = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [stripCoordinate]
  split_ifs with h
  exacts [stripMap_zero_of_mem H h he, rfl]

omit [Finite κ] in
include H in
theorem continuous_stripCoordinate : Continuous stripCoordinate := by
  have h1 : ContinuousOn stripCoordinate between := by
    refine ContinuousOn.congr (f := fun p => stripMap p 0) (fun p hp => ?_) fun p hp => if_pos hp
    obtain ⟨ζ, rfl, -⟩ := hp
    exact ((continuous_apply (0 : Fin 2)).continuousAt.comp
      (continuousAt_stripMap (Complex.exp_ne_zero _))).continuousWithinAt
  have h2 : ContinuousOn stripCoordinate (ends H) :=
    continuousOn_const.congr fun p hp => stripCoordinate_of_mem_ends H hp
  have h := h1.union_of_isClosed h2 isClosed_between (isClosed_ends H)
  rwa [between_union_ends, continuousOn_univ] at h

/-- **The two ends glue to the flat torus** with the same holes. -/
theorem exists_gluing_torus : ∃ G : Gluing (annulus H) (.inl false) (.inl true) (torus H),
    (∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 →
      G.toFun (StereoSphere.model (expPoint ζ : OnePoint ℂ)) = torusPoint (ζ - 1 / 2)) ∧
      ∀ k, G.keep k = .inr k := by
  have hdisc : ∀ i z, stripMap (annulusDisc H (.inr i) z) = torusDisc H i z :=
    fun i z => stripMap_expPoint (H.disc i z)
  obtain ⟨c, hc, hcd⟩ := exists_collapse (S := annulus H) (T := torus H) (a := .inl false)
    (b := .inl true) Sum.inr (continuousOn_stripMap H) (image_body_stripMap H)
    (fun x hx y hy => stripMap_eq_iff H hx hy) fun i w _ => hdisc i w
  -- the collapse is the identity in the strip
  have hcs : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → c (torusPoint (ζ - 1 / 2)) =
      (annulus H).pinch (.inl false) (.inl true)
        (StereoSphere.model (expPoint ζ : OnePoint ℂ)) := fun ζ hζ => by
    by_cases h : H.Avoids ζ
    · rw [← stripMap_expPoint]
      exact hc _ ((mem_body_annulus_iff H).2 ⟨ζ, rfl, hζ, h⟩)
    · simp only [Holes.Avoids, not_forall, not_not] at h
      obtain ⟨i, z, hz, n, e⟩ := h
      rw [show torusPoint (ζ - 1 / 2) = torusDisc H i z from
        torusPoint_sub_half_eq_iff.2 ⟨0, n, by rw [e, Int.cast_zero, add_zero]⟩]
      refine (hcd i z (ball_subset_closedBall hz)).trans (congrArg _ ?_)
      exact congrArg (fun w : ℂ => StereoSphere.model (w : OnePoint ℂ))
        (expPoint_eq_iff.2 ⟨n, e⟩).symm
  let g : C((annulus H).Pinched (.inl false) (.inl true), AddCircle (1 : ℝ)) :=
    ⟨Quot.lift stripCoordinate fun p p' h =>
      (stripCoordinate_of_mem_ends H h.1).trans (stripCoordinate_of_mem_ends H h.2).symm,
      continuous_quot_lift _ (continuous_stripCoordinate H)⟩
  have hrange := range_map_eq_span c (p := (annulus H).pinch (.inl false) (.inl true)
    (annulusDisc H (.inl false) 0)) (fun q hq => by
      obtain ⟨y, rfl⟩ := mem_range_line_zero.1 hq
      have h1 : (1 + y * Complex.I : ℂ).re = 1 := by simp
      have e : proj (pt (1 / 2) y) = torusPoint ((1 + y * Complex.I : ℂ) - 1 / 2) := by
        rw [torusPoint]
        congr 2 <;> (simp; try norm_num)
      refine (congrArg c e).trans ((hcs _ (by rw [h1]; norm_num)).trans ?_)
      refine Quot.sound (show (annulus H).CapRel _ _ _ _ from
        ⟨Or.inr ⟨-starRingEnd ℂ (expPoint (y * Complex.I)), ?_, ?_⟩,
          Or.inl ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩)
      · rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_conj, norm_expPoint]
        simp
      · refine (annulusDisc_right H (by simp)).trans ?_
        rw [Complex.ofReal_one, add_comm]) g fun q => by
      obtain ⟨ζ, rfl, hζ⟩ := exists_strip_eq q
      exact (congrArg g (hcs ζ hζ)).trans ((if_pos (show _ ∈ between from ⟨ζ, rfl, hζ⟩)).trans
        (congrFun (stripMap_expPoint ζ) 0))
  have : Subsingleton (singularCohomologyB ℝ (annulus H).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  exact ⟨{
    ne := by simp
    keep := Sum.inr
    injective_keep := Sum.inr_injective
    range_keep := by
      ext k
      rcases k with (_ | _) | k <;> simp
    toFun := stripMap
    continuousOn_toFun := continuousOn_stripMap H
    image_body := image_body_stripMap H
    toFun_eq_iff := fun x hx y hy => stripMap_eq_iff H hx hy
    toFun_disc := fun i w _ => hdisc i w
    preserves := fun φ z hz hφc hφ => by
      have hb : φ z ∈ (annulus H).body := fun h => hz (iUnion_mono
        (fun i => image_mono ball_subset_closedBall) h)
      obtain ⟨ζ, hζ, -⟩ := (mem_body_annulus_iff H).1 hb
      exact preservesOrientationAt_comp_of_model hζ hφc hφ
        (preservesOrientationAt_stripMap (Complex.exp_ne_zero _))
    collapse := c
    collapse_toFun := hc
    collapse_disc := hcd
    lagrangian_eq := by
      rw [show ((annulus H).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
          ((annulus H).pinch (.inl false) (.inl true)))) = ⊤ from eq_top_iff.2 fun b _ => by
        rw [Submodule.mem_comap, Subsingleton.elim (singularCohomologyB.map ℝ ℝ 1 _ b) 0]
        exact Submodule.zero_mem _, Submodule.map_top]
      exact hrange.symm }, fun ζ _ => stripMap_expPoint ζ, fun _ => rfl⟩

end StatementNotions.HoledTorus

end
