/-
Tests for local defining functions and for critical points of a restricted function.
-/
import Canon.Lemmas.Bordism.Higher.LocalEquation
import Canon.Lemmas.Links3.Manifold.DefiningFunction
import Canon.Published3.Manifold.DefiningFunction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for `Published3.LocalDefiningFunction` and `Published3.IsCriticalPointOn`

Examples: the function `‖x‖² - 1` defines the unit sphere; a linear surjection defines its kernel;
two crossing lines have no local defining function near the point where they meet.

Properties: a real function is a local defining function exactly when its zeros are the points of
the set and its derivative does not vanish there; the sets that have a local defining function near
each of their points are the embedded submanifolds; the image of a local defining function under a
diffeomorphism, and the value of this construction on the unit sphere.

Critical points: those of a linear function on the unit sphere are the two points where the sphere
is orthogonal to it; a saddle has one; a tilted plane has none; local extrema are critical points;
on the whole space one gets the zeros of the derivative, and on an embedded submanifold the points
at which the linear function is not submersive.
-/

namespace Published3.DefiningFunctionSanity

open scoped Manifold ContDiff Topology

open Filter Set

/-! ### Local defining functions -/

/-- Example. The unit sphere has a local defining function on the whole space, `‖x‖² - 1`. -/
theorem exists_localDefiningFunction_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ∃ f : LocalDefiningFunction 𝓘(ℝ, E) ℝ (Metric.sphere (0 : E) 1),
      f.domain = univ ∧ ∀ x, f.toFun x = ‖x‖ ^ 2 - 1 :=
  ⟨.unitSphere E, rfl, fun _ => rfl⟩

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Example. A continuous linear map onto `F` is a local defining function of its kernel, a subspace
whose codimension is the dimension of `F`. -/
theorem exists_localDefiningFunction_ker (L : E →L[ℝ] F) (hL : Function.Surjective L) :
    ∃ f : LocalDefiningFunction 𝓘(ℝ, E) F {x | L x = 0}, f.domain = univ ∧ f.toFun = L :=
  ⟨.ofContDiffOn univ isOpen_univ L L.contDiff.contDiffOn (fun _ _ => Iff.rfl)
    (fun x _ _ => by rwa [L.fderiv]), rfl, rfl⟩

/-- Property. A real function `f` on an open subset `U` of a normed space is a local defining
function of `S` exactly when it is smooth, its zeros in `U` are the points of `S` in `U`, and its
derivative vanishes at none of them. -/
theorem exists_real_iff (S U : Set E) (f : E → ℝ) :
    (∃ d : LocalDefiningFunction 𝓘(ℝ, E) ℝ S, d.domain = U ∧ d.toFun = f) ↔
      IsOpen U ∧ ContDiffOn ℝ ∞ f U ∧ U ∩ S = {x ∈ U | f x = 0} ∧
        ∀ x ∈ U ∩ S, fderiv ℝ f x ≠ 0 := by
  constructor
  · rintro ⟨d, rfl, rfl⟩
    refine ⟨d.isOpen_domain, d.contDiffOn, ?_, fun x hx h0 => ?_⟩
    · ext x
      exact and_congr_right fun hx => d.mem_iff x hx
    · obtain ⟨v, hv⟩ := d.surjective_fderiv hx.1 hx.2 1
      simp [h0] at hv
  · rintro ⟨hU, hf, hS, hd⟩
    have hS' : ∀ x ∈ U, x ∈ S ↔ f x = 0 := fun x hx => by
      have := Set.ext_iff.1 hS x
      simp only [mem_inter_iff, hx, true_and, mem_ofPred_eq] at this
      exact this
    refine ⟨.ofContDiffOn U hU f hf hS' fun x hx h0 => ?_, rfl, rfl⟩
    exact LinearMap.surjective (f := (fderiv ℝ f x : E →ₗ[ℝ] ℝ)) fun h =>
      hd x ⟨hx, (hS' x hx).2 h0⟩ (ContinuousLinearMap.coe_injective h)

/-- Non-example. Two lines of the plane that cross at the origin have no local defining function
near the origin, whatever its values: the derivative would have to vanish on both lines. -/
theorem notMem_domain_cross (f : LocalDefiningFunction 𝓘(ℝ, ℝ × ℝ) F {p : ℝ × ℝ | p.1 * p.2 = 0}) :
    (0 : ℝ × ℝ) ∉ f.domain := by
  intro h0
  have hS : (0 : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 * p.2 = 0} := by simp
  have hcone := f.tangentConeAt_eq h0 hS
  have hline : ∀ v : ℝ × ℝ, (∀ t : ℝ, t • v ∈ {p : ℝ × ℝ | p.1 * p.2 = 0}) →
      fderiv ℝ f.toFun 0 v = 0 := by
    intro v hv
    have : v ∈ tangentConeAt ℝ {p : ℝ × ℝ | p.1 * p.2 = 0} 0 := by
      refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun t => t⁻¹) (fun t => t • v) ?_ ?_ ?_
      · have : Continuous fun t : ℝ => t • v := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · exact Eventually.of_forall fun t => by rw [zero_add]; exact hv t
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [hcone] at this
    exact this
  have hall : fderiv ℝ f.toFun 0 = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = (v.1, 0) + (0, v.2) := by simp
    rw [hv, map_add, hline (v.1, 0) (by simp), hline (0, v.2) (by simp)]
    simp
  have hsub : Subsingleton F := by
    refine subsingleton_of_forall_eq 0 fun w => ?_
    obtain ⟨v, hv⟩ := f.surjective_fderiv h0 hS w
    rw [← hv, hall, zero_apply]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ((t, t) : ℝ × ℝ) ∈ f.domain := by
    have : Continuous fun t : ℝ => ((t, t) : ℝ × ℝ) := by fun_prop
    exact this.tendsto 0 (f.isOpen_domain.mem_nhds h0)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {t : ℝ | t ≠ 0} ∈ 𝓝[≠] 0)).exists
  have := (f.mem_iff _ ht).2 (Subsingleton.elim _ _)
  simp only [mem_ofPred_eq, mul_self_eq_zero] at this
  exact ht0 this

/-- Property. The embedded submanifolds of dimension `d` of a vector space are the subsets that have
a local defining function near each of their points, with values in a space of the complementary
dimension. -/
theorem isSubmanifold_iff [FiniteDimensional ℝ E] (d : ℕ) (S : Set E) :
    HigherBord.IsSubmanifold d S ↔ ∀ x ∈ S, ∃ c : ℕ, c + d = Module.finrank ℝ E ∧
      ∃ f : LocalDefiningFunction 𝓘(ℝ, E) (Fin c → ℝ) S, x ∈ f.domain := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine forall₂_congr fun x hx => ⟨?_, ?_⟩
  · rintro ⟨c, F, hc, hF, hs, U, hU, hxU, hSU⟩
    have hzero : ∀ y ∈ U, y ∈ S ↔ F y = 0 := fun y hy => by
      have := Set.ext_iff.1 hSU y
      simpa [hy] using this
    obtain ⟨R, hR⟩ := (fderiv ℝ F x).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hs)
    have hcont : Continuous fun y => (fderiv ℝ F y).comp R :=
      (hF.continuous_fderiv (by simp)).clm_comp continuous_const
    refine ⟨c, hc, .ofContDiffOn (U ∩ {y | IsUnit ((fderiv ℝ F y).comp R)})
      (hU.inter (Units.isOpen.preimage hcont)) F hF.contDiffOn (fun y hy => hzero y hy.1)
      (fun y hy _ w => ?_), hxU, ?_⟩
    · obtain ⟨T, hT⟩ := hy.2.exists_right_inv
      exact ⟨R (T w), congrArg (fun L => L w) hT⟩
    · change IsUnit ((fderiv ℝ F x).comp R)
      rw [hR]
      exact isUnit_one
  · rintro ⟨c, hc, f, hxf⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 f.isOpen_domain x hxf
    let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
    have hsub : Metric.closedBall x (r / 2) ⊆ f.domain :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hb : (fun y => b y • f.toFun y) =ᶠ[𝓝 x] f.toFun := by
      filter_upwards [b.eventuallyEq_one] with y hy
      rw [hy, Pi.one_apply, one_smul]
    refine ⟨c, fun y => b y • f.toFun y, hc, ?_, ?_, Metric.ball x (r / 4), Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity), ?_⟩
    · refine contDiff_iff_contDiffAt.2 fun y => ?_
      by_cases hy : y ∈ f.domain
      · exact b.contDiffAt.smul (f.contDiffOn.contDiffAt (f.isOpen_domain.mem_nhds hy))
      · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
        have : y ∉ Metric.closedBall x (r / 2) := fun h => hy (hsub h)
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds this] with z hz
        have : b z = 0 := b.zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
        rw [this, zero_smul]
    · rw [hb.fderiv_eq]
      exact f.surjective_fderiv hxf hx
    · ext y
      refine and_congr_left fun hy => ?_
      have h1 : b y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      have hy' : y ∈ f.domain := hball (Metric.ball_subset_ball (by linarith) hy)
      rw [f.mem_iff y hy', mem_preimage, mem_singleton_iff, h1, one_smul]

end Normed

/-! ### Images under diffeomorphisms -/

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [BoundarylessManifold I N] {S : Set M}

/-- Property. At the image of a point the carried function has the value that the function has at
the point. -/
theorem map_toFun_apply (f : LocalDefiningFunction I F S) (φ : M ≃ₘ⟮I, I⟯ N) (x : M) :
    (f.map φ).toFun (φ x) = f.toFun x :=
  congrArg f.toFun (φ.symm_apply_apply x)

/-- Property. The image of a point lies in the domain of the carried function exactly when the point
lies in the domain of the function. -/
theorem map_mem_domain_iff (f : LocalDefiningFunction I F S) (φ : M ≃ₘ⟮I, I⟯ N) (x : M) :
    φ x ∈ (f.map φ).domain ↔ x ∈ f.domain :=
  φ.injective.mem_set_image

end Map

/-- Example. The dilation by `r` carries the function `‖x‖² - 1`, which defines the unit sphere, to
the function `‖x‖² / r² - 1`, which defines the sphere of radius `r`. -/
theorem map_unitSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ}
    (hr : 0 < r) (x : E) :
    ((LocalDefiningFunction.unitSphere E).map
      (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')).toDiffeomorph).toFun x =
        ‖x‖ ^ 2 / r ^ 2 - 1 := by
  change ‖r⁻¹ • x‖ ^ 2 - 1 = _
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, mul_pow, inv_pow, inv_mul_eq_div]

/-! ### Critical points of a restricted function -/

section Critical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Property. On the whole space the critical points are the points where the derivative is zero. -/
theorem isCriticalPointOn_univ_iff {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) :
    IsCriticalPointOn g univ x ↔ fderiv ℝ g x = 0 := by
  simp only [IsCriticalPointOn, mem_univ, hg, true_and, tangentConeAt_univ, forall_const]
  exact ⟨fun h => ContinuousLinearMap.ext h, fun h v => by rw [h, zero_apply]⟩

/-- Property. At a point of an embedded submanifold a continuous linear function is either
submersive on the submanifold or has a critical point there. -/
theorem isCriticalPointOn_iff_not_isSubmersiveOnAt [FiniteDimensional ℝ E] {d : ℕ} {S : Set E}
    (hS : HigherBord.IsSubmanifold d S) {x : E} (hx : x ∈ S) (p : E →L[ℝ] ℝ) :
    IsCriticalPointOn p S x ↔ ¬ HigherBord.IsSubmersiveOnAt d S (p : E →ₗ[ℝ] ℝ) ⊤ x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  constructor
  · rintro ⟨-, -, hp⟩ ⟨-, c, F, -, hF, -, hsurj⟩
    obtain ⟨e, he, hpe⟩ := hsurj 1 trivial
    have h0 := hp e (by rw [hF.tangentConeAt_eq hx]; exact he)
    rw [p.fderiv] at h0
    exact one_ne_zero (hpe.symm.trans h0)
  · intro h
    obtain ⟨c, F, hc, hF⟩ := hS x hx
    refine ⟨hx, p.differentiableAt, fun v hv => by_contra fun hpv => h ?_⟩
    rw [hF.tangentConeAt_eq hx] at hv
    rw [p.fderiv] at hpv
    refine ⟨hx, c, F, hc, hF, fun _ _ => trivial, fun w _ => ⟨(w / p v) • v, ?_, ?_⟩⟩
    · rw [map_smul, show fderiv ℝ F x v = 0 from hv, smul_zero]
    · rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ w hpv

/-- Property. A local extremum of a smooth function `g` on a set `S` with a local defining function
is a critical point of the restriction of `g` to `S`. -/
theorem isCriticalPointOn_of_isLocalExtrOn [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {S : Set E}
    (f : LocalDefiningFunction 𝓘(ℝ, E) F S) {x : E} (hx : x ∈ f.domain) (hxS : x ∈ S) {g : E → ℝ}
    (hg : ContDiffAt ℝ ∞ g x) (hext : IsLocalExtrOn g S x) : IsCriticalPointOn g S x := by
  have hx0 : f.toFun x = 0 := (f.mem_iff x hx).1 hxS
  have hnhds : 𝓝[{y | f.toFun y = f.toFun x}] x ≤ 𝓝[S] x := by
    refine nhdsWithin_le_iff.2 ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (f.isOpen_domain.mem_nhds hx)] with y hy hyU
    exact (f.mem_iff y hyU).2 (hy.trans hx0)
  have hext' : IsLocalExtrOn g {y | f.toFun y = f.toFun x} x := hext.filter_mono hnhds
  have hg' : HasStrictFDerivAt g (fderiv ℝ g x) x := hg.hasStrictFDerivAt (by simp)
  obtain ⟨Λ, Λ₀, hne, h⟩ := hext'.exists_linear_map_of_hasStrictFDerivAt (f.hasStrictFDerivAt hx) hg'
  have hΛ₀ : Λ₀ ≠ 0 := by
    rintro rfl
    refine hne (Prod.ext (LinearMap.ext fun w => ?_) rfl)
    obtain ⟨v, rfl⟩ := f.surjective_fderiv hx hxS w
    simpa using h v
  refine (f.isCriticalPointOn_iff hx hxS (hg.differentiableAt (by simp))).2 fun v hv => ?_
  have := h v
  rw [hv, map_zero, zero_add, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left hΛ₀

end Critical

/-- Example. The critical points of the linear function `⟪a, ·⟫` on the unit sphere, for a unit
vector `a`, are the two poles `a` and `-a`. -/
theorem isCriticalPointOn_sphere_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a : E} (ha : ‖a‖ = 1) (x : E) :
    IsCriticalPointOn (fun y => inner ℝ a y) (Metric.sphere (0 : E) 1) x ↔ x = a ∨ x = -a := by
  have hd : ∀ y : E, fderiv ℝ (fun y => inner ℝ a y) y = innerSL ℝ a := fun y =>
    (innerSL ℝ a).fderiv
  have key : ∀ x ∈ Metric.sphere (0 : E) 1,
      (IsCriticalPointOn (fun y => inner ℝ a y) (Metric.sphere (0 : E) 1) x ↔
        ∃ c : ℝ, a = (2 * c) • x) := by
    intro x hx
    have hdiff : DifferentiableAt ℝ (fun y => inner ℝ a y) x := (innerSL ℝ a).differentiableAt
    rw [(LocalDefiningFunction.unitSphere E).isCriticalPointOn_iff_exists_smul (mem_univ x) hx hdiff, hd]
    refine exists_congr fun c => ⟨fun h => ext_inner_right ℝ fun v => ?_, fun h => ?_⟩
    · have h1 : inner ℝ a v = c * (2 * inner ℝ x v) := by
        rw [← fderiv_norm_sq_sub_one]
        exact congrArg (fun L => L v) h
      rw [h1, real_inner_smul_left]
      ring
    · refine ContinuousLinearMap.ext fun v => ?_
      change inner ℝ a v = c * fderiv ℝ (fun y : E => ‖y‖ ^ 2 - 1) x v
      rw [fderiv_norm_sq_sub_one]
      conv_lhs => rw [h]
      rw [real_inner_smul_left]
      ring
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (key x h.1).1 h
    have hx : ‖x‖ = 1 := by simpa using h.1
    have h2 : |2 * c| = 1 := by
      have := congrArg norm hc
      rwa [norm_smul, hx, mul_one, ha, Real.norm_eq_abs, eq_comm] at this
    rcases eq_or_eq_neg_of_abs_eq h2 with h3 | h3
    · left
      rw [hc, h3, one_smul]
    · right
      rw [hc, h3, neg_smul, one_smul, neg_neg]
  · rintro (rfl | rfl)
    · exact (key _ (by simpa using ha)).2 ⟨1 / 2, by norm_num⟩
    · exact (key _ (by simpa using ha)).2 ⟨-1 / 2, by norm_num⟩

/-- Example. The height has a critical point at the origin of the saddle `z = x² - y²`, although the
origin is no local extremum of the height on the saddle. -/
theorem isCriticalPointOn_saddle :
    IsCriticalPointOn (fun p : ℝ × ℝ × ℝ => p.2.2) {p | p.2.2 = p.1 ^ 2 - p.2.1 ^ 2} 0 ∧
      ¬ IsLocalExtrOn (fun p : ℝ × ℝ × ℝ => p.2.2) {p | p.2.2 = p.1 ^ 2 - p.2.1 ^ 2} 0 := by
  constructor
  · refine ⟨by simp, by fun_prop, fun v hv => ?_⟩
    have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1 ^ 2 - p.2.1 ^ 2) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) 0 := by
      have hx : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) 0 :=
        hasFDerivAt_fst
      have hy : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 :=
        hasFDerivAt_snd.fst
      refine ((hx.pow 2).sub (hy.pow 2)).congr_fderiv ?_
      ext <;> simp
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.2.2) 0 := by fun_prop
    have h3 := h2.hasFDerivAt.hasFDerivWithinAt.unique_on
      ((h1.hasFDerivWithinAt (s := {p : ℝ × ℝ × ℝ | p.2.2 = p.1 ^ 2 - p.2.1 ^ 2})).congr
        (fun _ hp => hp) (by simp)) hv
    exact h3
  · have hcont : Tendsto (fun t : ℝ => ((t, 0, t ^ 2) : ℝ × ℝ × ℝ)) (𝓝[≠] 0)
        (𝓝[{p | p.2.2 = p.1 ^ 2 - p.2.1 ^ 2}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => by simp⟩
      have : Continuous fun t : ℝ => ((t, 0, t ^ 2) : ℝ × ℝ × ℝ) := by fun_prop
      exact (this.tendsto' 0 0 (by ext <;> simp)).mono_left nhdsWithin_le_nhds
    have hcont' : Tendsto (fun t : ℝ => ((0, t, -t ^ 2) : ℝ × ℝ × ℝ)) (𝓝[≠] 0)
        (𝓝[{p | p.2.2 = p.1 ^ 2 - p.2.1 ^ 2}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => by simp⟩
      have : Continuous fun t : ℝ => ((0, t, -t ^ 2) : ℝ × ℝ × ℝ) := by fun_prop
      exact (this.tendsto' 0 0 (by ext <;> simp)).mono_left nhdsWithin_le_nhds
    rintro (h | h)
    · obtain ⟨t, ht, ht0⟩ := ((hcont'.eventually h).and self_mem_nhdsWithin).exists
      have : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
      have h' : (0 : ℝ) ≤ -t ^ 2 := ht
      linarith
    · obtain ⟨t, ht, ht0⟩ := ((hcont.eventually h).and self_mem_nhdsWithin).exists
      have : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
      have h' : t ^ 2 ≤ (0 : ℝ) := ht
      linarith

/-- Non-example. The height has no critical point on the tilted plane `z = x`. -/
theorem not_isCriticalPointOn_plane (x : ℝ × ℝ) :
    ¬ IsCriticalPointOn (fun p : ℝ × ℝ => p.2) {p | p.2 = p.1} x := by
  rintro ⟨hx, -, h⟩
  have h1 : ((1, 1) : ℝ × ℝ) ∈ tangentConeAt ℝ {p : ℝ × ℝ | p.2 = p.1} x := by
    refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun t => t⁻¹) (fun t => (t, t)) ?_ ?_ ?_
    · have : Continuous fun t : ℝ => ((t, t) : ℝ × ℝ) := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact Eventually.of_forall fun t => by simpa using hx
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      simp [ht']
  have h2 := h _ h1
  rw [fderiv_snd] at h2
  exact one_ne_zero h2

end Published3.DefiningFunctionSanity
