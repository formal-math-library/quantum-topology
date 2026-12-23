/-
Tests for domains along trajectories.
-/
import Canon.Published3.Dynamics.FlowDomain
import Canon.Lemmas.Links3.Dynamics.Frame
import Canon.Lemmas.Links3.Dynamics.ProductDomain
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tests for domains along trajectories

* A domain is constant along the trajectories.
* Domains from `X` to `Y` and from `Y` to `W` add up to one from `X` to `W`.
* Without curves a domain is a locally constant function that vanishes at the basepoints.
* On the product of the line of time with a surface the domains are those of the Heegaard diagram on
  the surface.
* A bigon between a line and a parabola, times the line of time, is a domain from one of its corners
  to the other.
-/

namespace Published3.Dynamics

open Filter Set Module
open scoped Manifold Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {v : ∀ x : M, TangentSpace I x}
  {U A B Z X Y W : Set M} {φ ψ : M → ℤ}

/-- **A domain is constant along the trajectories** that do not belong to the curves. -/
theorem eq_of_trajectory (hφ : IsFlowDomain o v U A B Z X Y φ) {γ : ℝ → M} {a b : ℝ}
    (hγ : IsMIntegralCurveOn γ v (Icc a b)) (hU : ∀ t ∈ Icc a b, γ t ∈ U \ (A ∪ B)) (hab : a ≤ b) :
    φ (γ a) = φ (γ b) := by
  have h1 : ContinuousOn (fun t => φ (γ t)) (Icc a b) := fun t ht => by
    have h2 := (hγ.continuousWithinAt ht).eventually (hφ.eventually_eq _ (hU t ht))
    exact tendsto_nhds_of_eventually_eq h2
  exact isPreconnected_Icc.constant h1 (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)

/-- The zero function is a domain from every generator to itself. -/
theorem isFlowDomain_zero : IsFlowDomain o v U A B Z X X 0 :=
  ⟨fun _ _ => Eventually.of_forall fun _ => rfl,
    fun _ _ => Eventually.of_forall fun _ _ => rfl,
    fun _ _ _ _ _ _ _ => Eventually.of_forall fun _ => by simp⟩

/-- **Domains add up.** -/
theorem isFlowDomain_add (hφ : IsFlowDomain o v U A B Z X Y φ)
    (hψ : IsFlowDomain o v U A B Z Y W ψ) : IsFlowDomain o v U A B Z X W (φ + ψ) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun c hc a b ha hb h => ?_⟩
  · filter_upwards [hφ.eventually_eq x hx, hψ.eventually_eq x hx] with y h1 h2
    simp [h1, h2]
  · filter_upwards [hφ.eventually_eq_zero x hx, hψ.eventually_eq_zero x hx] with y h1 h2 hy
    simp [h1 hy, h2 hy]
  · filter_upwards [hφ.corner c hc a b ha hb h, hψ.corner c hc a b ha hb h] with r h1 h2
    simp only [Pi.add_apply]
    linarith

/-- The negative of a domain leads back. -/
theorem isFlowDomain_neg (hφ : IsFlowDomain o v U A B Z X Y φ) :
    IsFlowDomain o v U A B Z Y X (-φ) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun c hc a b ha hb h => ?_⟩
  · filter_upwards [hφ.eventually_eq x hx] with y h1
    simp [h1]
  · filter_upwards [hφ.eventually_eq_zero x hx] with y h1 hy
    simp [h1 hy]
  · filter_upwards [hφ.corner c hc a b ha hb h] with r h1
    simp only [Pi.neg_apply]
    linarith

/-- Without curves a domain is a locally constant function that vanishes at the basepoints. -/
theorem isFlowDomain_empty_iff :
    IsFlowDomain o v univ ∅ ∅ Z ∅ ∅ φ ↔ IsLocallyConstant φ ∧ ∀ z ∈ Z, φ z = 0 := by
  constructor
  · intro h
    exact ⟨(IsLocallyConstant.iff_eventually_eq φ).2 fun x => h.eventually_eq x (by simp),
      fun z hz => (h.eventually_eq_zero z hz).self_of_nhds (by simp)⟩
  · rintro ⟨h1, h2⟩
    have h3 := (IsLocallyConstant.iff_eventually_eq φ).1 h1
    exact ⟨fun x _ => h3 x, fun x hx => (h3 x).mono fun y hy _ => hy.trans (h2 x hx),
      fun c hc => absurd hc.2.1 (notMem_empty c)⟩

end General

section Product

open HeegaardDiagram FloerAnalysis ProductDomain

variable {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S} {d k : ℕ} {a b : Fin d → Set S} {w : Fin k → S}
  {x y : SymmetricProductSpace S d}

/-- **Domains on the product of the line of time with a surface** are the domains of the Heegaard
diagram on the surface, with their multiplicities at all times: here the field is the unit vector of
time, and the curves `a` and `b`, the basepoints `w` and the generators `x` and `y` are carried
along it. -/
theorem isFlowDomain_prod_iff [Finite (Region a b)] (hcl : IsOpen (offCurves a b))
    (hcr : ∀ p ∈ intersectionPoints a b, ∃ c,
      Manifold3.IsCrossingChart univ (curveUnion a) (curveUnion b) p c ∧ IsPositiveChart o c)
    (hw : ∀ i, w i ∈ offCurves a b) (ha : Pairwise (Function.onFun Disjoint a))
    (hx : x ∈ HeegaardFloer.torus a ∩ HeegaardFloer.torus b)
    (hy : y ∈ HeegaardFloer.torus a ∩ HeegaardFloer.torus b) {φ : ℝ × S → ℤ} :
    IsFlowDomain (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (Manifold3.realLineOrientation.prod o)
        (fun _ => ((1, 0) : ℝ × Plane)) univ (univ ×ˢ curveUnion a) (univ ×ˢ curveUnion b)
        (univ ×ˢ range w) (univ ×ˢ {p | p ∈ SymmetricProductSpace.points x})
        (univ ×ˢ {p | p ∈ SymmetricProductSpace.points y}) φ ↔
      ∃ D ∈ domains o a b w x y, ∀ t, ∀ p ∈ offCurves a b, φ (t, p) = D.multiplicity p := by
  classical
  have hloc : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace Plane S
  have hoff (t : ℝ) (p : S) : (t, p) ∈ univ \ (univ ×ˢ curveUnion a ∪ univ ×ˢ curveUnion b) ↔
      p ∈ offCurves a b := by
    simp [offCurves]
  constructor
  · intro h
    -- the values on a region
    have h1 (p : S) (hp : p ∈ offCurves a b) (t : ℝ) (q : S)
        (hq : q ∈ connectedComponentIn (offCurves a b) p) : φ (t, q) = φ (0, p) := by
      have h2 : IsPreconnected ((univ : Set ℝ) ×ˢ connectedComponentIn (offCurves a b) p) :=
        isPreconnected_univ.prod isPreconnected_connectedComponentIn
      refine h2.constant (f := φ) (fun z hz => ?_) ⟨mem_univ _, hq⟩
        ⟨mem_univ _, mem_connectedComponentIn hp⟩
      exact (tendsto_nhds_of_eventually_eq (h.eventually_eq z ((hoff z.1 z.2).2
        (connectedComponentIn_subset _ _ hz.2)))).mono_left nhdsWithin_le_nhds
    obtain ⟨D, hD⟩ := TwoChain.exists_multiplicity_eq (a := a) (b := b) (f := fun p => φ (0, p))
      fun p hp q hq => h1 p hp 0 q hq
    have hφ (t : ℝ) (p : S) (hp : p ∈ offCurves a b) : φ (t, p) = D.multiplicity p :=
      (h1 p hp t p (mem_connectedComponentIn hp)).trans (hD p hp).symm
    refine ⟨D, ⟨fun p => ?_, fun i => ?_⟩, hφ⟩
    · by_cases hp : p ∈ intersectionPoints a b
      · obtain ⟨c, hc, ho⟩ := hcr p hp
        obtain ⟨u, v, hu, hv, huv⟩ := exists_isPositiveTriple hc ho 0
        obtain ⟨r, h2, h3⟩ := ((eventually_corner hc ho D.multiplicity_const hφ hu hv huv).and
          (h.corner (0, p) ⟨mem_univ _, ⟨mem_univ _, hp.1⟩, mem_univ _, hp.2⟩ u v hu hv huv)).exists
        rw [D.alphaBoundary_eq hc ho, count_points ha hx.1 0, count_points ha hy.1 0, ← neg_sub]
        exact congrArg Neg.neg (h2.symm.trans h3)
      · rw [D.alphaBoundary_of_not_isCrossing fun h => hp (mem_intersectionPoints_of_isCrossing h),
          Multiset.count_eq_zero_of_notMem fun h => hp (mem_intersectionPoints_of_mem_points hy h),
          Multiset.count_eq_zero_of_notMem fun h => hp (mem_intersectionPoints_of_mem_points hx h)]
        rfl
    · rw [← hφ 0 _ (hw i)]
      exact (h.eventually_eq_zero (0, w i) ⟨mem_univ _, mem_range_self i⟩).self_of_nhds
        ((hoff _ _).2 (hw i))
  · rintro ⟨D, hD, hφ⟩
    have h1 (t : ℝ) (p : S) (hp : p ∈ offCurves a b) : ∀ᶠ z in 𝓝 (t, p), φ z = φ (t, p) := by
      have h2 : connectedComponentIn (offCurves a b) p ∈ 𝓝 p :=
        hcl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp)
      filter_upwards [continuousAt_snd.eventually_mem h2] with z hz
      rw [hφ t p hp, ← D.multiplicity_eq_of_mem_component hp hz,
        ← hφ z.1 z.2 (connectedComponentIn_subset _ _ hz)]
    refine ⟨fun z hz => h1 z.1 z.2 ((hoff _ _).1 hz), ?_, ?_⟩
    · rintro ⟨t, _⟩ ⟨-, i, rfl⟩
      exact (h1 t _ (hw i)).mono fun z hz _ => by rw [hz, hφ t _ (hw i), hD.2 i]
    · rintro ⟨t, p⟩ ⟨-, ⟨-, hpa⟩, -, hpb⟩ u v hu hv huv
      obtain ⟨c, hc, ho⟩ := hcr p ⟨hpa, hpb⟩
      filter_upwards [eventually_corner hc ho D.multiplicity_const hφ hu hv huv] with r hr
      refine hr.trans ?_
      rw [← count_points ha hx.1 t, ← count_points ha hy.1 t, ← neg_sub, ← hD.1 p,
        D.alphaBoundary_eq hc ho, neg_neg]

end Product

section Examples

/-- In space, the point near `c` that is given by a vector is the sum of the two. -/
theorem pointNear_eq {c : Space} (w : Space) : pointNear (I := 𝓡 3) (c := c) w = c + w := by
  have h : extChartAt (𝓡 3) c = PartialEquiv.refl Space := extChartAt_model_space_eq_id ℝ c
  unfold pointNear
  rw [h]
  rfl

/-- A tangent vector is the velocity of a curve in the set, also coordinate by coordinate. -/
theorem exists_hasDerivAt_of_isTangentTo {A : Set Space} {c w : Space}
    (hw : IsTangentTo (I := 𝓡 3) (c := c) A w) :
    ∃ γ : ℝ → Space, γ 0 = c ∧ (∀ᶠ t in 𝓝 0, γ t ∈ A) ∧
      ∀ i, HasDerivAt (fun t => γ t i) (w i) 0 := by
  obtain ⟨γ, h1, h2, h3⟩ := hw
  refine ⟨γ, h1, h2, fun i => ?_⟩
  have h4 : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight w) 0 := h3.hasFDerivAt
  have h5 : HasDerivAt γ w 0 := by
    simpa using h4.hasDerivAt
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := γ 0)).comp_hasDerivAt 0 h5

/-- A vector that is tangent to the surface `x 2 = 0`. -/
theorem tangent_line {c w : Space} (hw : IsTangentTo (I := 𝓡 3) (c := c) {x | x 2 = 0} w) :
    w 2 = 0 := by
  obtain ⟨γ, h1, h2, h3⟩ := exists_hasDerivAt_of_isTangentTo hw
  exact (h3 2).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq h2)

/-- A vector that is tangent to the surface `x 2 = x 1 ^ 2 - 1`. -/
theorem tangent_parabola {c w : Space}
    (hw : IsTangentTo (I := 𝓡 3) (c := c) {x | x 2 = x 1 ^ 2 - 1} w) : w 2 = 2 * c 1 * w 1 := by
  obtain ⟨γ, rfl, h2, h3⟩ := exists_hasDerivAt_of_isTangentTo hw
  have h4 := ((h3 1).pow 2).sub_const 1
  have h5 := (h3 2).unique (h4.congr_of_eventuallyEq h2)
  simpa using h5

/-- A continuous function keeps its sign near a point where it does not vanish. -/
theorem eventually_neg_iff {g : Space → ℝ} {x : Space} (hg : Continuous g) (h : g x ≠ 0) :
    ∀ᶠ y in 𝓝 x, (g y < 0 ↔ g x < 0) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (hg.continuousAt.eventually (gt_mem_nhds h)).mono fun y hy => iff_of_true hy h
  · exact (hg.continuousAt.eventually (lt_mem_nhds h)).mono fun y hy =>
      iff_of_false (not_lt.2 (le_of_lt hy)) (not_lt.2 (le_of_lt h))

/-- **A bigon** is a domain from one of its corners to the other. -/
theorem isFlowDomain_bigon :
    IsFlowDomain (I := 𝓡 3) (Manifold.Orientation.euclidean 3)
      (fun _ => (!₂[(1 : ℝ), 0, 0] : Space)) univ {x : Space | x 2 = 0} {x | x 2 = x 1 ^ 2 - 1}
      {!₂[(0 : ℝ), 0, 1]} {x | x 1 = 1 ∧ x 2 = 0} {x | x 1 = -1 ∧ x 2 = 0} bigon := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun c hc (a : Space) (b : Space) ha hb h => ?_⟩
  · have h1 : Continuous fun y : Space => y 2 := by fun_prop
    have h2 : Continuous fun y : Space => y 1 ^ 2 - 1 - y 2 := by fun_prop
    have h3 : x 2 ≠ 0 := fun h => hx.2 (Or.inl h)
    have h4 : x 1 ^ 2 - 1 - x 2 ≠ 0 := fun h => hx.2 (Or.inr (sub_eq_zero.1 h).symm)
    filter_upwards [eventually_neg_iff h1 h3, eventually_neg_iff h2 h4] with y h5 h6
    simp only [bigon, ← sub_neg (b := x 2), ← sub_neg (b := y 2), h5, h6]
  · obtain rfl := mem_singleton_iff.1 hx
    have h1 : Continuous fun y : Space => y 2 := by fun_prop
    have h2 := h1.continuousAt.eventually
      (lt_mem_nhds (a := 0) (b := (!₂[(0 : ℝ), 0, 1] : Space) 2) (by simp))
    exact h2.mono fun y hy _ => if_neg fun h => h.2.not_gt hy
  · have hc2 : c 2 = 0 := hc.2.1
    have hc3 : c 2 = c 1 ^ 2 - 1 := hc.2.2
    have he : c 1 = 1 ∨ c 1 = -1 := by
      have : (c 1 - 1) * (c 1 + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have ha2 := tangent_line ha
    have hb2 := tangent_parabola hb
    have h1 := exists_positive_basis_iff.1 h
    set e := c 1
    set s : ℝ := a 1
    set t : ℝ := b 1
    have h2 : 0 < s * (2 * e * t) := by
      rw [ha2, hb2] at h1
      simpa [Matrix.det_fin_three] using h1
    have hs : s ≠ 0 := fun h3 => by simp [h3] at h2
    have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r * (|s| + |t|) ^ 2 < 2 * |s| := by
      have : Tendsto (fun r : ℝ => r * (|s| + |t|) ^ 2) (𝓝[>] 0) (𝓝 (0 * (|s| + |t|) ^ 2)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h3, self_mem_nhdsWithin] with r hr hr0
    have key : ∀ p q : ℝ, |p| = |s| → |q| = |t| → ∀ w : Space, w 1 = p + q → w 2 = 2 * e * q →
        bigon (pointNear (I := 𝓡 3) (c := c) (r • w)) = if e * p < 0 ∧ e * q < 0 then 1 else 0 := by
      intro p q hp hq w h4 h5
      refine bigon_eq he hr0 ?_ ?_ ?_
      · rw [hp]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (le_of_lt hr0)) hr
        exact sq_le_sq' (by linarith [neg_abs_le p, neg_abs_le q])
          (by linarith [le_abs_self p, le_abs_self q])
      · rw [pointNear_eq]
        simp [h4, e]
      · rw [pointNear_eq]
        simp [h5, hc2]
    have k0 := key s t rfl rfl (a + b) rfl (by simp [ha2, hb2, e, t])
    have k1 := key (-s) t (abs_neg s) rfl (b - a) (by simp [s, t]; ring) (by simp [ha2, hb2, e, t])
    have k2 := key (-s) (-t) (abs_neg s) (abs_neg t) (-(a + b)) (by simp [s, t]; ring)
      (by simp [ha2, hb2, e, t])
    have k3 := key s (-t) rfl (abs_neg t) (a - b) (by simp [s, t]; ring) (by simp [ha2, hb2, e, t])
    rw [smul_neg] at k2
    refine (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ k0 k1) k2) k3).trans ?_
    have hX : c ∈ {x : Space | x 1 = 1 ∧ x 2 = 0} ↔ e = 1 := and_iff_left hc2
    have hY : c ∈ {x : Space | x 1 = -1 ∧ x 2 = 0} ↔ e = -1 := and_iff_left hc2
    rw [indicator_apply, indicator_apply]
    simp only [hX, hY]
    clear_value e s t
    rcases he with rfl | rfl <;> rcases lt_or_gt_of_ne hs with h4 | h4
    · have h5 : t < 0 := by nlinarith
      norm_num [h4, h5, not_lt.2 h4.le, not_lt.2 h5.le]
    · have h5 : 0 < t := by nlinarith
      norm_num [h4, h5, not_lt.2 (le_of_lt h4), not_lt.2 h5.le]
    · have h5 : 0 < t := by nlinarith
      norm_num [h4, h5, not_lt.2 h4.le, not_lt.2 h5.le]
    · have h5 : t < 0 := by nlinarith
      norm_num [h4, h5, not_lt.2 (le_of_lt h4), not_lt.2 h5.le]

/-- A function that is not locally constant off the curves is not a domain. -/
theorem not_isFlowDomain_single : ¬ IsFlowDomain (I := 𝓡 3) (Manifold.Orientation.euclidean 3)
    (fun _ => (!₂[(1 : ℝ), 0, 0] : Space)) univ ∅ ∅ ∅ ∅ ∅ (({0} : Set Space).indicator 1) := by
  intro h
  have h1 := (isFlowDomain_empty_iff.1 h).1.isOpen_fiber 1
  have h2 : {x : Space | ({0} : Set Space).indicator (1 : Space → ℤ) x = 1} = {0} := by
    ext x
    simp [indicator_apply]
  rw [h2] at h1
  exact not_isOpen_singleton (0 : Space) h1

/-- A function that does not vanish at the basepoints is not a domain. -/
theorem not_isFlowDomain_one : ¬ IsFlowDomain (I := 𝓡 3) (Manifold.Orientation.euclidean 3)
    (fun _ => (!₂[(1 : ℝ), 0, 0] : Space)) univ ∅ ∅ univ ∅ ∅ 1 := fun h =>
  one_ne_zero ((isFlowDomain_empty_iff.1 h).2 0 (mem_univ _))

end Examples

end Published3.Dynamics
