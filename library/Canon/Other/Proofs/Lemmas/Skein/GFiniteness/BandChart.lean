import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Interpolation
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.AxisChart
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeCharts

/-!
# The band of an edge

The band of an edge puts the height of a drawing along the axis of the edge, the first coordinate
upwards, by a factor that is large in the middle of the slab and small near the ports, and the
depth across the axis.

## Main definitions

* `Canon.Skein.bandCoords`: the coordinates along the axis of a point of a band.

## Main statements

* `Canon.Skein.exists_bandProfile`: the position along the axis as a function of the height.
* `Canon.Skein.GraphModel.isPositiveEmbedding_axisChart_bandCoords`
* `Canon.Skein.GraphModel.edge_eq_of_axisPoint_eq`: bands of different edges are apart.
-/

noncomputable section

open Set Filter Real Metric Canon.GraphSplitting
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- Two smooth increasing functions, the first below the second, continue one another. -/
private lemma exists_glue {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x)
    (hfg : f a < g b) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ x, 0 < deriv τ x) ∧ (∀ x ≤ a, τ x = f x) ∧
      ∀ x, b ≤ x → τ x = g x := by
  obtain ⟨τ, hτ, hτ', e, he, ha, hb⟩ :=
    Plumbing.exists_increasing_interpolation hab hf hg hf' hg' hfg
  let h : ℝ → ℝ := fun x => if x ≤ a then f x else if x < b then τ x else g x
  have hleft : ∀ x ≤ a, h =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [eventually_lt_nhds (show x < min (a + e) b by
      exact lt_min (by linarith) (by linarith))] with y hy
    obtain ⟨hy1, hy2⟩ := lt_min_iff.1 hy
    by_cases hy' : y ≤ a
    · simp [h, hy']
    · simp only [h, if_neg hy', if_pos hy2]
      exact ha y (abs_le.2 ⟨by linarith, by linarith⟩)
  have hright : ∀ x, b ≤ x → h =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [eventually_gt_nhds (show max (b - e) a < x by
      exact max_lt (by linarith) (by linarith))] with y hy
    obtain ⟨hy1, hy2⟩ := max_lt_iff.1 hy
    by_cases hy' : y < b
    · simp only [h, if_neg (not_le.2 hy2), if_pos hy']
      exact hb y (abs_le.2 ⟨by linarith, by linarith⟩)
    · simp [h, not_le.2 hy2, hy']
  have hmid : ∀ x, a < x → x < b → h =ᶠ[𝓝 x] τ := fun x hx hx' => by
    filter_upwards [eventually_gt_nhds hx, eventually_lt_nhds hx'] with y hy hy'
    simp [h, not_le.2 hy, hy']
  refine ⟨h, contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_,
    fun x hx => (hleft x hx).eq_of_nhds, fun x hx => (hright x hx).eq_of_nhds⟩
  all_goals rcases le_or_gt x a with hx | hx
  · exact hf.contDiffAt.congr_of_eventuallyEq (hleft x hx)
  · rcases le_or_gt b x with hx' | hx'
    exacts [hg.contDiffAt.congr_of_eventuallyEq (hright x hx'),
      hτ.contDiffAt.congr_of_eventuallyEq (hmid x hx hx')]
  · rw [(hleft x hx).deriv_eq]; exact hf' x
  · rcases le_or_gt b x with hx' | hx'
    · rw [(hright x hx').deriv_eq]; exact hg' x
    · rw [(hmid x hx hx').deriv_eq]; exact hτ' x

/-- The position along the axis: the radii `r₀ exp` of the sheets near the ports and linear in
the middle. -/
theorem exists_bandProfile {r₀ : ℝ} (hr : 0 < r₀) (hr' : r₀ * exp 2 ≤ 3) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧
      (∀ y ≤ -2, g y = -4 + r₀ * exp (y + 4)) ∧ (∀ y, 2 ≤ y → g y = 4 - r₀ * exp (-(y - 4))) ∧
      ∀ y, |y| ≤ 1 → g y = y / 3 := by
  set f₁ : ℝ → ℝ := fun y => -4 + r₀ * exp (y + 4)
  set f₂ : ℝ → ℝ := fun y => y / 3
  set f₃ : ℝ → ℝ := fun y => 4 - r₀ * exp (-(y - 4))
  have h₁ : ∀ y, 0 < deriv f₁ y := fun y => by
    rw [show f₁ = fun y => -4 + r₀ * exp (y + 4) from rfl,
      ((((hasDerivAt_id' y).add_const 4).exp).const_mul r₀ |>.const_add (-4)).deriv]
    positivity
  have h₂ : ∀ y, 0 < deriv f₂ y := fun y => by
    rw [show f₂ = fun y => y / 3 from rfl, ((hasDerivAt_id' y).div_const 3).deriv]
    norm_num
  have h₃ : ∀ y, 0 < deriv f₃ y := fun y => by
    rw [show f₃ = fun y => 4 - r₀ * exp (-(y - 4)) from rfl,
      ((((hasDerivAt_id' y).sub_const 4).fun_neg.exp).const_mul r₀ |>.const_sub 4).deriv]
    have := exp_pos (-(y - 4))
    nlinarith
  obtain ⟨τ, hτ, hτ', hτa, hτb⟩ := exists_glue (f := f₁) (g := f₂) (show (-2 : ℝ) < -1 by norm_num)
    (by fun_prop) h₁ (by fun_prop) h₂ (by
      simp only [f₁, f₂]; norm_num; linarith)
  obtain ⟨g, hg, hg', hga, hgb⟩ := exists_glue (f := τ) (g := f₃) (show (1 : ℝ) < 2 by norm_num)
    hτ hτ' (by fun_prop) h₃ (by
      rw [hτb 1 (by norm_num)]; simp only [f₂, f₃]; norm_num; linarith)
  refine ⟨g, hg, hg', fun y hy => (hga y (by linarith)).trans (hτa y hy), fun y hy => hgb y hy,
    fun y hy => ?_⟩
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  exact (hga y hy2).trans (hτb y hy1)

/-- The factor of the first coordinate of a band: `b` in the middle, `a` near the ports. -/
def bandFactor (a b y : ℝ) : ℝ :=
  a + (b - a) * (smoothTransition (2 - y) * smoothTransition (2 + y))

variable {a b : ℝ}

/-- The factor lies between its two values. -/
lemma bandFactor_mem (hab : a ≤ b) (y : ℝ) : bandFactor a b y ∈ Icc a b := by
  have h0 := mul_nonneg (smoothTransition.nonneg (2 - y)) (smoothTransition.nonneg (2 + y))
  have h1 := mul_le_one₀ (smoothTransition.le_one (2 - y)) (smoothTransition.nonneg (2 + y))
    (smoothTransition.le_one (2 + y))
  unfold bandFactor
  constructor <;> nlinarith

/-- In the middle the factor is `b`. -/
lemma bandFactor_middle {y : ℝ} (h : |y| ≤ 1) : bandFactor a b y = b := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [bandFactor, smoothTransition.one_of_one_le (show 1 ≤ 2 - y by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ 2 + y by linarith)]

/-- Near the ports the factor is `a`. -/
lemma bandFactor_ports {y : ℝ} (h : 2 ≤ |y|) : bandFactor a b y = a := by
  rcases le_abs'.1 h with h | h
  · simp [bandFactor, smoothTransition.zero_of_nonpos (show 2 + y ≤ 0 by linarith)]
  · simp [bandFactor, smoothTransition.zero_of_nonpos (show 2 - y ≤ 0 by linarith)]

/-- The coordinates along the axis of a point of a band. -/
def bandCoords (g : ℝ → ℝ) (Λ a b : ℝ) (z : StarCube.Space) : StarCube.Space :=
  !₂[g (z 1), Λ * z 2, bandFactor a b (z 1) * z 0]

namespace GraphModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {Γ : GraphModel o} {ρ δ : ℝ}

/-- An axis point past the middle of its slab in the coordinates of its ball. -/
lemma exists_axisPoint_past {e : Γ.Edge} {p : StarCube.Space} (h0 : |p 0| < 4 - ρ) (hρ : 0 < ρ)
    (h1 : |p 1| < δ) (h2 : |p 2| < δ) (hδ : δ ≤ 1 / 4) (hp : 3 / 2 ≤ |p 0|) :
    ∃ s, endSign s * p 0 = |p 0| ∧
      Γ.axisPoint e p = Γ.ball (Γ.endPoint (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p) ∧
      ρ < axialCoord (Γ.angle (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p) ∧
      |lateralCoord (Γ.angle (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p)| < δ ∧
      portMap Γ.width (Γ.angle (e, s)) s p ∈ closedBall 0 3 := by
  obtain ⟨s, hs⟩ : ∃ s, endSign s * p 0 = |p 0| := by
    rcases abs_choice (p 0) with h' | h'
    · exact ⟨true, by simp [endSign, h']⟩
    · exact ⟨false, by simp [endSign, h']⟩
  obtain ⟨eA, -, -⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s p
  obtain ⟨hl, hz⟩ := portMap_coord_bounds (Γ := Γ) (θ := Γ.angle (e, s)) (s := s) h1 h2
  exact ⟨s, hs, axisPoint_eq_ball (by linarith) (by linarith) (by linarith), by linarith, hl,
    mem_closedBall_zero_iff.2 (norm_le_of_coord (θ := Γ.angle (e, s)) (A := 5 / 2) (B := 1 / 2)
      (Z := 1 / 2) (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩) (hl.le.trans (by linarith))
      (hz.le.trans (by linarith)) (by norm_num))⟩

/-- An axis point in a ball is the glued point of one of the two ports. -/
theorem exists_portMap_of_axisPoint_eq_ball (hT : Γ.IsAxisThickness ρ δ) {e : Γ.Edge}
    {v : Γ.Vertex} {p q : StarCube.Space} (h0 : |p 0| < 4 - ρ) (h1 : |p 1| < δ) (h2 : |p 2| < δ)
    (hq : q ∈ closedBall 0 3) (h : Γ.axisPoint e p = Γ.ball v q) :
    ∃ s, Γ.endPoint (e, s) = v ∧ 1 / 2 ≤ endSign s * p 0 ∧
      q = portMap Γ.width (Γ.angle (e, s)) s p := by
  obtain ⟨hρ, -, -, hδ, -⟩ := hT
  rcases le_or_gt |p 0| 2 with hp | hp
  · rw [axisPoint, if_pos hp] at h
    obtain ⟨s, hs, hv, hq⟩ :=
      Γ.eq_portMap_of_ball_eq_tube v e q hq p ⟨hp, by linarith, by linarith⟩ h.symm
    exact ⟨s, hv, hs, hq⟩
  · obtain ⟨s, hs, he, -, -, hb⟩ := exists_axisPoint_past (Γ := Γ) (e := e) h0 hρ h1 h2 hδ
        (by linarith)
    rw [he] at h
    obtain rfl : Γ.endPoint (e, s) = v := by
      by_contra hne
      exact (Γ.disjoint_ball _ _ hne).le_bot ⟨⟨_, hb, h⟩, _, hq, rfl⟩
    exact ⟨s, rfl, by linarith, ((Γ.isPositiveEmbedding_ball _).1.injective h).symm⟩

/-- Axis points of different edges are apart. -/
theorem edge_eq_of_axisPoint_eq (hT : Γ.IsAxisThickness ρ δ) {e e' : Γ.Edge}
    {p p' : StarCube.Space} (h0 : |p 0| < 4 - ρ) (h1 : |p 1| < δ) (h2 : |p 2| < δ)
    (h0' : |p' 0| < 4 - ρ) (h1' : |p' 1| < δ) (h2' : |p' 2| < δ)
    (h : Γ.axisPoint e p = Γ.axisPoint e' p') : e = e' := by
  have key : ∀ (e e' : Γ.Edge) (p p' : StarCube.Space), |p 0| < 4 - ρ → |p 1| < δ → |p 2| < δ →
      |p' 0| < 4 - ρ → |p' 1| < δ → |p' 2| < δ → 2 < |p' 0| →
      Γ.axisPoint e p = Γ.axisPoint e' p' → e = e' := by
    intro e e' p p' h0 h1 h2 h0' h1' h2' hp' h
    obtain ⟨hρ, -, -, hδ, -⟩ := id hT
    obtain ⟨s', -, he', hA', hl', hb'⟩ := exists_axisPoint_past (Γ := Γ) (e := e') h0' hρ h1' h2' hδ
        (by linarith)
    rw [he'] at h
    obtain ⟨s, hv, hs, hq⟩ := exists_portMap_of_axisPoint_eq_ball hT h0 h1 h2 hb' h
    have hA : ρ < axialCoord (Γ.angle (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p) := by
      rw [(coord_portMap Γ.width (Γ.angle (e, s)) s p).1]
      have h' : endSign s * p 0 ≤ |p 0| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, (endSign_sq s).2, one_mul]
      linarith
    exact congrArg Prod.fst (eq_of_portMap_eq hT (a := (e, s)) (b := (e', s')) hv
      (q := portMap Γ.width (Γ.angle (e', s')) s' p') (hq ▸ hA) hA'
      (hq ▸ (portMap_coord_bounds h1 h2).1) hl')
  rcases le_or_gt |p' 0| 2 with hp' | hp'
  · rcases le_or_gt |p 0| 2 with hp | hp
    · by_contra hne
      rw [axisPoint, if_pos hp, axisPoint, if_pos hp'] at h
      exact (Γ.disjoint_tube e e' hne).le_bot
        ⟨⟨p, ⟨hp, by linarith [hT.2.2.2.1], by linarith [hT.2.2.2.1]⟩, h⟩,
          p', ⟨hp', by linarith [hT.2.2.2.1], by linarith [hT.2.2.2.1]⟩, rfl⟩
    · exact (key e' e p' p h0' h1' h2' h0 h1 h2 hp h.symm).symm
  · exact key e e' p p' h0 h1 h2 h0' h1' h2' hp' h

/-- The band is a positive embedding of space. -/
theorem isPositiveEmbedding_axisChart_bandCoords (hT : Γ.IsAxisThickness ρ δ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y) {Λ : ℝ} (hΛ : 0 < Λ) (ha : 0 < a)
    (hab : a ≤ b) (e : Γ.Edge) :
    IsPositiveEmbedding o (Γ.axisChart ρ δ e ∘ bandCoords g Λ a b) := by
  have hp : ∀ i, ContDiff ℝ ∞ fun z : StarCube.Space => z i := fun i =>
    contDiff_piLp_apply (p := 2) (i := i)
  have hl : ContDiff ℝ ∞ (bandFactor a b) := by
    unfold bandFactor
    exact contDiff_const.add (contDiff_const.mul
      ((smoothTransition.contDiff.comp (by fun_prop)).mul
        (smoothTransition.contDiff.comp (by fun_prop))))
  have hs : ContDiff ℝ ∞ (bandCoords g Λ a b) := contDiff_piLp' 2 fun i => by
    fin_cases i
    exacts [hg.comp (hp 1), contDiff_const.mul (hp 2), (hl.comp (hp 1)).mul (hp 0)]
  refine (isPositiveEmbedding_axisChart hT e).comp_of_det_pos hs (fun z w hzw => ?_) fun q => ?_
  · have e0 : g (z 1) = g (w 1) := by simpa [bandCoords] using congrArg (· 0) hzw
    have e1 : z 1 = w 1 := (strictMono_of_deriv_pos hg').injective e0
    have e2 : Λ * z 2 = Λ * w 2 := by simpa [bandCoords] using congrArg (· 1) hzw
    have e3 : bandFactor a b (w 1) * z 0 = bandFactor a b (w 1) * w 0 := by
      simpa [bandCoords, e1] using congrArg (· 2) hzw
    ext i; fin_cases i
    exacts [mul_left_cancel₀ (ha.trans_le (bandFactor_mem hab _).1).ne' e3, e1,
      mul_left_cancel₀ hΛ.ne' e2]
  let P : Fin 3 → StarCube.Space →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hP : ∀ i, HasFDerivAt (fun z : StarCube.Space => z i) (P i) q := fun i => (P i).hasFDerivAt
  have hfd : ∀ (i : Fin 3) (D : StarCube.Space →L[ℝ] ℝ),
      HasFDerivAt (fun z => bandCoords g Λ a b z i) D q →
        ∀ v, fderiv ℝ (bandCoords g Λ a b) q v i = D v := fun i D hD v => by
    rw [← hD.fderiv]
    exact ((DFunLike.congr_fun ((P i).hasFDerivAt.comp q
      (hs.differentiable (by simp) q).hasFDerivAt).fderiv v)).symm
  have d0 := hfd 0 (deriv g (q 1) • P 1)
    ((HasDerivAt.comp_hasFDerivAt (f := fun z : StarCube.Space => z 1) q
      (hg.differentiable (by simp) (q 1)).hasDerivAt (hP 1)).congr_of_eventuallyEq
      (.of_forall fun z => by simp [bandCoords]))
  have d1 := hfd 1 (Λ • P 2)
    (((hP 2).const_mul Λ).congr_of_eventuallyEq (.of_forall fun z => by simp [bandCoords]))
  have d2 := hfd 2 (bandFactor a b (q 1) • P 0 + q 0 • (deriv (bandFactor a b) (q 1) • P 1))
    (((HasDerivAt.comp_hasFDerivAt (f := fun z : StarCube.Space => z 1) q
      (hl.differentiable (by simp) (q 1)).hasDerivAt (hP 1)).mul (hP 0)).congr_of_eventuallyEq
      (.of_forall fun z => by simp [bandCoords]))
  rw [Matrix.det_fin_three]
  simp [d0, d1, d2, P]
  have := ha.trans_le (bandFactor_mem hab (q 1)).1
  have := hg' (q 1)
  positivity

end GraphModel

end Canon.Skein

end
