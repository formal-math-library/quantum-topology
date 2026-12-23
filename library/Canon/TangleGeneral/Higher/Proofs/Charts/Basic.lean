import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.TangleGeneral.VerticalGraph

/-!
# Charts of families of tangles at their horizontal points

Near each of its points a family of any dimension is, in a product window, the graph of a map of a
linear projection which is bijective on the vertical tangent space, and of the parameter.  The
vertical spaces are the images of the differentials of the graph, so that the points at which they
are horizontal for a coordinate are the critical points of that coordinate on the graph.  Such
points avoid the intervals of the directions up to that coordinate, and those at which the
differential of the slope is injective persist as smooth sections over the parameter.

## Main definitions

* `TangleGeneral.Higher.IsSheetChart M x q g δ ε`: the graph is the family in the window.
* `TangleGeneral.Higher.chartVelocity g b`, `chartSlope g i b`: its differentials.

## Main results

* `TangleGeneral.Higher.exists_isSheetChart`: charts exist at every point.
* `TangleGeneral.Higher.IsSheetChart.horizontal_iff`: horizontal points are critical points.
* `TangleGeneral.Higher.IsSheetChart.exists_horizontalSection`: persistence.
* `TangleGeneral.Higher.not_mem_interval_of_horizontal`: horizontal points and the intervals.
-/

open Set Filter Metric HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {r n d l : ℕ} {K : Fin d → ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- In the window of radius `δ` in the position and `ε` in the value of `q` and in the parameter
about the point `x` the members of `M` are the values of `g`, a smooth section of `q` whose values
stay within half of the radius. -/
structure IsSheetChart (M : Set (Total r d l)) (x : Total r d l)
    (q : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] G)
    (g : G × (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ)) (δ ε : ℝ) : Prop where
  /-- The radius in the value and the parameter is positive. -/
  pos : 0 < ε
  /-- It is at most the radius in the position. -/
  le : ε ≤ δ
  /-- The graph is smooth in the window. -/
  contDiffOn : ContDiffOn ℝ ∞ g (ball (q (x.1, x.2.1), x.2.2.1) ε)
  /-- The point is on the graph. -/
  apply_centre : g (q (x.1, x.2.1), x.2.2.1) = (x.1, x.2.1)
  /-- The values stay within half of the radius. -/
  dist_lt : ∀ b ∈ ball (q (x.1, x.2.1), x.2.2.1) ε, dist (g b) (x.1, x.2.1) < δ / 2
  /-- It is a section of the projection. -/
  proj_apply : ∀ b ∈ ball (q (x.1, x.2.1), x.2.2.1) ε, q (g b) = b.1
  /-- Its values are points of the members. -/
  apply_mem : ∀ (a : G) (s : ExtSimplex l), (a, s.1) ∈ ball (q (x.1, x.2.1), x.2.2.1) ε →
    ((g (a, s.1)).1, (g (a, s.1)).2, s) ∈ M
  /-- In the window the members are the graph. -/
  mem_iff : ∀ y : Total r d l, (q (y.1, y.2.1), y.2.2.1) ∈ ball (q (x.1, x.2.1), x.2.2.1) ε →
    dist (y.1, y.2.1) (x.1, x.2.1) < δ →
      (y ∈ M ↔ (y.1, y.2.1) = g (q (y.1, y.2.1), y.2.2.1))

/-- **Charts exist**: at a point of a family, over every projection which is bijective on the
vertical tangent space. -/
theorem exists_isSheetChart (σ : PBordSimplex r n d K l) {x : Total r d l} (hx : x ∈ σ.M)
    (q : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] G)
    (hq : Function.Bijective (q.toLinearMap.domRestrict (verticalSpace σ.M x))) :
    ∃ (δ ε : ℝ) (g : G × (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ)),
      IsSheetChart σ.M x q g δ ε := by
  obtain ⟨δ, ε, g, hε, hεδ, hg, hgx, hb, hM, hiff⟩ := exists_verticalGraph σ hx q hq
  exact ⟨δ, ε, g, hε, hεδ, hg, hgx, fun b h ↦ (hb b h).1, fun b h ↦ (hb b h).2, hM, hiff⟩

/-- The differential of a graph in the values of the projection. -/
def chartVelocity (g : G × (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ))
    (b : G × (Fin (l + 1) → ℝ)) : G →L[ℝ] (Fin r → ℝ) × (Fin d → ℝ) :=
  (fderiv ℝ g b).comp (ContinuousLinearMap.inl ℝ G (Fin (l + 1) → ℝ))

/-- The differential of one coordinate of a graph in the values of the projection. -/
def chartSlope (g : G × (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ)) (i : Fin d)
    (b : G × (Fin (l + 1) → ℝ)) : G →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ))).comp
    (chartVelocity g b)

/-- The slope of a chart is a component of its velocity. -/
theorem chartSlope_apply (g : G × (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ)) (i : Fin d)
    (b : G × (Fin (l + 1) → ℝ)) (w : G) : chartSlope g i b w = (chartVelocity g b w).2 i :=
  rfl

/-- The slope is the differential of the coordinate at a fixed parameter. -/
theorem chartSlope_eq_fderiv {g : G × (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ)}
    {b : G × (Fin (l + 1) → ℝ)} (hg : DifferentiableAt ℝ g b) (i : Fin d) :
    chartSlope g i b = fderiv ℝ (fun a ↦ (g (a, b.2)).2 i) b.1 :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ))).hasFDerivAt.comp b.1
      (hg.hasFDerivAt.comp b.1 (hasFDerivAt_prodMk_left b.1 b.2))).fderiv.symm

namespace IsSheetChart

section Graph

variable {M : Set (Total r d l)} {x : Total r d l} {q : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] G}
  {g : G × (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ)} {δ ε : ℝ} (h : IsSheetChart M x q g δ ε)
include h

/-- The graph is differentiable in the window. -/
theorem differentiableAt {b : G × (Fin (l + 1) → ℝ)}
    (hb : b ∈ ball (q (x.1, x.2.1), x.2.2.1) ε) : DifferentiableAt ℝ g b :=
  (h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hb)).differentiableAt (by simp)

/-- The differential of the graph is a section of the projection. -/
theorem proj_velocity {b : G × (Fin (l + 1) → ℝ)}
    (hb : b ∈ ball (q (x.1, x.2.1), x.2.2.1) ε) (w : G) : q (chartVelocity g b w) = w := by
  have h₁ : HasFDerivAt (fun c ↦ q (g c)) (q.comp (fderiv ℝ g b)) b :=
    q.hasFDerivAt.comp b (h.differentiableAt hb).hasFDerivAt
  have h₂ : (fun c ↦ q (g c)) =ᶠ[𝓝 b] Prod.fst :=
    eventually_of_mem (isOpen_ball.mem_nhds hb) fun c hc ↦ h.proj_apply c hc
  exact DFunLike.congr_fun ((h₁.congr_of_eventuallyEq h₂.symm).unique hasFDerivAt_fst) (w, 0)

/-- The slopes vary smoothly in the window. -/
theorem contDiffOn_chartSlope (i : Fin d) :
    ContDiffOn ℝ ∞ (chartSlope g i) (ball (q (x.1, x.2.1), x.2.2.1) ε) :=
  contDiffOn_const.clm_comp
    (((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).1 h.contDiffOn).2.clm_comp
      contDiffOn_const)

end Graph

variable {σ : PBordSimplex r n d K l} {x : Total r d l} {q : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] G}
  {g : G × (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ)} {δ ε : ℝ}
  (h : IsSheetChart σ.M x q g δ ε)
include h

/-- The differentials of the graph are vertical tangent vectors. -/
theorem velocity_mem {a : G} {s : ExtSimplex l}
    (ha : (a, s.1) ∈ ball (q (x.1, x.2.1), x.2.2.1) ε) (w : G) :
    chartVelocity g (a, s.1) w ∈
      verticalSpace σ.M ((g (a, s.1)).1, (g (a, s.1)).2, s) := by
  have hline : HasDerivAt (fun t : ℝ ↦ (a + t • w, s.1)) (w, 0) 0 :=
    ((by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w :
      HasDerivAt (fun t : ℝ ↦ t • w) w 0).const_add a).prodMk (hasDerivAt_const 0 s.1)
  have hd : HasDerivAt (fun t : ℝ ↦ g (a + t • w, s.1)) (chartVelocity g (a, s.1) w) 0 :=
    (h.differentiableAt ha).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h₁ : HasDerivAt (fun t : ℝ ↦ (g (a + t • w, s.1)).1) (chartVelocity g (a, s.1) w).1 0 :=
    (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin d → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
  have h₂ : HasDerivAt (fun t : ℝ ↦ (g (a + t • w, s.1)).2) (chartVelocity g (a, s.1) w).2 0 :=
    (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
  show (((chartVelocity g (a, s.1) w).1, (chartVelocity g (a, s.1) w).2, 0) : Ambient r d l) ∈
    tangentSpace _ _
  refine mem_tangentSpace_of_hasDerivAt (h₁.prodMk (h₂.prodMk (hasDerivAt_const 0 s.1)))
    (by simp [Total.toAmbient]) ?_
  filter_upwards [hline.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (by simpa using ha))] with t ht
  exact ⟨_, h.apply_mem _ s ht, rfl⟩

/-- The vertical spaces along a chart are the images of its differentials. -/
theorem verticalSpace_eq_range (hG : Module.finrank ℝ G = n) {a : G}
    {s : ExtSimplex l} (ha : (a, s.1) ∈ ball (q (x.1, x.2.1), x.2.2.1) ε) :
    verticalSpace σ.M ((g (a, s.1)).1, (g (a, s.1)).2, s) =
      LinearMap.range (chartVelocity g (a, s.1)).toLinearMap := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨w, rfl⟩
    exact h.velocity_mem ha w
  · rw [LinearMap.finrank_range_of_inj, hG, σ.finrank_verticalSpace (h.apply_mem a s ha)]
    exact Function.LeftInverse.injective (g := q) fun w ↦ h.proj_velocity ha w

/-- **Horizontal points are critical points**: along a chart the vertical space is horizontal for a
coordinate exactly where the slope of the coordinate vanishes. -/
theorem horizontal_iff (hG : Module.finrank ℝ G = n) {a : G}
    {s : ExtSimplex l} (ha : (a, s.1) ∈ ball (q (x.1, x.2.1), x.2.2.1) ε) (i : Fin d) :
    (∀ v ∈ verticalSpace σ.M ((g (a, s.1)).1, (g (a, s.1)).2, s), v.2 i = 0) ↔
      chartSlope g i (a, s.1) = 0 := by
  rw [h.verticalSpace_eq_range hG ha]
  exact ⟨fun hv ↦ ContinuousLinearMap.ext fun w ↦ hv _ ⟨w, rfl⟩,
    fun h0 _ ⟨w, hw⟩ ↦ hw ▸ DFunLike.congr_fun h0 w⟩

/-- **Persistence**: near a horizontal point at which the differential of the slope is injective,
the horizontal points of the members are a smooth section over the parameter. -/
theorem exists_horizontalSection [FiniteDimensional ℝ G] (hG : Module.finrank ℝ G = n)
    {i : Fin d} (h0 : chartSlope g i (q (x.1, x.2.1), x.2.2.1) = 0)
    (h1 : Function.Injective
      fun w ↦ fderiv ℝ (chartSlope g i) (q (x.1, x.2.1), x.2.2.1) (w, 0)) :
    ∃ (θ η : ℝ) (p : (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ)), 0 < θ ∧ 0 < η ∧
      ContDiffOn ℝ ∞ p (ball x.2.2.1 η) ∧ p x.2.2.1 = (x.1, x.2.1) ∧
      (∀ s : ExtSimplex l, s.1 ∈ ball x.2.2.1 η → ((p s.1).1, (p s.1).2, s) ∈ σ.M ∧
        ∀ v ∈ verticalSpace σ.M ((p s.1).1, (p s.1).2, s), v.2 i = 0) ∧
      ∀ y ∈ σ.M, y.2.2.1 ∈ ball x.2.2.1 η → dist (y.1, y.2.1) (x.1, x.2.1) < θ →
        (∀ v ∈ verticalSpace σ.M y, v.2 i = 0) → (y.1, y.2.1) = p y.2.2.1 := by
  let D : G →ₗ[ℝ] G →L[ℝ] ℝ :=
    ((fderiv ℝ (chartSlope g i) (q (x.1, x.2.1), x.2.2.1)).comp
      (ContinuousLinearMap.inl ℝ G (Fin (l + 1) → ℝ))).toLinearMap
  have hfin : Module.finrank ℝ G = Module.finrank ℝ (G →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := G)).symm.trans
      (LinearMap.toContinuousLinearMap : (G →ₗ[ℝ] ℝ) ≃ₗ[ℝ] G →L[ℝ] ℝ).finrank_eq
  have hb := mem_ball_self (x := ((q (x.1, x.2.1), x.2.2.1) : G × (Fin (l + 1) → ℝ))) h.pos
  obtain ⟨θ', η', c, hθ', hη', hc, hc0, hball, hzero⟩ := exists_smoothZeroSection isOpen_ball
    (h.contDiffOn_chartSlope i) hb h0
    ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := D)).1 h1⟩
  obtain ⟨θ, hθ, hθq⟩ := Metric.mem_nhds_iff.1
    (q.continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (q (x.1, x.2.1)) (lt_min hθ' h.pos)) : _ ∈ 𝓝 ((x.1, x.2.1)))
  refine ⟨min θ δ, η', fun s ↦ g (c s, s), lt_min hθ (h.pos.trans_le h.le), hη',
    h.contDiffOn.comp (hc.prodMk contDiffOn_id) fun s hs ↦ (hzero s hs _ (hball s hs)).1, ?_,
    fun s hs ↦ ?_, fun y hy hys hyd hh ↦ ?_⟩
  · show g (c x.2.2.1, x.2.2.1) = _
    rw [hc0, h.apply_centre]
  · obtain ⟨hdom, hiff⟩ := hzero _ hs _ (hball _ hs)
    exact ⟨h.apply_mem _ _ hdom, (h.horizontal_iff hG hdom i).2 (hiff.2 rfl)⟩
  · have hq' := hθq (mem_ball.2 (hyd.trans_le (min_le_left _ _)))
    have hqa : q (y.1, y.2.1) ∈ ball (q (x.1, x.2.1)) θ' :=
      ball_subset_ball (min_le_left _ _) hq'
    obtain ⟨hdom, hiff⟩ := hzero _ hys _ hqa
    have he := (h.mem_iff y hdom (hyd.trans_le (min_le_right _ _))).1 hy
    have hy' : ((g (q (y.1, y.2.1), y.2.2.1)).1, (g (q (y.1, y.2.1), y.2.2.1)).2, y.2.2) = y := by
      rw [← he]
    exact he.trans (congrArg (fun a ↦ g (a, y.2.2.1))
      (hiff.1 ((h.horizontal_iff hG hdom i).1 (by rwa [hy']))))

end IsSheetChart

/-- A point whose vertical space is horizontal for a coordinate avoids the intervals of all
directions up to that coordinate. -/
theorem not_mem_interval_of_horizontal (σ : PBordSimplex r n d K l) {x : Total r d l}
    (hx : x ∈ σ.M) {i j : Fin d} (hji : j ≤ i)
    (hh : ∀ v ∈ verticalSpace σ.M x, v.2 i = 0) (c : Fin (K j + 1)) :
    ¬ ((σ.I j).a c x.2.2 ≤ x.2.1 j ∧ x.2.1 j ≤ (σ.I j).b c x.2.2) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hxS, m, F, -, hF, -, honto⟩ := σ.cut_submersive j c x hx h1 h2
  obtain ⟨e, he, hpe⟩ := honto (fun _ ↦ 1, 0) ⟨trivial, Submodule.zero_mem _⟩
  obtain ⟨hp₁, hp₂⟩ := Prod.ext_iff.1 hpe
  refine one_ne_zero ((congrFun hp₁ ⟨i, hji⟩).symm.trans (hh (e.1, e.2.1) ?_))
  show ((e.1, e.2.1, 0) : Ambient r d l) ∈ tangentSpace _ _
  rw [tangentSpace_eq_ker hF hxS,
    show ((e.1, e.2.1, 0) : Ambient r d l) = e from Prod.ext rfl (Prod.ext rfl hp₂.symm)]
  exact he

end TangleGeneral.Higher
