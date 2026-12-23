import Canon.Lemmas.Analysis.SecondDerivative
import Canon.TangleGeneral.Higher.Proofs.Morse.ChartLemmas
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.GraphRadius
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.RowPlane
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SaddleGraph

/-!
# The height of a graph near a Morse point

Near a horizontal point with an aligned Morse patch of index `j` let a member be a graph over a
horizontal plane through the axes of the rows.  Then its height is critical at the point, with
Hessian positive on the vectors with vanishing rows and negative on their complement for it.  The
height and its derivatives along the plane are smooth in the coordinates and the parameter.

## Main definitions

* `TangleGeneral.Higher.IsSaddleChart j σ c e ρ`: such points, planes and radii.
* `TangleGeneral.Higher.graphRest`, `graphHeight`, `graphHessian`: the displacement from the plane,
  its height and the Hessian of this height.
* `TangleGeneral.Higher.RowsVanish j e s z`: the rows of the vector with these coordinates vanish.

## Main results

* `TangleGeneral.Higher.IsSaddleChart.fderiv_graphHeight_zero`: the height is critical.
* `TangleGeneral.Higher.IsSaddleChart.graphHessian_pos`, `graphHessian_neg`: the signs.
* `TangleGeneral.Higher.IsSaddleChart.continuousAt_graphHessian`: continuity.
-/

open Set Filter Function Metric HigherBord Canon.Bordism
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- The differential along the first factor of a smooth function on a product is smooth. -/
theorem contDiffAt_fderiv_left {V P F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V × P → F} {q : V × P} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (fun b : V × P ↦ fderiv ℝ (fun v ↦ f (v, b.2)) b.1) q :=
  ContDiffAt.fderiv (f := fun (b : V × P) v ↦ f (v, b.2)) (g := Prod.fst)
    (ContDiffAt.comp (g := f) (f := fun p : (V × P) × V ↦ (p.2, p.1.2)) (q, q.1) hf
      (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst)))
    contDiffAt_fst le_rfl

variable {k n j l m : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- The rows of the vector with given coordinates in a frame vanish. -/
def RowsVanish (j : ℕ) (e : ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (s : ExtSimplex l) (z : Fin (n + 1) → ℝ) : Prop :=
  ∀ r, morseWeight k n j r < 0 → e s z r.castSucc = 0

/-- **Horizontal points with patches, frames of planes through the axes of the rows and radii of
graphs over them.** -/
structure IsSaddleChart (j : ℕ) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (c : ExtSimplex l → Fin (k + (n + 1)) → ℝ)
    (e : ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (ρ : ExtSimplex l → ℝ) : Prop extends IsFramedCentre σ c e where
  /-- The points are horizontal. -/
  horizontal : ∀ s, ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s),
    v.2 (Fin.last (k + n)) = 0
  /-- The planes are horizontal. -/
  frame_last : ∀ s v, e s v (Fin.last (k + n)) = 0
  /-- Below the top index they contain the axes of the rows. -/
  exists_row_axis : ∀ s, j ≤ n → ∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j →
    ∃ v, e s v = Pi.single r.castSucc 1
  /-- The members have patches at the points. -/
  exists_patch : ∀ s, ∃ B, c s ∈ B ∧
    HasMorsePatchOn (k := k) (n := n) j (timesSlice (k := k) (n := n) σ.M s) B
  /-- The radii move continuously. -/
  continuous_radius : Continuous ρ
  /-- They are positive. -/
  radius_pos : ∀ s, 0 < ρ s
  /-- The members are graphs over the balls. -/
  exists_ball : ∀ s, ∃ δ, IsGraphBall σ c e s δ (ρ s)

/-- The displacement of the graph from the plane. -/
def graphRest (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (c : ExtSimplex l → Fin (k + (n + 1)) → ℝ)
    (e : ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (ρ : ExtSimplex l → ℝ) (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    Fin (k + (n + 1)) → ℝ :=
  graphLift σ c e s (ρ s) v - c s - e s v

/-- The height of the graph over the plane. -/
def graphHeight (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (c : ExtSimplex l → Fin (k + (n + 1)) → ℝ)
    (e : ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (ρ : ExtSimplex l → ℝ) (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) : ℝ :=
  graphRest σ c e ρ s v (Fin.last (k + n))

/-- The Hessian of the height. -/
def graphHessian (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (c : ExtSimplex l → Fin (k + (n + 1)) → ℝ)
    (e : ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (ρ : ExtSimplex l → ℝ) (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (graphHeight σ c e ρ s)) v

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
  {e : ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {ρ : ExtSimplex l → ℝ}

/-- **The displacement pulls back.** -/
theorem graphRest_spatial (f : Fin (m + 1) → Fin (l + 1)) (t : ExtSimplex m) :
    graphRest (σ.spatial f) (c ∘ ExtSimplex.map f) (e ∘ ExtSimplex.map f) (ρ ∘ ExtSimplex.map f) t =
      graphRest σ c e ρ (ExtSimplex.map f t) :=
  funext fun v ↦ by simp only [graphRest, comp_apply, graphLift_spatial]

namespace IsSaddleChart

variable (h : IsSaddleChart j σ c e ρ)
include h

/-- **The displacement is smooth** over the balls. -/
theorem contDiffAt_graphRest {v : Fin (n + 1) → ℝ} {p : Fin (l + 1) → ℝ}
    (hv : ‖v‖ < 3 * ρ (toSimplex p)) :
    ContDiffAt ℝ ∞ (fun b : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      graphRest σ c e ρ (toSimplex b.2) b.1) (v, p) :=
  ((h.contDiffAt_graphLift h.continuous_radius (fun t ↦ (h.radius_pos t).le) h.exists_ball hv).sub
    (h.contDiff_centre.comp contDiff_snd).contDiffAt).sub
      (((contDiff_toSimplex_of_isSmooth h.smooth_frame).comp contDiff_snd).clm_apply
        contDiff_fst).contDiffAt

/-- So is the height. -/
theorem contDiffAt_graphHeight {v : Fin (n + 1) → ℝ} {p : Fin (l + 1) → ℝ}
    (hv : ‖v‖ < 3 * ρ (toSimplex p)) :
    ContDiffAt ℝ ∞ (fun b : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      graphHeight σ c e ρ (toSimplex b.2) b.1) (v, p) :=
  (contDiff_apply ℝ ℝ (Fin.last (k + n))).contDiffAt.comp (v, p) (h.contDiffAt_graphRest hv)

/-- The Hessians are smooth over the balls. -/
theorem contDiffAt_graphHessian {v : Fin (n + 1) → ℝ} {p : Fin (l + 1) → ℝ}
    (hv : ‖v‖ < 3 * ρ (toSimplex p)) :
    ContDiffAt ℝ ∞ (fun b : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      graphHessian σ c e ρ (toSimplex b.2) b.1) (v, p) :=
  contDiffAt_fderiv_left (f := fun b : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      fderiv ℝ (graphHeight σ c e ρ (toSimplex b.2)) b.1)
    (contDiffAt_fderiv_left (h.contDiffAt_graphHeight hv))

/-- **The Hessians move continuously.** -/
theorem continuousAt_graphHessian {s : ExtSimplex l} {v : Fin (n + 1) → ℝ}
    (hv : ‖v‖ < 3 * ρ s) :
    ContinuousAt (fun z : ExtSimplex l × (Fin (n + 1) → ℝ) ↦
      graphHessian σ c e ρ z.1 z.2) (s, v) := by
  have hc := ContinuousAt.comp
    (g := fun b : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      graphHessian σ c e ρ (toSimplex b.2) b.1)
    (f := fun z : ExtSimplex l × (Fin (n + 1) → ℝ) ↦ (z.2, z.1.1)) (x := (s, v))
    (h.contDiffAt_graphHessian (p := s.1) (by rwa [toSimplex_val])).continuousAt
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).continuousAt
  exact hc.congr (Eventually.of_forall fun z ↦ by simp only [comp_apply, toSimplex_val])

/-- At one parameter the displacement is smooth on the ball. -/
theorem contDiffAt_graphRest_at {s : ExtSimplex l} {v : Fin (n + 1) → ℝ} (hv : ‖v‖ < 3 * ρ s) :
    ContDiffAt ℝ ∞ (graphRest σ c e ρ s) v := by
  have hc := ContDiffAt.comp
    (g := fun b : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      graphRest σ c e ρ (toSimplex b.2) b.1)
    (f := fun w ↦ (w, s.1)) v (h.contDiffAt_graphRest (p := s.1) (by rwa [toSimplex_val]))
    (contDiffAt_id.prodMk contDiffAt_const)
  exact hc.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
    simp only [comp_apply, toSimplex_val])

/-- So is the height. -/
theorem contDiffAt_graphHeight_at {s : ExtSimplex l} {v : Fin (n + 1) → ℝ} (hv : ‖v‖ < 3 * ρ s) :
    ContDiffAt ℝ ∞ (graphHeight σ c e ρ s) v :=
  (contDiff_apply ℝ ℝ (Fin.last (k + n))).contDiffAt.comp v (h.contDiffAt_graphRest_at hv)

/-- Within the balls the displacement has no coordinates. -/
theorem leftInverse_graphRest (s : ExtSimplex l) {v : Fin (n + 1) → ℝ} (hv : ‖v‖ ≤ 3 * ρ s) :
    leftInverse (e s) (graphRest σ c e ρ s v) = 0 := by
  have hl := (isGraphPoint_graphLift (h.exists_ball s) hv).2
  rw [graphCoord] at hl
  rw [graphRest, map_sub, hl, leftInverse_apply (h.injective_frame s), sub_self]

/-- It vanishes at the origin. -/
theorem graphRest_zero (s : ExtSimplex l) : graphRest σ c e ρ s 0 = 0 := by
  simp [graphRest, h.graphLift_zero h.exists_ball s]

/-- The height is zero at the origin. -/
theorem graphHeight_zero (s : ExtSimplex l) : graphHeight σ c e ρ s 0 = 0 := by
  simp [graphHeight, h.graphRest_zero]

/-- **The height is critical at the origin.** -/
theorem fderiv_graphHeight_zero (s : ExtSimplex l) :
    fderiv ℝ (graphHeight σ c e ρ s) 0 = 0 := by
  have hpos : ‖(0 : Fin (n + 1) → ℝ)‖ < 3 * ρ s := by simp [h.radius_pos s]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hR : HasDerivAt (fun t : ℝ ↦ graphRest σ c e ρ s (t • w))
      (fderiv ℝ (graphRest σ c e ρ s) 0 w) 0 :=
    ((h.contDiffAt_graphRest_at hpos).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (by simp)
  have hP : HasDerivAt (fun t : ℝ ↦ c s + e s (t • w) + graphRest σ c e ρ s (t • w))
      (e s w + fderiv ℝ (graphRest σ c e ρ s) 0 w) 0 :=
    (((e s).hasFDerivAt.comp_hasDerivAt 0 hline).const_add (c s)).add hR
  have hmem : ((0 : Fin 0 → ℝ), e s w + fderiv ℝ (graphRest σ c e ρ s) 0 w) ∈
      verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s) := by
    refine mem_tangentSpace_of_hasDerivAt
      (γ := fun t : ℝ ↦ ((0 : Fin 0 → ℝ),
        c s + e s (t • w) + graphRest σ c e ρ s (t • w), s.1))
      ((hasDerivAt_const (0 : ℝ) (0 : Fin 0 → ℝ)).prodMk (hP.prodMk (hasDerivAt_const (0 : ℝ) s.1)))
      (by simp [Total.toAmbient, h.graphRest_zero]) ?_
    filter_upwards [hline.continuousAt.norm.eventually
      (Iio_mem_nhds (show ‖(0 : ℝ) • w‖ < 3 * ρ s by simpa using hpos))] with t ht
    obtain ⟨⟨δ, -, -, hm⟩, -⟩ := isGraphPoint_graphLift (h.exists_ball s) (le_of_lt ht)
    exact ⟨_, hm, by simp [Total.toAmbient, graphRest]⟩
  have hlast := h.horizontal s _ hmem
  simp only [Pi.add_apply, h.frame_last, zero_add] at hlast
  show fderiv ℝ (fun v ↦ graphRest σ c e ρ s v (Fin.last (k + n))) 0 w = 0
  rw [(hasFDerivAt_pi'.1 ((h.contDiffAt_graphRest_at hpos).differentiableAt
    (by simp)).hasFDerivAt (Fin.last (k + n))).fderiv]
  exact hlast

/-- The Hessian at the origin is symmetrical. -/
theorem graphHessian_comm (s : ExtSimplex l) (y z : Fin (n + 1) → ℝ) :
    graphHessian σ c e ρ s 0 y z = graphHessian σ c e ρ s 0 z y :=
  ((h.contDiffAt_graphHeight_at (s := s) (v := 0) (by simp [h.radius_pos s])).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq y z

/-- The coordinates of the frame at the rows are those of the vertical vectors. -/
theorem frame_leftInverse_row {s : ExtSimplex l} (hj : j ≤ n) {r : Fin (k + n)}
    (hr : k + n ≤ (r : ℕ) + j) (u : Fin (k + (n + 1)) → ℝ) :
    e s (leftInverse (e s) u) r.castSucc = u r.castSucc := by
  obtain ⟨a, ha⟩ := h.exists_row_axis s hj r hr
  have h0 : leftInverse (e s) (u - e s (leftInverse (e s) u)) = 0 := by
    rw [map_sub, leftInverse_apply (h.injective_frame s), sub_self]
  have := sum_mul_eq_zero_of_leftInverse_eq_zero (h.injective_frame s) h0 a
  rw [ha] at this
  simp [Pi.single_apply] at this
  linarith

/-- **The Hessian at the origin is that of a Morse form in suitable coordinates.** -/
theorem exists_coordinates (s : ExtSimplex l) :
    ∃ (Q : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
      (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)),
      Q ∈ CobordismGeneral.Generation.morseForms j ∧ Surjective A ∧
      (∀ a b, graphHessian σ c e ρ s 0 (A a) (A b) = Q a b) ∧
      ∀ a, RowsVanish j e s (A a) ↔
        (∀ i : Fin (n + 1), (i : ℕ) < j → a i = 0) := by
  obtain ⟨B, hB, W, dom, φ, F, hW, hTB, hc⟩ := h.exists_patch s
  obtain ⟨p₀, hp₀, hφ⟩ := (hc.mem_iff (c s) () (mem_univ _)).1
    ⟨h.mem s, hTB ⟨h.mem s, hB⟩⟩
  have hT : ∀ y, (y, ()) ∈ Prod.fst ⁻¹' (timesSlice (k := k) (n := n) σ.M s ∩ W) →
      ((0 : Fin 0 → ℝ), y, s) ∈ σ.M := fun y hy ↦ hy.1
  have hφs : ContDiffAt ℝ ∞ (fun p ↦ φ (p, ())) p₀ := (hc.smooth.1 (p₀, ()) hp₀).of_le le_rfl
  let ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun p ↦ graphCoord c e s (φ (p, ()))
  let A := (leftInverse (e s)).comp (fibreDeriv φ (p₀, ()))
  have hψ : ContDiffAt ℝ ∞ ψ p₀ :=
    (leftInverse (e s)).contDiff.contDiffAt.comp p₀ (hφs.sub contDiffAt_const)
  have hψ₀ : ψ p₀ = 0 := by simp only [ψ, hφ, IsFramedCentre.graphCoord_centre]
  have hψd : fderiv ℝ ψ p₀ = A :=
    ((leftInverse (e s)).hasFDerivAt.comp p₀
      ((hφs.differentiableAt (by simp)).hasFDerivAt.sub_const (c s))).fderiv
  obtain ⟨δ, hb⟩ := h.exists_ball s
  have hev : (fun p ↦ F (p, ()) - c s (Fin.last (k + n))) =ᶠ[𝓝 p₀]
      graphHeight σ c e ρ s ∘ ψ := by
    filter_upwards [hc.eventually_mem hp₀, (hφs.continuousAt.dist continuousAt_const).eventually
      (Iio_mem_nhds (show dist (φ (p₀, ())) (c s) < δ by simpa [hφ] using hb.pos))] with p hp hd
    have hm := hT _ ((hc.mem_iff (φ (p, ())) () (mem_univ _)).2 ⟨p, hp, rfl⟩)
    have hl : graphLift σ c e s (ρ s) (ψ p) = φ (p, ()) :=
      graphLift_eq ⟨δ, hb, hd, hm⟩ rfl
    simp only [comp_apply, graphHeight, graphRest, Pi.sub_apply, h.frame_last, sub_zero]
    rw [hl, hc.last_eq (p, ()) hp]
  have hH : ∀ a b, graphHessian σ c e ρ s 0 (A a) (A b) =
      fibreDeriv (fibreDeriv F) (p₀, ()) a b := fun a b ↦ by
    have h2 := SecondDerivative.fderiv_fderiv_comp (g := graphHeight σ c e ρ s)
      (hψ.of_le (WithTop.coe_le_coe.2 le_top))
      (hψ₀ ▸ (h.contDiffAt_graphHeight_at (s := s) (v := 0)
        (by simp [h.radius_pos s])).of_le (WithTop.coe_le_coe.2 le_top))
      (hψ₀ ▸ h.fderiv_graphHeight_zero s) a b
    rw [← hev.fderiv.fderiv_eq, hψ₀, hψd] at h2
    rw [graphHessian, ← h2]
    show fderiv ℝ (fderiv ℝ fun p ↦ F (p, ()) - c s (Fin.last (k + n))) p₀ a b = _
    rw [show fderiv ℝ (fun p ↦ F (p, ()) - c s (Fin.last (k + n))) =
      fun p ↦ fderiv ℝ (fun p ↦ F (p, ())) p from funext fun p ↦ fderiv_sub_const _]
    rfl
  have hvel : ∀ a, ((0 : Fin 0 → ℝ), fibreDeriv φ (p₀, ()) a) ∈
      verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s) := fun a ↦ by
    have hv : fibreDeriv φ (p₀, ()) a ∈ verticalCoords σ.M ((0 : Fin 0 → ℝ), φ (p₀, ()), s) :=
      (hc.verticalCoords_eq_range σ (q := (p₀, ())) hT hp₀) ▸ LinearMap.mem_range_self _ a
    rw [hφ] at hv
    obtain ⟨v, hv, hv'⟩ := hv
    exact (Prod.ext (Subsingleton.elim _ _) hv' :
      v = ((0 : Fin 0 → ℝ), fibreDeriv φ (p₀, ()) a)) ▸ hv
  have hA : Injective A := (injective_iff_map_eq_zero _).2 fun a ha ↦
    hc.injective_fibreDeriv (p₀, ()) hp₀ ((congrArg Prod.snd
      (h.transverse s _ (hvel a) ha)).trans (map_zero _).symm)
  refine ⟨fibreDeriv (fibreDeriv F) (p₀, ()), A, hc.mem_morseForms _,
    LinearMap.surjective_of_injective (f := A.toLinearMap) hA, hH, fun a ↦ ?_⟩
  by_cases hj : j ≤ n
  · refine ⟨fun hz i hi ↦ ?_, fun hz r hr ↦ ?_⟩
    · have hr : k + n ≤ (⟨k + n - j + i, by omega⟩ : Fin (k + n)).1 + j := by simp only; omega
      have := hz ⟨k + n - j + i, by omega⟩ (by rw [morseWeight_row hj hr]; norm_num)
      rw [show A a = leftInverse (e s) (fibreDeriv φ (p₀, ()) a) from rfl,
        h.frame_leftInverse_row hj hr] at this
      exact (hc.fibreDeriv_row hp₀ hj ⟨i, hi⟩ a).symm.trans this
    · have hr' : k + n ≤ (r : ℕ) + j := by
        by_contra hn
        rw [morseWeight_other hj hn] at hr
        linarith [show (0 : ℝ) ≤ 40 * ((n : ℝ) + 1) by positivity]
      show e s (leftInverse (e s) (fibreDeriv φ (p₀, ()) a)) r.castSucc = 0
      rw [h.frame_leftInverse_row hj hr']
      have hrow := hc.fibreDeriv_row hp₀ hj ⟨(r : ℕ) - (k + n - j), by omega⟩ a
      have hi : (⟨k + n - j + ((r : ℕ) - (k + n - j)), by omega⟩ : Fin (k + (n + 1))) =
          r.castSucc := Fin.ext (by simp; omega)
      rw [hi] at hrow
      exact hrow.trans (hz _ (by simp; omega))
  · have hz : RowsVanish j e s (A a) ↔ A a = 0 := by
      refine ⟨fun hz ↦ h.injective_frame s ?_, fun hz r _ ↦ by simp [hz]⟩
      refine funext fun i ↦ ?_
      rw [map_zero]
      induction i using Fin.lastCases with
      | last => exact h.frame_last s _
      | cast r => exact hz r (by rw [morseWeight_top hj]; norm_num)
    rw [hz, map_eq_zero_iff A hA]
    exact ⟨fun ha i _ ↦ congrFun ha i, fun ha ↦ funext fun i ↦ ha i (by omega)⟩

/-- **It is positive on the vectors with vanishing rows.** -/
theorem graphHessian_pos {s : ExtSimplex l} {z : Fin (n + 1) → ℝ} (hz : z ≠ 0)
    (hr : RowsVanish j e s z) : 0 < graphHessian σ c e ρ s 0 z z := by
  obtain ⟨Q, A, hQ, hA, hH, hR⟩ := h.exists_coordinates s
  obtain ⟨a, rfl⟩ := hA z
  rw [hH]
  exact hQ.2 a (fun ha ↦ hz (by rw [ha, map_zero])) ((hR a).1 hr)

/-- **It is negative on their complement.** -/
theorem graphHessian_neg {s : ExtSimplex l} {z : Fin (n + 1) → ℝ} (hz : z ≠ 0)
    (hr : ∀ y, RowsVanish j e s y → graphHessian σ c e ρ s 0 z y = 0) :
    graphHessian σ c e ρ s 0 z z < 0 := by
  obtain ⟨Q, A, hQ, hA, hH, hR⟩ := h.exists_coordinates s
  obtain ⟨a, rfl⟩ := hA z
  let q : Fin (n + 1) → ℝ := fun i ↦ if (i : ℕ) < j then 0 else a i
  have hq : ∀ i : Fin (n + 1), (i : ℕ) < j → q i = 0 := fun i hi ↦ if_pos hi
  have h0 : Q a q = 0 := hH a q ▸ hr (A q) ((hR q).2 hq)
  have hsymm : ∀ u w, Q u w = Q w u := fun u w ↦ by rw [← hH, ← hH, h.graphHessian_comm]
  have hneg : ∀ i : Fin (n + 1), j ≤ (i : ℕ) → (a - q) i = 0 := fun i hi ↦ by
    simp [q, hi.not_gt]
  have e1 : Q a a = Q (a - q) (a - q) - Q q q := by
    simp only [map_sub, sub_apply, hsymm q a, h0]
    ring
  rw [hH, e1]
  have ha : a ≠ 0 := fun ha ↦ hz (by rw [ha, map_zero])
  by_cases hq0 : q = 0
  · rw [hq0, sub_zero, map_zero, sub_zero]
    exact hQ.1 a ha fun i hi ↦ by simpa [hq0] using hneg i hi
  · have hp := hQ.2 q hq0 hq
    by_cases hd : a - q = 0
    · rw [hd, map_zero, zero_sub]
      linarith
    · linarith [hQ.1 _ hd hneg]

end IsSaddleChart

end TangleGeneral.Higher
