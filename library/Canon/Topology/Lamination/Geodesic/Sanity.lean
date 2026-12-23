/-
Tests of the geodesic laminations: geodesics of flat space, of hyperbolic space and of the round
sphere, laminations of three-space by lines, parabolas, half-circles, points and half-bent lines,
a great circle of the sphere, and the closed geodesic of a hyperbolic cylinder.
-/
import Canon.Lemmas.Riemannian.RoundPlane
import Canon.Lemmas.Topology.CoreCircleLamination
import Canon.Lemmas.Topology.LaminationOfHomeomorph
import Canon.Topology.Lamination.Geodesic

namespace Riemannian

open Bundle Set
open scoped Manifold ContDiff ENNReal

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- A geodesic has at least two points: the empty set and the one-point sets are not
geodesics. -/
theorem not_isGeodesic_of_subsingleton {S : Set M} (hS : S.Subsingleton) : ¬ IsGeodesic g S := by
  rintro ⟨γ, J, hJo, -, ⟨t, ht⟩, rfl, hγ⟩
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨ε, hε, h⟩ := hγ t ht
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.1 hJo t ht
  have hm : 0 < min ε δ := lt_min hε hδ
  have hs : t + min ε δ / 2 ∈ J := by
    refine hδJ ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hm)]
    exact (half_lt_self hm).trans_le (min_le_right _ _)
  have he := h t (t + min ε δ / 2) (by simpa using hε) (by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hm)]
    exact (half_lt_self hm).trans_le (min_le_left _ _))
  rw [hS (mem_image_of_mem γ ht) (mem_image_of_mem γ hs), Manifold.riemannianEDist_self,
    sub_add_cancel_left, abs_neg, abs_of_pos (half_pos hm)] at he
  exact (ENNReal.ofReal_pos.2 (half_pos hm)).ne he

/-- A curve defined on the whole line that preserves the Riemannian distance traces a
geodesic. -/
theorem isGeodesic_range {γ : ℝ → M}
    (h : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ s s' : ℝ, Manifold.riemannianEDist 𝓘(ℝ, E) (γ s) (γ s') = ENNReal.ofReal |s - s'|) :
    IsGeodesic g (range γ) :=
  ⟨γ, univ, isOpen_univ, ordConnected_univ, univ_nonempty, image_univ,
    fun _ _ ↦ ⟨1, one_pos, fun s s' _ _ ↦ h s s'⟩⟩

end General

section Flat

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- In an inner product space with its flat metric, a straight line run at unit speed over a
nonempty open interval of parameters is a geodesic: lines, open half-lines and open segments. -/
theorem isGeodesic_flatMetric_image (x : F) {v : F} (hv : ‖v‖ = 1) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : J.OrdConnected) (hJn : J.Nonempty) :
    IsGeodesic (flatMetric F) ((fun t : ℝ ↦ x + t • v) '' J) := by
  refine ⟨fun t ↦ x + t • v, J, hJo, hJc, hJn, rfl, fun t _ ↦ ⟨1, one_pos, fun s s' _ _ ↦ ?_⟩⟩
  refine (riemannianEDist_flatMetric _ _).trans ?_
  rw [edist_dist, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv, mul_one,
    Real.norm_eq_abs]

/-- A geodesic of the flat metric of an inner product space contains three distinct points of
which one lies on the segment between the other two. -/
theorem IsGeodesic.exists_sbtw {S : Set F} (h : IsGeodesic (flatMetric F) S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Sbtw ℝ a b c := by
  obtain ⟨γ, J, hJo, -, ⟨t, ht⟩, rfl, hγ⟩ := h
  obtain ⟨ε, hε, h⟩ := hγ t ht
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.1 hJo t ht
  have hm : 0 < min ε δ := lt_min hε hδ
  have hη0 : 0 < min ε δ / 2 := half_pos hm
  have hηε : min ε δ / 2 < ε := (half_lt_self hm).trans_le (min_le_left _ _)
  have hηδ : min ε δ / 2 < δ := (half_lt_self hm).trans_le (min_le_right _ _)
  have hmem : ∀ s : ℝ, |s - t| < δ → γ s ∈ γ '' J := fun s hs ↦
    mem_image_of_mem γ (hδJ (by rwa [Metric.mem_ball, Real.dist_eq]))
  refine ⟨γ (t - min ε δ / 2), hmem _ (by rwa [sub_sub_cancel_left, abs_neg, abs_of_pos hη0]),
    γ t, mem_image_of_mem γ ht, γ (t + min ε δ / 2),
    hmem _ (by rwa [add_sub_cancel_left, abs_of_pos hη0]), ?_⟩
  exact sbtw_of_edist_eq hη0 fun s s' hs hs' ↦
    (riemannianEDist_flatMetric (γ s) (γ s')).symm.trans
      (h s s' (hs.trans_lt hηε) (hs'.trans_lt hηε))

/-- The geodesics of the flat metric of an inner product space are the straight lines, the open
half-lines and the open segments. -/
theorem isGeodesic_flatMetric_iff {S : Set F} :
    IsGeodesic (flatMetric F) S ↔ ∃ (x v : F) (J : Set ℝ), ‖v‖ = 1 ∧ IsOpen J ∧
      J.OrdConnected ∧ J.Nonempty ∧ S = (fun t : ℝ ↦ x + t • v) '' J := by
  constructor
  · rintro ⟨γ, J, hJo, hJc, hJn, rfl, hγ⟩
    obtain ⟨x, v, hv, hxv⟩ := exists_eq_add_smul_of_edist_eq hJo hJc hJn fun t ht ↦ by
      obtain ⟨ε, hε, h⟩ := hγ t ht
      exact ⟨ε, hε, fun s s' hs hs' ↦
        (riemannianEDist_flatMetric (γ s) (γ s')).symm.trans (h s s' hs hs')⟩
    exact ⟨x, v, J, hv, hJo, hJc, hJn, image_congr hxv⟩
  · rintro ⟨x, v, J, hv, hJo, hJc, hJn, rfl⟩
    exact isGeodesic_flatMetric_image x hv hJo hJc hJn

/-- A geodesic of the flat metric of an inner product space is a convex set. -/
theorem IsGeodesic.convex {S : Set F} (h : IsGeodesic (flatMetric F) S) : Convex ℝ S := by
  obtain ⟨x, v, J, -, -, hJc, -, rfl⟩ := isGeodesic_flatMetric_iff.1 h
  have e : (fun t : ℝ ↦ x + t • v) = AffineMap.lineMap x (x + v) := by
    funext t
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, add_comm]
  rw [e]
  exact hJc.convex.affine_image _

/-- A parabola `x₁ = k x₀² + c₁`, `k ≠ 0`, of a plane `x₂ = c₂` is not a geodesic of flat
space. -/
theorem not_isGeodesic_flatMetric_parabola {k : ℝ} (hk : k ≠ 0) (c₁ c₂ : ℝ) :
    ¬ IsGeodesic (flatMetric E3) {x : E3 | x 1 - k * x 0 ^ 2 = c₁ ∧ x 2 = c₂} := by
  intro h
  obtain ⟨a, ha, b, hb, c, hc, hbtw⟩ := h.exists_sbtw
  exact not_sbtw_of_mem_parabola hk c₁ c₂ ha hb hc hbtw

/-- A point of `ℝ³` is not a geodesic of flat space. -/
theorem not_isGeodesic_flatMetric_singleton (x : E3) : ¬ IsGeodesic (flatMetric E3) {x} :=
  not_isGeodesic_of_subsingleton subsingleton_singleton

/-- The empty set is not a geodesic of flat space. -/
theorem not_isGeodesic_flatMetric_empty : ¬ IsGeodesic (flatMetric E3) ∅ :=
  not_isGeodesic_of_subsingleton subsingleton_empty

/-- A vertical line of `ℝ³` is a geodesic of flat space. -/
theorem isGeodesic_flatMetric_verticalLine (b₁ b₂ : ℝ) :
    IsGeodesic (flatMetric E3) (range (verticalLine b₁ b₂)) :=
  isGeodesic_range fun s s' ↦
    (riemannianEDist_flatMetric _ _).trans (edist_verticalLine b₁ b₂ s s')

/-- A vertical line of `ℝ³` with one point removed is not a geodesic of flat space: a geodesic is
traced over an interval of parameters. -/
theorem not_isGeodesic_flatMetric_verticalLine_image_compl (b₁ b₂ : ℝ) :
    ¬ IsGeodesic (flatMetric E3) (verticalLine b₁ b₂ '' {0}ᶜ) := by
  intro h
  have h1 : verticalLine b₁ b₂ 1 ∈ verticalLine b₁ b₂ '' {0}ᶜ := mem_image_of_mem _ (by simp)
  have h2 : verticalLine b₁ b₂ (-1) ∈ verticalLine b₁ b₂ '' {0}ᶜ := mem_image_of_mem _ (by simp)
  have hm := h.convex h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  obtain ⟨t, ht, he⟩ := hm
  have e0 := congrArg (fun z : E3 ↦ z 0) he
  simp only [verticalLine, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
    Matrix.cons_val_zero] at e0
  exact ht (by rw [mem_singleton_iff]; linarith)

end Flat

section Hyperbolic

/-- A vertical line is a geodesic of hyperbolic space `dr² + e^{2r} (dμ² + dλ²)`. -/
theorem isGeodesic_hyperbolicMetric_verticalLine (b₁ b₂ : ℝ) :
    IsGeodesic hyperbolicMetric (range (verticalLine b₁ b₂)) :=
  isGeodesic_range (riemannianEDist_hyperbolicMetric_verticalLine b₁ b₂)

/-- A half-circle `μ² + e^{-2r} = e^w` of a plane `λ = y` is a geodesic of hyperbolic space
`dr² + e^{2r} (dμ² + dλ²)`. -/
theorem isGeodesic_hyperbolicMetric_halfCircle (w y : ℝ) :
    IsGeodesic hyperbolicMetric (range (halfCircle w y)) :=
  isGeodesic_range (riemannianEDist_hyperbolicMetric_halfCircle w y)

/-- A half-circle `μ² + e^{-2r} = e^w` of a plane `λ = y` is not a geodesic of flat space: the two
metrics of `ℝ³` have different geodesics. -/
theorem not_isGeodesic_flatMetric_halfCircle (w y : ℝ) :
    ¬ IsGeodesic (flatMetric E3)
      {x : E3 | x 1 ^ 2 + Real.exp (-2 * x 0) = Real.exp w ∧ x 2 = y} := by
  intro h
  obtain ⟨a, ha, b, hb, c, hc, hbtw⟩ := h.exists_sbtw
  exact not_sbtw_of_mem_halfCircle w y ha hb hc hbtw

/-- A point of `ℝ³` is not a geodesic of hyperbolic space. -/
theorem not_isGeodesic_hyperbolicMetric_singleton (x : E3) : ¬ IsGeodesic hyperbolicMetric {x} :=
  not_isGeodesic_of_subsingleton subsingleton_singleton

end Hyperbolic

section Round

open scoped Real

/-- The axis `y = 0` of the plane is a geodesic of the metric `4 (dx² + dy²) / (1 + x² + y²)²`,
the round sphere without a point in stereographic coordinates: it is a great circle through the
missing point, traced at unit speed by `equator` over the parameters between `-π` and `π`. -/
theorem isGeodesic_roundMetric_axis : IsGeodesic roundMetric {p : E2 | p 1 = 0} := by
  have hp := Real.pi_pos
  refine ⟨equator, Ioo (-π) π, isOpen_Ioo, ordConnected_Ioo, ⟨0, by simpa using hp⟩,
    image_equator, fun t ht ↦ ?_⟩
  have hε : 0 < min (π / 3) (π - |t|) := lt_min (by positivity) (sub_pos.2 (abs_lt.2 ht))
  refine ⟨min (π / 3) (π - |t|), hε, fun s s' hs hs' ↦ ?_⟩
  have key : ∀ r : ℝ, |r - t| < min (π / 3) (π - |t|) → r ∈ Ioo (-π) π := by
    intro r hr
    have h1 : |r - t| < π - |t| := hr.trans_le (min_le_right _ _)
    have h2 : |r| ≤ |r - t| + |t| := by simpa using abs_add_le (r - t) t
    exact abs_lt.1 (by linarith)
  refine riemannianEDist_roundMetric_equator (key s hs) (key s' hs') ?_
  have h1 : |s - t| < π / 3 := hs.trans_le (min_le_left _ _)
  have h2 : |s' - t| < π / 3 := hs'.trans_le (min_le_left _ _)
  have h3 : |s - s'| ≤ |s - t| + |s' - t| := by
    rw [show s - s' = s - t - (s' - t) by ring]
    exact abs_sub _ _
  linarith

end Round

end Riemannian

namespace Lamination

open Riemannian Bundle Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {p k : ℕ} (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))

/-- A lamination given by one global chart is geodesic exactly when the slices of the chart over
the points of its transversal set are geodesics. -/
theorem isGeodesic_ofHomeomorph_iff (h : M ≃ₜ (Fin p → ℝ) × (Fin k → ℝ)) (B : Set (Fin k → ℝ))
    (hB : IsClosed B) :
    (ofHomeomorph h B hB).IsGeodesic g ↔ ∀ b ∈ B, Riemannian.IsGeodesic g {x | (h x).2 = b} := by
  constructor
  · intro hL b hb
    exact hL _ ((mem_leaves_ofHomeomorph h B hB _).2 ⟨b, hb, rfl⟩)
  · intro hL ℓ hℓ
    obtain ⟨b, hb, rfl⟩ := (mem_leaves_ofHomeomorph h B hB ℓ).1 hℓ
    exact hL b hb

/-- The lamination without leaves is a geodesic lamination. -/
theorem isGeodesic_ofHomeomorph_empty (h : M ≃ₜ (Fin p → ℝ) × (Fin k → ℝ)) :
    (ofHomeomorph h ∅ isClosed_empty).IsGeodesic g :=
  (isGeodesic_ofHomeomorph_iff g h ∅ isClosed_empty).2 fun _ hb ↦ absurd hb (notMem_empty _)

/-- The support of a geodesic lamination is a union of geodesics: through each of its points
passes a geodesic that lies in the support. -/
theorem IsGeodesic.exists_isGeodesic_of_mem_support {L : Lamination M p k} (hL : L.IsGeodesic g)
    {x : M} (hx : x ∈ L.support) :
    ∃ S : Set M, x ∈ S ∧ S ⊆ L.support ∧ Riemannian.IsGeodesic g S := by
  obtain ⟨ℓ, hℓ, hxℓ⟩ := exists_mem_leaves_of_mem_support L hx
  exact ⟨ℓ, hxℓ, subset_support_of_mem_leaves L hℓ, hL ℓ hℓ⟩

/-- A lamination one of whose leaves is a point is not a geodesic lamination. -/
theorem not_isGeodesic_of_singleton_mem_leaves {L : Lamination M p k} {x : M}
    (hx : {x} ∈ L.leaves) : ¬ L.IsGeodesic g :=
  fun hL ↦ not_isGeodesic_of_subsingleton subsingleton_singleton (hL _ hx)

/-- A lamination by points is not a geodesic lamination, if it has a leaf: with no leaf
coordinate, each slice of a global chart is a point, and a point is not a geodesic. -/
theorem not_isGeodesic_ofHomeomorph_zero (h : M ≃ₜ (Fin 0 → ℝ) × (Fin k → ℝ))
    {B : Set (Fin k → ℝ)} (hB : IsClosed B) (hne : B.Nonempty) :
    ¬ (ofHomeomorph h B hB).IsGeodesic g := by
  obtain ⟨b, hb⟩ := hne
  intro hL
  refine not_isGeodesic_of_subsingleton (fun x hx y hy ↦ ?_)
    ((isGeodesic_ofHomeomorph_iff g h B hB).1 hL b hb)
  exact h.injective (Prod.ext (Subsingleton.elim _ _) (hx.trans hy.symm))

end General

section Space

/-- The leaves of the lamination of `ℝ³` by vertical lines are the vertical lines over the points
of its transversal set. -/
theorem mem_leaves_ofHomeomorph_splitHomeo (B : Set (Fin 2 → ℝ)) (hB : IsClosed B) (ℓ : Set E3) :
    ℓ ∈ (ofHomeomorph splitHomeo B hB).leaves ↔
      ∃ b ∈ B, ℓ = range (verticalLine (b 0) (b 1)) := by
  rw [mem_leaves_ofHomeomorph]
  simp only [setOf_splitHomeo_snd_eq]

/-- The leaves of the lamination of `ℝ³` by half-circles are the half-circles
`μ² + e^{-2r} = e^w` of the planes `λ = y`, for `(w, y)` in its transversal set. -/
theorem mem_leaves_ofHomeomorph_polarHomeo (B : Set (Fin 2 → ℝ)) (hB : IsClosed B) (ℓ : Set E3) :
    ℓ ∈ (ofHomeomorph polarHomeo B hB).leaves ↔ ∃ b ∈ B,
      ℓ = {x : E3 | x 1 ^ 2 + Real.exp (-2 * x 0) = Real.exp (b 0) ∧ x 2 = b 1} := by
  rw [mem_leaves_ofHomeomorph]
  simp only [setOf_polarHomeo_snd_eq]

/-- The vertical lines over a closed subset of the plane form a geodesic lamination of hyperbolic
space `dr² + e^{2r} (dμ² + dλ²)`: each leaf is a geodesic ending at the point at infinity. -/
theorem isGeodesic_hyperbolicMetric_splitHomeo (B : Set (Fin 2 → ℝ)) (hB : IsClosed B) :
    (ofHomeomorph splitHomeo B hB).IsGeodesic hyperbolicMetric := by
  refine (isGeodesic_ofHomeomorph_iff _ _ B hB).2 fun b _ ↦ ?_
  rw [setOf_splitHomeo_snd_eq]
  exact isGeodesic_hyperbolicMetric_verticalLine (b 0) (b 1)

/-- The vertical lines over a closed subset of the plane form a geodesic lamination of flat
space. -/
theorem isGeodesic_flatMetric_splitHomeo (B : Set (Fin 2 → ℝ)) (hB : IsClosed B) :
    (ofHomeomorph splitHomeo B hB).IsGeodesic (flatMetric E3) := by
  refine (isGeodesic_ofHomeomorph_iff _ _ B hB).2 fun b _ ↦ ?_
  rw [setOf_splitHomeo_snd_eq]
  exact isGeodesic_flatMetric_verticalLine (b 0) (b 1)

/-- The half-circles `μ² + e^{-2r} = e^w` of the planes `λ = y`, for `(w, y)` in a closed subset of
the plane, form a geodesic lamination of hyperbolic space `dr² + e^{2r} (dμ² + dλ²)`. -/
theorem isGeodesic_hyperbolicMetric_polarHomeo (B : Set (Fin 2 → ℝ)) (hB : IsClosed B) :
    (ofHomeomorph polarHomeo B hB).IsGeodesic hyperbolicMetric := by
  refine (isGeodesic_ofHomeomorph_iff _ _ B hB).2 fun b _ ↦ ?_
  rw [setOf_polarHomeo_snd_eq_range]
  exact isGeodesic_hyperbolicMetric_halfCircle (b 0) (b 1)

/-- The lamination of `ℝ³` by half-circles is not a geodesic lamination of flat space, if it has
a leaf: a lamination can be geodesic for one Riemannian metric and not for another. -/
theorem not_isGeodesic_flatMetric_polarHomeo {B : Set (Fin 2 → ℝ)} (hB : IsClosed B)
    (hne : B.Nonempty) : ¬ (ofHomeomorph polarHomeo B hB).IsGeodesic (flatMetric E3) := by
  obtain ⟨b, hb⟩ := hne
  intro hL
  have h := (isGeodesic_ofHomeomorph_iff _ _ B hB).1 hL b hb
  rw [setOf_polarHomeo_snd_eq] at h
  exact not_isGeodesic_flatMetric_halfCircle (b 0) (b 1) h

/-- The lamination of `ℝ³` by the parabolas `x₁ = y x₀² + c` of the planes `x₂ = y`, for `(c, y)`
in a closed subset `B` of the plane, is a geodesic lamination of flat space exactly when `B` lies
in the line `y = 0`, where the parabolas are straight lines: every leaf has to be a geodesic. -/
theorem isGeodesic_flatMetric_bendHomeo_iff (B : Set (Fin 2 → ℝ)) (hB : IsClosed B) :
    (ofHomeomorph (bendHomeo.trans splitHomeo) B hB).IsGeodesic (flatMetric E3) ↔
      ∀ b ∈ B, b 1 = 0 := by
  rw [isGeodesic_ofHomeomorph_iff]
  constructor
  · intro hL b hb
    by_contra hne
    have h := hL b hb
    rw [setOf_bendHomeo_trans_splitHomeo_snd_eq] at h
    exact not_isGeodesic_flatMetric_parabola hne (b 0) (b 1) h
  · intro h0 b hb
    rw [setOf_bendHomeo_trans_splitHomeo_snd_eq, h0 b hb]
    have e : {x : E3 | x 1 - 0 * x 0 ^ 2 = b 0 ∧ x 2 = 0} = range (verticalLine (b 0) 0) := by
      rw [range_verticalLine]
      ext x
      simp
    rw [e]
    exact isGeodesic_flatMetric_verticalLine (b 0) 0

/-- The lamination of hyperbolic space without leaves is a geodesic lamination. -/
theorem isGeodesic_hyperbolicMetric_splitHomeo_empty :
    (ofHomeomorph splitHomeo ∅ isClosed_empty).IsGeodesic hyperbolicMetric :=
  isGeodesic_ofHomeomorph_empty _ _

/-- The lamination of `ℝ³` by the points of a nonempty closed set is not a geodesic lamination of
flat space. -/
theorem not_isGeodesic_flatMetric_pointHomeo {B : Set (Fin 3 → ℝ)} (hB : IsClosed B)
    (hne : B.Nonempty) : ¬ (ofHomeomorph pointHomeo B hB).IsGeodesic (flatMetric E3) :=
  not_isGeodesic_ofHomeomorph_zero _ _ hB hne

/-- The lamination of `ℝ³` by the points of a nonempty closed set is not a geodesic lamination of
hyperbolic space. -/
theorem not_isGeodesic_hyperbolicMetric_pointHomeo {B : Set (Fin 3 → ℝ)} (hB : IsClosed B)
    (hne : B.Nonempty) : ¬ (ofHomeomorph pointHomeo B hB).IsGeodesic hyperbolicMetric :=
  not_isGeodesic_ofHomeomorph_zero _ _ hB hne

/-- The lamination of `ℝ³` by the curves `x₁ = y max(x₀, 0)² + c` of the planes `x₂ = y`, for
`(c, y)` in a closed subset `B` of the plane, is a geodesic lamination of flat space exactly when
`B` lies in the line `y = 0`. For `y ≠ 0` the curve is straight for `x₀ ≤ 0` and bends for
`x₀ ≥ 0`: a leaf that is straight along a part of it only is not a geodesic. -/
theorem isGeodesic_flatMetric_halfBendHomeo_iff (B : Set (Fin 2 → ℝ)) (hB : IsClosed B) :
    (ofHomeomorph (halfBendHomeo.trans splitHomeo) B hB).IsGeodesic (flatMetric E3) ↔
      ∀ b ∈ B, b 1 = 0 := by
  rw [isGeodesic_ofHomeomorph_iff]
  constructor
  · intro hL b hb
    have h := (hL b hb).convex
    rw [setOf_halfBendHomeo_trans_splitHomeo_snd_eq_range] at h
    have hm := h (mem_range_self (-1)) (mem_range_self 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    obtain ⟨t, ht⟩ := hm
    have e0 := congrArg (fun z : E3 ↦ z 0) ht
    have e1 := congrArg (fun z : E3 ↦ z 1) ht
    simp only [halfBentLine, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    have ht0 : t = 0 := by linarith
    rw [ht0] at e1
    norm_num at e1
    linarith
  · intro h0 b hb
    rw [setOf_halfBendHomeo_trans_splitHomeo_snd_eq, h0 b hb]
    have e : {x : E3 | x 1 - 0 * max (x 0) 0 ^ 2 = b 0 ∧ x 2 = 0} =
        range (verticalLine (b 0) 0) := by
      rw [range_verticalLine]
      ext x
      simp
    rw [e]
    exact isGeodesic_flatMetric_verticalLine (b 0) 0

end Space

section Sphere

/-- The lamination of the plane whose only leaf is the axis `y = 0` is a geodesic lamination of
the round sphere without a point, `4 (dx² + dy²) / (1 + x² + y²)²`: the leaf is a great circle.
Yet no curve traces this leaf preserving the distances between all its parameters, because two
points of a great circle far apart along it are joined by a shorter path on the other side of the
sphere. A leaf of a geodesic lamination preserves distances near each parameter, and need not be
an isometric copy of an interval. -/
theorem isGeodesic_roundMetric_planeHomeo :
    (ofHomeomorph planeHomeo {0} isClosed_singleton).IsGeodesic roundMetric ∧
      ∃ ℓ ∈ (ofHomeomorph planeHomeo {0} isClosed_singleton).leaves,
        ∀ (γ : ℝ → E2) (J : Set ℝ), γ '' J = ℓ →
          letI : RiemannianBundle (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
            ⟨roundMetric.toRiemannianMetric⟩
          ∃ s ∈ J, ∃ s' ∈ J,
            Manifold.riemannianEDist 𝓘(ℝ, E2) (γ s) (γ s') ≠ ENNReal.ofReal |s - s'| := by
  constructor
  · refine (isGeodesic_ofHomeomorph_iff _ _ _ isClosed_singleton).2 fun b hb ↦ ?_
    rw [setOf_planeHomeo_snd_eq, show b = 0 from hb]
    exact isGeodesic_roundMetric_axis
  · refine ⟨_, (mem_leaves_ofHomeomorph planeHomeo {0} isClosed_singleton _).2 ⟨0, rfl, rfl⟩,
      fun γ J hγ ↦ ?_⟩
    rw [setOf_planeHomeo_snd_eq] at hγ
    exact exists_riemannianEDist_roundMetric_ne hγ

end Sphere

section Cylinder

/-- The circle `r = 1` of the punctured plane with the metric `dρ² + cosh² ρ dθ²`, `ρ = log r`
(`Riemannian.cylinderForm_polar`), the hyperbolic cylinder, is the only leaf of a lamination with
two charts, and this is a geodesic lamination: the leaf is a closed geodesic, traced periodically
by a curve defined for all time. -/
theorem isGeodesic_cylinderMetric_coreLamination :
    coreLamination.IsGeodesic cylinderMetric ∧ coreLamination.leaves = {range core} ∧
      IsCompact (range core) := by
  refine ⟨fun ℓ hℓ ↦ ?_, leaves_coreLamination, ?_⟩
  · rw [leaves_coreLamination] at hℓ
    obtain rfl := hℓ
    refine ⟨core, univ, isOpen_univ, ordConnected_univ, univ_nonempty, image_univ,
      fun t _ ↦ ⟨Real.pi / 3, by positivity, fun s s' hs hs' ↦ riemannianEDist_core ?_⟩⟩
    rw [show s - s' = s - t - (s' - t) by ring]
    exact (abs_sub _ _).trans (by linarith)
  · have h : range core = core '' Icc 0 (2 * Real.pi) := by
      refine subset_antisymm ?_ (image_subset_range _ _)
      rintro - ⟨a, rfl⟩
      refine ⟨toIcoMod Real.two_pi_pos 0 a, ⟨(toIcoMod_mem_Ico Real.two_pi_pos 0 a).1,
        by linarith [(toIcoMod_mem_Ico Real.two_pi_pos 0 a).2]⟩, Subtype.ext ?_⟩
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      generalize toIcoDiv Real.two_pi_pos 0 a = n
      simp [core]
    rw [h]
    exact isCompact_Icc.image contMDiff_core.continuous

end Cylinder

end Lamination
