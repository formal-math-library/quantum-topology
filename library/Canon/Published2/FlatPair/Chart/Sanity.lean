/-
Tests for flat charts of a subset.
-/
import Canon.Lemmas.FlatPair.Slice
import Canon.Published2.FlatPair.Chart
import Canon.Published2.LocallyFlat.Bicollared
import Canon.TopManifold.Submanifold.Sanity
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Topology.LocallyClosed

/-!
# Tests for flat charts of a subset

* Polar coordinates `(r - 1, θ)` are a flat chart of the unit circle, and `(r, θ)` are not.  The
  graph of a continuous function has a flat chart, and so has the unit circle of a plane in 3-space,
  a subset of codimension two, at each of its points.
* For `V = ℝᶜ` and `H = ℝᵏ` the flat charts are the submanifold charts of type (α) of
  `TopManifold`, and for a half-space `H` of `ℝᵏ` they are those of type (β).  So the closed subsets
  with a flat chart at each of their points are the proper submanifolds.
* At a point with a chart of type (γ) there is no flat chart.  So a closed disc in `ℝ⁴` is a
  submanifold that has no flat chart at the points of its boundary circle.
* A curve has at most two branches at a point with a flat chart, so two crossing lines in the plane
  have none at the crossing.
* In a flat chart the subset is closed, and it has no interior point if its codimension is positive.
  A subset of codimension one with flat charts at its points is locally bicollared.
-/

namespace Published2.FlatPairChartSanity

open Set Topology FlatPair

variable {X : Type*} [TopologicalSpace X] {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {D : Set X}

/-- Polar coordinates `(r - 1, θ)` form a flat chart of the plane and its unit circle. -/
theorem isFlatChart_polar : IsFlatChart {z : ℂ | ‖z‖ = 1}
    (Complex.polarCoord.transHomeomorph ((Homeomorph.subRight 1).prodCongr (.refl ℝ))) :=
  fun z _ => by simp [Complex.polarCoord_apply, sub_eq_zero]

/-- Polar coordinates `(r, θ)` are no flat chart of the unit circle: it has to lie at zero. -/
theorem not_isFlatChart_polarCoord :
    ¬ IsFlatChart {z : ℂ | ‖z‖ = 1} Complex.polarCoord := fun h => by
  have h1 := (h (x := 1) (by simp [Complex.polarCoord_source])).2 (by simp)
  simp [Complex.polarCoord_apply] at h1

/-- A flat chart can be cut down to any open subset, so flat charts are arbitrarily small. -/
theorem isFlatChart_restr {e : OpenPartialHomeomorph X (V × H)} (he : IsFlatChart D e) {s : Set X}
    (hs : IsOpen s) : IsFlatChart D (e.restrOpen s hs) := fun _ hx => he hx.1

/-- The graph of a continuous function has a flat chart that is defined everywhere, even if it has
corners. -/
theorem exists_isFlatChart_graph {f : H → V} (hf : Continuous f) :
    ∃ e : V × H ≃ₜ V × H, IsFlatChart {p : V × H | p.1 = f p.2} e.toOpenPartialHomeomorph := by
  let e : V × H ≃ₜ V × H :=
    { toFun := fun p => (p.1 - f p.2, p.2)
      invFun := fun p => (p.1 + f p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact ⟨e, fun y _ => by simp [e, sub_eq_zero]⟩

/-- The unit circle of a plane in 3-space has a flat chart of codimension two at each of its
points. -/
theorem exists_isFlatChart_circle {x : ℂ × ℝ} (hx : ‖x.1‖ = 1 ∧ x.2 = 0) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ),
      x ∈ e.source ∧ IsFlatChart {p : ℂ × ℝ | ‖p.1‖ = 1 ∧ p.2 = 0} e := by
  obtain ⟨u, t⟩ := x
  have hu : ‖u‖ = 1 := hx.1
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  let a : ℂ × ℝ ≃ₜ ℂ × ℝ := (Homeomorph.mulLeft₀ u⁻¹ (inv_ne_zero hu0)).prodCongr (.refl ℝ)
  let b : (ℝ × ℝ) × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun q => (⟨q.1.1 - 1, q.2⟩, q.1.2)
      invFun := fun p => ((p.1.re + 1, p.2), p.1.im)
      left_inv := fun q => by simp
      right_inv := fun p => by simp
      continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_fst.fst.sub continuous_const).prodMk continuous_snd)).prodMk
          continuous_fst.snd }
  refine ⟨a.transOpenPartialHomeomorph
    ((Complex.polarCoord.prod (.refl ℝ)).trans b.toOpenPartialHomeomorph), ?_, ?_⟩
  · simp [a, Complex.polarCoord_source, inv_mul_cancel₀ hu0]
  · rintro ⟨z, s⟩ hz
    have hb : ∀ q, b q = (⟨q.1.1 - 1, q.2⟩, q.1.2) := fun _ => rfl
    simp [a, hb, Complex.polarCoord_apply, Complex.ext_iff, hu, sub_eq_zero]

/-- The coordinates of `ℝᵏ⁺ᶜ`, the last `c` of them first. -/
theorem exists_coordinates (c k : ℕ) :
    ∃ a : EuclideanSpace ℝ (Fin (k + c)) ≃ₜ EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin k),
      (∀ y, y ∈ TopManifold.coordPlane (k + c) k ↔ (a y).1 = 0) ∧
        ∀ y i, (a y).2 i = y (Fin.castAdd c i) := by
  let a : EuclideanSpace ℝ (Fin (k + c)) ≃ₜ EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin k) :=
    EuclideanSpace.finAddEquivProd.toHomeomorph.trans (.prodComm _ _)
  refine ⟨a, fun y => ⟨fun h => ?_, fun h i hi => ?_⟩, fun y i => by simp [a]⟩
  · ext j
    simpa [a] using h (Fin.natAdd k j) (by simp)
  · obtain ⟨j, rfl⟩ : ∃ j, i = Fin.natAdd k j := ⟨⟨i - k, by omega⟩, Fin.ext (by simp; omega)⟩
    simpa [a] using congrArg (· j) h

/-- For `V = ℝᶜ` and `H = ℝᵏ` there is a flat chart at a point exactly if there is a submanifold
chart of type (α). -/
theorem exists_isFlatChart_iff_hasFlatChartAt {c k : ℕ} {x : X} :
    (∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin k)),
      x ∈ e.source ∧ IsFlatChart D e) ↔ TopManifold.HasFlatChartAt (k + c) k D x := by
  obtain ⟨a, ha, -⟩ := exists_coordinates c k
  refine ⟨fun ⟨e, hx, he⟩ => ⟨e.transHomeomorph a.symm, hx, OpenPartialHomeomorph.IsImage.image_eq
    fun y hy => ?_⟩, fun ⟨e, hx, he⟩ => ⟨e.transHomeomorph a, hx, fun y hy => ?_⟩⟩
  · rw [ha]
    simpa using he hy
  · rw [← OpenPartialHomeomorph.IsImage.of_image_eq he hy, ha]
    simp

/-- For `V = ℝᶜ` and a half-space `H` of `ℝᵏ` there is a flat chart that sends a point to the
boundary exactly if there is a submanifold chart of type (β). -/
theorem exists_isFlatChart_iff_hasBoundaryChartAt {c k : ℕ} [NeZero k] {x : X} :
    (∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin c) × EuclideanHalfSpace k),
      x ∈ e.source ∧ (e x).2.1 0 = 0 ∧ IsFlatChart D e) ↔
        TopManifold.HasBoundaryChartAt (k + c) k D x := by
  obtain ⟨a, ha, ha'⟩ := exists_coordinates c k
  have h0 : ∀ y, (a y).2 0 = y 0 := fun y => ha' y 0
  let b : EuclideanHalfSpace (k + c) ≃ₜ EuclideanSpace ℝ (Fin c) × EuclideanHalfSpace k :=
    { toFun := fun y => ((a y.1).1, ⟨(a y.1).2, (h0 y.1).symm ▸ y.2⟩)
      invFun := fun p => ⟨a.symm (p.1, p.2.1), by rw [← h0]; simpa using p.2.2⟩
      left_inv := fun y => by simp
      right_inv := fun p => by simp }
  have hb : ∀ y, (b y).1 = (a y.1).1 ∧ (b y).2.1 0 = y.1 0 := fun y => ⟨rfl, h0 y.1⟩
  refine ⟨fun ⟨e, hx, hx0, he⟩ => ⟨NeZero.pos k, e.transHomeomorph b.symm, hx, ?_,
    OpenPartialHomeomorph.IsImage.image_eq fun y hy => ?_⟩,
    fun ⟨_, e, hx, hx0, he⟩ => ⟨e.transHomeomorph b, hx, (hb _).2.trans hx0, fun y hy => ?_⟩⟩
  · simpa [← (hb _).2] using hx0
  · simpa [ha, ← (hb _).1] using he hy
  · rw [← OpenPartialHomeomorph.IsImage.of_image_eq he hy]
    simp [ha, hb]

/-- The closed subsets with a flat chart at each point, into `ℝᶜ × ℝᵏ` or to the boundary of the
product with a half-space, are the proper submanifolds. -/
theorem isProperSubmanifold_iff {c k : ℕ} [NeZero k] : TopManifold.IsProperSubmanifold (k + c) k D ↔
    IsClosed D ∧ ∀ x ∈ D,
      (∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin k)),
        x ∈ e.source ∧ IsFlatChart D e) ∨
      ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin c) × EuclideanHalfSpace k),
        x ∈ e.source ∧ (e x).2.1 0 = 0 ∧ IsFlatChart D e := by
  simp_rw [exists_isFlatChart_iff_hasFlatChartAt, exists_isFlatChart_iff_hasBoundaryChartAt]
  exact and_iff_right (Nat.le_add_right k c)

/-- At a point with a submanifold chart of type (γ), a boundary point of `D` in the interior of `X`,
there is no flat chart, whatever `V` and `H` are. -/
theorem notMem_source {n k : ℕ} [NeZero n] {x : X} (hx : x ∈ D)
    (h : TopManifold.HasInteriorBoundaryChartAt n k D x) {e : OpenPartialHomeomorph X (V × H)}
    (he : IsFlatChart D e) : x ∉ e.source :=
  notMem_source_of_hasInteriorBoundaryChartAt hx h he

/-- A closed disc in `ℝ⁴` is a submanifold, but it has no flat chart at the points of its boundary
circle. -/
theorem notMem_source_disc {x : EuclideanSpace ℝ (Fin 4)} (h1 : ‖x‖ = 1)
    (hx : x ∈ TopManifold.coordPlane 4 2)
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (V × H)}
    (he : IsFlatChart {x | ‖x‖ ≤ 1 ∧ x ∈ TopManifold.coordPlane 4 2} e) : x ∉ e.source :=
  notMem_source (D := {x | ‖x‖ ≤ 1 ∧ x ∈ TopManifold.coordPlane 4 2}) ⟨h1.le, hx⟩
    (TopManifold.closedDisc_hasInteriorBoundaryChartAt x h1) he

/-- A curve has at most two branches at a point `x` with a flat chart: near `x`, the curve without
`x` is covered by two connected subsets of it. -/
theorem exists_two_branches {e : OpenPartialHomeomorph X (V × ℝ)} (he : IsFlatChart D e) {x : X}
    (hxe : x ∈ e.source) (hx : x ∈ D) :
    ∃ U A B : Set X, IsOpen U ∧ x ∈ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      A ⊆ D \ {x} ∧ B ⊆ D \ {x} ∧ U ∩ (D \ {x}) ⊆ A ∪ B := by
  have hx1 : (e x).1 = 0 := ((he hxe).2 hx).1
  obtain ⟨ε, hε, hJ⟩ : ∃ ε > 0, Metric.ball (e x).2 ε ⊆ Prod.mk 0 ⁻¹' e.target :=
    Metric.isOpen_iff.1 (e.open_target.preimage (by fun_prop)) _ (by
      rw [mem_preimage, ← hx1]; exact e.map_source hxe)
  rw [Real.ball_eq_Ioo] at hJ
  have hc : ContinuousOn (fun s : ℝ => e.symm (0, s)) (Ioo ((e x).2 - ε) ((e x).2 + ε)) :=
    e.continuousOn_symm.comp (by fun_prop) hJ
  have hD : ∀ s ∈ Ioo ((e x).2 - ε) ((e x).2 + ε), s ≠ (e x).2 → e.symm (0, s) ∈ D \ {x} := by
    refine fun s hs hne => ⟨(he.symm_apply_mem_iff (hJ hs)).2 (by simp), fun h => hne ?_⟩
    simpa [e.right_inv (hJ hs)] using congrArg (fun y => (e y).2) h
  refine ⟨e.source ∩ e ⁻¹' (univ ×ˢ Ioo ((e x).2 - ε) ((e x).2 + ε)),
    (fun s => e.symm (0, s)) '' Ioo (e x).2 ((e x).2 + ε),
    (fun s => e.symm (0, s)) '' Ioo ((e x).2 - ε) (e x).2,
    e.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo), ⟨hxe, by simpa using hε⟩,
    isPreconnected_Ioo.image _ (hc.mono (Ioo_subset_Ioo_left (by linarith))),
    isPreconnected_Ioo.image _ (hc.mono (Ioo_subset_Ioo_right (by linarith))), ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hD s (Ioo_subset_Ioo_left (by linarith) hs) hs.1.ne'
  · rintro _ ⟨s, hs, rfl⟩
    exact hD s (Ioo_subset_Ioo_right (by linarith) hs) hs.2.ne
  · rintro y ⟨⟨hye, -, hy⟩, hyD, hyx⟩
    have hy1 : (0, (e y).2) = e y := Prod.ext ((he hye).2 hyD).1.symm rfl
    have hy2 : e.symm (0, (e y).2) = y := by rw [hy1, e.left_inv hye]
    rcases lt_trichotomy (e y).2 (e x).2 with hlt | heq | hgt
    · exact Or.inr ⟨_, ⟨hy.1, hlt⟩, hy2⟩
    · refine absurd ?_ hyx
      exact e.injOn hye hxe (Prod.ext (by rw [hx1, ← hy1]) heq)
    · exact Or.inl ⟨_, ⟨hgt, hy.2⟩, hy2⟩

/-- Two crossing lines in the plane have no flat chart at the crossing, where four branches meet. -/
theorem notMem_source_cross {e : OpenPartialHomeomorph (ℝ × ℝ) (V × ℝ)}
    (he : IsFlatChart {p : ℝ × ℝ | p.1 * p.2 = 0} e) : 0 ∉ e.source := by
  intro h
  obtain ⟨U, A, B, hU, h0, hA, hB, hAD, hBD, hUAB⟩ := exists_two_branches he h (by simp)
  have key : ∀ C : Set (ℝ × ℝ), IsPreconnected C → C ⊆ {p | p.1 * p.2 = 0} \ {0} →
      ∀ f : ℝ × ℝ → ℝ, Continuous f → (∀ p, p.1 * p.2 = 0 → f p = 0 → p = 0) →
      ∀ p ∈ C, ∀ q ∈ C, 0 < f p → 0 ≤ f q := by
    intro C hC hCD f hf hf0 p hp q hq hfp
    by_contra! hfq
    obtain ⟨r, hr, hr0⟩ := hC.intermediate_value hq hp hf.continuousOn ⟨hfq.le, hfp.le⟩
    exact (hCD hr).2 (hf0 r (hCD hr).1 hr0)
  obtain ⟨t, ⟨ha, hb, hc⟩, ht⟩ :
      ∃ t : ℝ, ((t, (0 : ℝ)) ∈ U ∧ ((0 : ℝ), t) ∈ U ∧ (-t, (0 : ℝ)) ∈ U) ∧ 0 < t := by
    have hn : U ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := hU.mem_nhds h0
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, (t, (0 : ℝ)) ∈ U := nhdsWithin_le_nhds
      (ContinuousAt.eventually_mem (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop) hn)
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ((0 : ℝ), t) ∈ U := nhdsWithin_le_nhds
      (ContinuousAt.eventually_mem (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) hn)
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, (-t, (0 : ℝ)) ∈ U := nhdsWithin_le_nhds
      (ContinuousAt.eventually_mem (f := fun t : ℝ => (-t, (0 : ℝ))) (by fun_prop) (by simpa))
    exact ((h1.and (h2.and h3)).and self_mem_nhdsWithin).exists
  have hno : ∀ C : Set (ℝ × ℝ), IsPreconnected C → C ⊆ {p | p.1 * p.2 = 0} \ {0} →
      ¬ (((t, 0) ∈ C ∧ (0, t) ∈ C) ∨ ((t, 0) ∈ C ∧ (-t, 0) ∈ C) ∨ ((0, t) ∈ C ∧ (-t, 0) ∈ C)) := by
    intro C hC hCD
    have h1 := key C hC hCD (fun p => p.1 - p.2) (by fun_prop) (by
      rintro ⟨x, y⟩ hxy hz; simp at hxy hz ⊢; grind)
    have h2 := key C hC hCD (fun p => p.1 + p.2) (by fun_prop) (by
      rintro ⟨x, y⟩ hxy hz; simp at hxy hz ⊢; grind)
    rintro (⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩)
    · have := h1 _ hp _ hq (by simpa); simp at this; linarith
    · have := h1 _ hp _ hq (by simpa); simp at this; linarith
    · have := h2 _ hp _ hq (by simpa); simp at this; linarith
  have hA' := hno A hA hAD
  have hB' := hno B hB hBD
  have ha' := hUAB ⟨ha, by simp [ht.ne']⟩
  have hb' := hUAB ⟨hb, by simp [ht.ne']⟩
  have hc' := hUAB ⟨hc, by simp [ht.ne']⟩
  simp only [mem_union] at ha' hb' hc'
  tauto

/-- In a flat chart a subset of positive codimension has no interior point. -/
theorem disjoint_interior [Nontrivial V] {e : OpenPartialHomeomorph X (V × H)}
    (he : IsFlatChart D e) : Disjoint e.source (interior D) := by
  refine disjoint_left.2 fun x hxe hx => ?_
  have := (he.interior hxe).2 hx
  rw [interior_prod_eq, interior_singleton] at this
  exact this.1

/-- In a flat chart the subset is closed: the chart contains no further limit points of it. -/
theorem inter_closure_subset {e : OpenPartialHomeomorph X (V × H)} (he : IsFlatChart D e) :
    e.source ∩ closure D ⊆ D := fun x hx => (he hx.1).1 <| by
  simpa [closure_prod_eq] using (he.closure hx.1).2 hx.2

/-- A subset of codimension one with a flat chart at each of its points is locally bicollared. -/
theorem isLocallyBicollared (h : ∀ x ∈ D, ∃ e : OpenPartialHomeomorph X (ℝ × H),
    x ∈ e.source ∧ IsFlatChart D e) : LocallyFlat.IsLocallyBicollared D := by
  intro x hx
  obtain ⟨e, hxe, he⟩ := h x hx
  obtain ⟨B, N, hB, hN, hxB, hxN, hBN⟩ := isOpen_prod_iff.1 e.open_target _ _ (e.map_source hxe)
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB 0 (((he hxe).2 hx).1 ▸ hxB)
  have ht : ∀ t ∈ Metric.ball (0 : ℝ) ε, ∀ p ∈ N, (t, p) ∈ e.target :=
    fun t h p hp => hBN ⟨hεB h, hp⟩
  have h0 := ht 0 (Metric.mem_ball_self hε)
  have hD : ∀ s : (D ∩ (e.source ∩ e ⁻¹' (univ ×ˢ N)) : Set X), e s = (0, (e s).2) := fun s =>
    Prod.ext ((he s.2.2.1).2 s.2.1).1 rfl
  let c : (D ∩ (e.source ∩ e ⁻¹' (univ ×ˢ N)) : Set X) ≃ₜ N :=
    { toFun := fun s => ⟨(e s).2, s.2.2.2.2⟩
      invFun := fun p => ⟨e.symm (0, p), (he.symm_apply_mem_iff (h0 p p.2)).2 ⟨rfl, trivial⟩,
        e.map_target (h0 p p.2), trivial, by simp [e.right_inv (h0 p p.2)]⟩
      left_inv := fun s => Subtype.ext <| by
        change e.symm (0, (e s).2) = s
        rw [← hD s, e.left_inv s.2.2.1]
      right_inv := fun p => Subtype.ext <| by simp [e.right_inv (h0 p p.2)]
      continuous_toFun := (continuous_snd.comp (e.continuousOn.comp_continuous
        continuous_subtype_val fun s => s.2.2.1)).subtype_mk _
      continuous_invFun := (e.continuousOn_symm.comp_continuous (by fun_prop)
        fun p : N => h0 p p.2).subtype_mk _ }
  let b := OpenPartialHomeomorph.univBall (0 : ℝ) ε
  have hb := b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source 0 ε)
  have hψ := (hb.prodMap (hN.isOpenEmbedding_subtypeVal.comp c.isOpenEmbedding)).comp
    (Homeomorph.prodComm _ ℝ).isOpenEmbedding
  have : Nonempty ((D ∩ (e.source ∩ e ⁻¹' (univ ×ˢ N)) : Set X) × ℝ) :=
    ⟨⟨x, hx, hxe, trivial, hxN⟩, 0⟩
  have hg : IsOpenEmbedding fun q : _ × ℝ => e.symm (b q.2, (c q.1 : H)) :=
    ((hψ.toOpenPartialHomeomorph _).trans e.symm).isOpenEmbedding <| eq_univ_of_forall
      fun q => ⟨trivial, ht _ (OpenPartialHomeomorph.univBall_target (0 : ℝ) hε ▸
        b.map_source (by simp [b])) _ (c q.1).2⟩
  refine ⟨e.source ∩ e ⁻¹' (univ ×ˢ N), e.isOpen_inter_preimage (isOpen_univ.prod hN),
    ⟨hxe, trivial, hxN⟩, ⟨⟨_, hg.continuous⟩, hg, fun s => ?_⟩⟩
  change e.symm (b 0, (e s).2) = s
  rw [OpenPartialHomeomorph.univBall_apply_zero, ← hD s, e.left_inv s.2.2.1]

end Published2.FlatPairChartSanity
