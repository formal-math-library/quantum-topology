/-
Tests for `Skein.IsSimpleTangleDiagram`.
-/
import Canon.Skein.SimpleTangleDiagram
import Canon.Skein.MullerBasis.Sanity
import Canon.Surface.PuncturedBordered.Sanity
import Canon.Lemmas.Skein.HalfPlaneArc

/-!
# Tests for simple tangle diagrams

A simple tangle diagram is a system of pairwise disjoint closed curves and properly embedded
arcs in which no closed curve bounds a disc and no arc is trivial: no homotopy that fixes the
end points of the arc and avoids the other components carries it into a boundary edge.

General facts: the empty set is a simple tangle diagram; a simple tangle diagram is a relative
multicurve, so it is compact and has an even number of points on the boundary; on a surface
without boundary the simple tangle diagrams are the multicurves; the homeomorphisms of the
surface that keep the boundary carry simple tangle diagrams to simple tangle diagrams; a
system of curves and arcs each of whose arcs joins two different boundary edges is simple; a
connected simple tangle diagram of a Hausdorff surface is a simple diagram in the sense of
`Skein.IsSimpleDiagram`, where the trivial arcs are those that cut off a half-disc.

Examples: the arc across the strip, which is the bigon; the arc around the puncture of the
half-plane without the origin; two parallel arcs around this puncture, a diagram with two
components; the curves of coprime slope on the torus, a closed surface; the radial arc of the
closed annulus.  Non-examples: the arc of parabola of the half-plane, a punctured bordered
surface, with the homotopy that moves it into the boundary line, and the arc touching the
boundary; the unit circle of the plane, which bounds a disc; the union of the curves of slopes
`(1, 0)` and `(0, 1)` of the torus, which has a double point.  The arc of parabola is no longer
trivial in a diagram that contains the boundary line: the homotopy has to avoid the rest of the
diagram.
-/

namespace Skein.SimpleTangleDiagramSanity

open scoped Manifold ContDiff Topology

open Set Skein.MullerBasisSanity Skein.HalfPlaneBoundary Skein.StripBoundary
  Skein.PuncturedHalfPlane Skein.PuncturedBoundary

/-! ### Boundary edges -/

/-- Two points at which a function that is continuous on a set and has no zero there takes
values of opposite signs lie in different connected components of the set. -/
theorem notMem_connectedComponentIn_of_mul_neg {X : Type*} [TopologicalSpace X] {F : Set X}
    {f : X → ℝ} (hf : ContinuousOn f F) (h0 : ∀ z ∈ F, f z ≠ 0) {x y : X}
    (hxy : f x * f y < 0) : y ∉ connectedComponentIn F x := by
  intro hyc
  have hxF : x ∈ F := by
    by_contra hxF
    rw [connectedComponentIn_eq_empty hxF] at hyc
    exact hyc
  have hpre : IsPreconnected (f '' connectedComponentIn F x) :=
    isPreconnected_connectedComponentIn.image f (hf.mono (connectedComponentIn_subset F x))
  have hx' : f x ∈ f '' connectedComponentIn F x :=
    mem_image_of_mem f (mem_connectedComponentIn hxF)
  have hy' : f y ∈ f '' connectedComponentIn F x := mem_image_of_mem f hyc
  have hz : (0 : ℝ) ∈ f '' connectedComponentIn F x := by
    rcases mul_neg_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hpre.Icc_subset hy' hx' ⟨h2.le, h1.le⟩
    · exact hpre.Icc_subset hx' hy' ⟨h1.le, h2.le⟩
  obtain ⟨z, hz, e⟩ := hz
  exact h0 z (connectedComponentIn_subset F x hz) e

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### Trivial arcs -/

/-- The two end points of a trivial arc lie on one and the same boundary edge: the second one
lies in the connected component of the first one in the boundary of the surface. -/
theorem mem_connectedComponentIn_of_isTrivialArcOf {D : Set S} {γ : unitInterval → S}
    (h : IsTrivialArcOf I D γ) : γ 1 ∈ connectedComponentIn (I.boundary S) (γ 0) := by
  obtain ⟨h, -, -, hends, -, x, hx⟩ := h
  have h0 := hx 0
  rw [(hends 1).1] at h0
  have h1 := hx 1
  rw [(hends 1).2] at h1
  rw [← connectedComponentIn_eq h0]
  exact h1

/-! ### Simple tangle diagrams -/

/-- **No double point.**  A simple tangle diagram is a system of pairwise disjoint closed
curves, none bounding a disc, and properly embedded arcs, in the sense of
`Surface.IsRelMulticurve`; the end points of its arcs are its points on the boundary. -/
theorem isRelMulticurve_of_isSimpleTangleDiagram {D : Set S} (h : IsSimpleTangleDiagram I D) :
    Surface.IsRelMulticurve I (D ∩ I.boundary S) D := by
  obtain ⟨n, m, c, γ, hc, hγ, hcc, hγγ, hcγ, hD⟩ := h
  have hP : Surface.IsRelMulticurve I {x | ∃ j, γ j 0 = x ∨ γ j 1 = x} D :=
    ⟨n, m, c, γ, fun i => ⟨(hc i).1, (hc i).2.2, (hc i).2.1⟩, fun j => ⟨(hγ j).1, (hγ j).2.1⟩,
      hcc, hγγ, hcγ, hD, rfl⟩
  rw [Surface.RelMulticurveSanity.inter_boundary_eq hP]
  exact hP

/-- The empty set is a simple tangle diagram, with no component. -/
theorem isSimpleTangleDiagram_empty : IsSimpleTangleDiagram I (∅ : Set S) :=
  ⟨0, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0,
    fun j => j.elim0, fun i => i.elim0, by simp⟩

/-- A simple tangle diagram is compact, and it meets the boundary of the surface in finitely
many points, the end points of its arcs, whose number is even. -/
theorem isCompact_and_even_of_isSimpleTangleDiagram {D : Set S}
    (h : IsSimpleTangleDiagram I D) :
    IsCompact D ∧ (D ∩ I.boundary S).Finite ∧ Even (D ∩ I.boundary S).ncard :=
  ⟨Surface.RelMulticurveSanity.isCompact_of_isRelMulticurve
      (isRelMulticurve_of_isSimpleTangleDiagram h),
    Surface.RelMulticurveSanity.even_ncard_ends (isRelMulticurve_of_isSimpleTangleDiagram h)⟩

/-- **Surfaces without boundary.**  On a surface without boundary the simple tangle diagrams
are the multicurves: the unions of finitely many pairwise disjoint simple closed curves none of
which bounds a disc.  There are no arcs. -/
theorem isSimpleTangleDiagram_iff_isMulticurve [BoundarylessManifold I S] {D : Set S} :
    IsSimpleTangleDiagram I D ↔ Surface.IsMulticurve D := by
  have hbd : I.boundary S = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  constructor
  · rintro ⟨n, m, c, γ, hc, hγ, hcc, -, -, hD⟩
    have hm : IsEmpty (Fin m) := ⟨fun j => by
      have h0 := ((hγ j).2.1 0).2 (Or.inl rfl)
      rw [hbd] at h0
      exact h0⟩
    refine ⟨n, c, fun i => ⟨(hc i).1, (hc i).2.2⟩, hcc, ?_⟩
    rw [hD, iUnion_of_empty fun j => range (γ j), union_empty]
  · rintro ⟨n, c, hc, hcc, hD⟩
    refine ⟨n, 0, c, Fin.elim0, fun i => ⟨(hc i).1, ?_, (hc i).2⟩, fun j => j.elim0, hcc,
      fun j => j.elim0, fun _ j => j.elim0, ?_⟩
    · rw [hbd]
      exact disjoint_empty _
    · rw [hD, iUnion_of_empty fun j : Fin 0 => range (j.elim0 : unitInterval → S), union_empty]

/-- **Arcs between different boundary edges.**  A system of disjoint closed curves, none
bounding a disc, and properly embedded arcs is a simple tangle diagram as soon as no two
different boundary points of one component lie on the same boundary edge: an arc that joins two
different boundary edges cannot be moved into one of them with its end points fixed. -/
theorem isSimpleTangleDiagram_of_isRelMulticurve {P D : Set S}
    (hP : Surface.IsRelMulticurve I P D)
    (hedge : ∀ x ∈ D ∩ I.boundary S, ∀ y ∈ D ∩ I.boundary S, x ≠ y →
      y ∈ connectedComponentIn D x → y ∉ connectedComponentIn (I.boundary S) x) :
    IsSimpleTangleDiagram I D := by
  obtain ⟨n, m, c, γ, hc, hγ, hcc, hγγ, hcγ, hD, -⟩ := hP
  refine ⟨n, m, c, γ, fun i => ⟨(hc i).1, (hc i).2.2, (hc i).2.1⟩,
    fun j => ⟨(hγ j).1, (hγ j).2, fun ht => ?_⟩, hcc, hγγ, hcγ, hD⟩
  have hsub : range (γ j) ⊆ D := by
    rw [hD]
    exact subset_union_of_subset_right (subset_iUnion (fun j => range (γ j)) j) _
  have h0 : γ j 0 ∈ D ∩ I.boundary S :=
    ⟨hsub (mem_range_self 0), ((hγ j).2 0).2 (Or.inl rfl)⟩
  have h1 : γ j 1 ∈ D ∩ I.boundary S :=
    ⟨hsub (mem_range_self 1), ((hγ j).2 1).2 (Or.inr rfl)⟩
  have hne : γ j 0 ≠ γ j 1 := fun e => zero_ne_one ((hγ j).1.injective e)
  have hcomp : γ j 1 ∈ connectedComponentIn D (γ j 0) :=
    (isPreconnected_range (hγ j).1.continuous).subset_connectedComponentIn (mem_range_self 0)
      hsub (mem_range_self 1)
  exact hedge _ h0 _ h1 hne hcomp (mem_connectedComponentIn_of_isTrivialArcOf ht)

/-- **A diagram with one arc.**  The diagram that consists of one properly embedded arc is a
simple tangle diagram exactly when this arc is not trivial.  In particular the triviality of
an arc of a diagram does not depend on the way in which the arc is run through. -/
theorem isSimpleTangleDiagram_range_iff {γ : unitInterval → S} (hγ : Topology.IsEmbedding γ)
    (hb : ∀ t, γ t ∈ I.boundary S ↔ t = 0 ∨ t = 1) :
    IsSimpleTangleDiagram I (range γ) ↔ ¬ IsTrivialArcOf I (range γ) γ := by
  constructor
  · rintro ⟨n, m, c, γ', hc, hγ', -, -, -, hD⟩ ht
    have h0 : γ 0 ∈ (⋃ i, c i) ∪ ⋃ j, range (γ' j) := hD ▸ mem_range_self 0
    rcases h0 with hx | hx
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 (hc i).2.1 hi ((hb 0).2 (Or.inl rfl))
    · obtain ⟨j, -⟩ := mem_iUnion.1 hx
      have hsub : range (γ' j) ⊆ range γ := by
        rw [hD]
        exact subset_union_of_subset_right (subset_iUnion (fun j => range (γ' j)) j) _
      have hmem : ∀ t, ∃ u, γ u = γ' j t := fun t => hsub (mem_range_self t)
      choose φ hφ using hmem
      have hφc : Continuous φ := by
        rw [hγ.continuous_iff]
        exact (hγ' j).1.continuous.congr fun t => (hφ t).symm
      have hφ0 : φ 0 = 0 ∨ φ 0 = 1 :=
        (hb _).1 (by rw [hφ]; exact ((hγ' j).2.1 0).2 (Or.inl rfl))
      have hφ1 : φ 1 = 0 ∨ φ 1 = 1 :=
        (hb _).1 (by rw [hφ]; exact ((hγ' j).2.1 1).2 (Or.inr rfl))
      have hφne : φ 0 ≠ φ 1 := fun e =>
        zero_ne_one ((hγ' j).1.injective (by rw [← hφ 0, ← hφ 1, e]))
      have hsurj : Function.Surjective φ := by
        intro u
        have hpre := isPreconnected_range (continuous_subtype_val.comp hφc)
        have h0' : ((φ 0 : unitInterval) : ℝ) ∈ range (Subtype.val ∘ φ) := ⟨0, rfl⟩
        have h1' : ((φ 1 : unitInterval) : ℝ) ∈ range (Subtype.val ∘ φ) := ⟨1, rfl⟩
        have hu : (u : ℝ) ∈ range (Subtype.val ∘ φ) := by
          rcases hφ0 with e0 | e0 <;> rcases hφ1 with e1 | e1
          · exact absurd (e0.trans e1.symm) hφne
          · rw [e0] at h0'
            rw [e1] at h1'
            exact hpre.Icc_subset h0' h1' u.2
          · rw [e0] at h0'
            rw [e1] at h1'
            exact hpre.Icc_subset h1' h0' u.2
          · exact absurd (e0.trans e1.symm) hφne
        obtain ⟨t, ht⟩ := hu
        exact ⟨t, Subtype.ext ht⟩
      obtain ⟨h, hcont, hstart, hends, -, x, hx⟩ := ht
      refine (hγ' j).2.2 ⟨fun p => h (p.1, φ p.2),
        hcont.comp (continuous_fst.prodMk (hφc.comp continuous_snd)), fun t => ?_,
        fun s => ⟨?_, ?_⟩, fun p hp => ?_, x, fun t => hx (φ t)⟩
      · change h (0, φ t) = γ' j t
        rw [hstart, hφ]
      · change h (s, φ 0) = γ' j 0
        rcases hφ0 with e | e
        · rw [e, (hends s).1, ← hφ 0, e]
        · rw [e, (hends s).2, ← hφ 0, e]
      · change h (s, φ 1) = γ' j 1
        rcases hφ1 with e | e
        · rw [e, (hends s).1, ← hφ 1, e]
        · rw [e, (hends s).2, ← hφ 1, e]
      · obtain ⟨u, hu⟩ := hp
        obtain ⟨t, rfl⟩ := hsurj u
        exact ⟨t, by rw [← hφ t]; exact hu⟩
  · intro hnt
    refine ⟨0, 1, Fin.elim0, fun _ => γ, fun i => i.elim0, fun _ => ⟨hγ, hb, hnt⟩,
      fun i => i.elim0, fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => i.elim0, ?_⟩
    rw [iUnion_of_empty, empty_union, iUnion_const]

/-- **Simple tangle diagrams are kept by homeomorphisms.**  A homeomorphism of the surface that
keeps the boundary carries simple tangle diagrams to simple tangle diagrams: it carries closed
curves that bound no disc to such curves, and a homotopy of an arc into a boundary edge to a
homotopy of the image arc into the image boundary edge. -/
theorem isSimpleTangleDiagram_image_homeomorph (e : S ≃ₜ S)
    (he : ∀ x, e x ∈ I.boundary S ↔ x ∈ I.boundary S) {D : Set S}
    (h : IsSimpleTangleDiagram I D) : IsSimpleTangleDiagram I (e '' D) := by
  obtain ⟨n, m, c, γ, hc, hγ, hcc, hγγ, hcγ, hD⟩ := h
  have hbd : e.symm '' I.boundary S = I.boundary S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← he, e.apply_symm_apply]
      exact hy
    · intro hx
      exact ⟨e x, (he x).2 hx, e.symm_apply_apply x⟩
  refine ⟨n, m, fun i => e '' c i, fun j => e ∘ γ j, fun i => ⟨?_, ?_, ?_⟩,
    fun j => ⟨e.isEmbedding.comp (hγ j).1, fun t => (he _).trans ((hγ j).2.1 t),
      fun ht => (hγ j).2.2 ?_⟩,
    fun i j hij => Set.disjoint_image_of_injective e.injective (hcc hij), fun i j hij => ?_,
    fun i j => ?_, ?_⟩
  · obtain ⟨g, hg, hgr⟩ := (hc i).1
    exact ⟨e ∘ g, e.isEmbedding.comp hg, by rw [range_comp, hgr]⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hb
    exact Set.disjoint_left.1 (hc i).2.1 hy ((he y).1 hb)
  · rintro ⟨f, hf, hfi⟩
    refine (hc i).2.2 ⟨e.symm ∘ f, e.symm.isEmbedding.comp hf, ?_⟩
    rw [image_comp, hfi, ← image_comp, e.symm_comp_self, image_id]
  · obtain ⟨h, hcont, hstart, hends, havoid, x, hx⟩ := ht
    refine ⟨e.symm ∘ h, e.symm.continuous.comp hcont, fun t => ?_, fun s => ⟨?_, ?_⟩,
      fun p hp => ?_, e.symm x, fun t => ?_⟩
    · change e.symm (h (0, t)) = γ j t
      rw [hstart]
      exact e.symm_apply_apply _
    · change e.symm (h (s, 0)) = γ j 0
      rw [(hends s).1]
      exact e.symm_apply_apply _
    · change e.symm (h (s, 1)) = γ j 1
      rw [(hends s).2]
      exact e.symm_apply_apply _
    · have h1 : h p ∈ e '' D := ⟨e.symm (h p), hp, e.apply_symm_apply _⟩
      obtain ⟨t, ht⟩ := havoid p h1
      refine ⟨t, ?_⟩
      change γ j t = e.symm (h p)
      rw [← ht]
      exact (e.symm_apply_apply _).symm
    · have hxb : x ∈ I.boundary S := by
        by_contra hxb
        have h2 := hx t
        rw [connectedComponentIn_eq_empty hxb] at h2
        exact h2
      have h3 := mem_image_of_mem e.symm (hx t)
      rwa [e.symm.image_connectedComponentIn hxb, hbd] at h3
  · change Disjoint (range (e ∘ γ i)) (range (e ∘ γ j))
    rw [range_comp, range_comp]
    exact Set.disjoint_image_of_injective e.injective (hγγ hij)
  · rw [range_comp]
    exact Set.disjoint_image_of_injective e.injective (hcγ i j)
  · rw [hD, image_union, image_iUnion, image_iUnion]
    congr 1
    exact iUnion_congr fun j => (range_comp _ _).symm

end General

/-! ### Arcs that cut off a half-disc -/

/-- The map that pushes the half-plane towards its boundary line: it sends the point
`(x₀, x₁)` to the point `((1 - s) x₀, x₁)`. -/
noncomputable def flatten (s : unitInterval) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  HalfPlaneBand.pt ((1 - (s : ℝ)) * x.1 0) (x.1 1)

/-- The first coordinate of the pushed point. -/
theorem flatten_val_zero (s : unitInterval) (x : EuclideanHalfSpace 2) :
    (flatten s x).1 0 = (1 - (s : ℝ)) * x.1 0 := by
  rw [flatten, HalfPlaneBand.pt_val_zero, max_eq_left (mul_nonneg (sub_nonneg.2 s.2.2) x.2)]

/-- The second coordinate of the pushed point. -/
theorem flatten_val_one (s : unitInterval) (x : EuclideanHalfSpace 2) :
    (flatten s x).1 1 = x.1 1 :=
  HalfPlaneBand.pt_val_one _ _

/-- The push towards the boundary line is continuous in the time and the point. -/
theorem continuous_flatten :
    Continuous fun p : unitInterval × EuclideanHalfSpace 2 => flatten p.1 p.2 := by
  unfold flatten HalfPlaneBand.pt
  refine (𝓡∂ 2).continuous_symm.comp ?_
  have h : Continuous fun p : unitInterval × EuclideanHalfSpace 2 =>
      (![(1 - (p.1 : ℝ)) * p.2.1 0, p.2.1 1] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd))
    · exact (EuclideanSpace.proj 1).continuous.comp (continuous_subtype_val.comp continuous_snd)
  exact (PiLp.continuous_toLp 2 _).comp h

/-- The points of the boundary line are not moved. -/
theorem flatten_eq_self_of_val_zero (s : unitInterval) {x : EuclideanHalfSpace 2}
    (hx : x.1 0 = 0) : flatten s x = x :=
  ext_val (by rw [flatten_val_zero, hx, mul_zero]) (flatten_val_one s x)

/-- At time `0` no point is moved. -/
theorem flatten_zero (x : EuclideanHalfSpace 2) : flatten 0 x = x :=
  ext_val (by rw [flatten_val_zero]; simp) (flatten_val_one 0 x)

/-- At time `1` every point has arrived on the boundary line. -/
theorem flatten_one_val_zero (x : EuclideanHalfSpace 2) : (flatten 1 x).1 0 = 0 := by
  rw [flatten_val_zero]
  simp

/-- The standard half-disc is carried into itself. -/
theorem flatten_mem_standardHalfDisc (s : unitInterval) {x : EuclideanHalfSpace 2}
    (hx : x ∈ standardHalfDisc) : flatten s x ∈ standardHalfDisc := by
  intro k
  fin_cases k
  · change |(flatten s x).1 0| ≤ 3
    have h0 : 0 ≤ x.1 0 := x.2
    have h3 : |x.1 0| ≤ 3 := hx 0
    rw [abs_of_nonneg h0] at h3
    rw [flatten_val_zero, abs_of_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) h0)]
    nlinarith [s.2.1, s.2.2]
  · change |(flatten s x).1 1| ≤ 3
    rw [flatten_val_one]
    exact hx 1

/-- A point of the standard curve `4 x₀ = 1 - x₁²` that is pushed to a point of this curve has
not moved. -/
theorem flatten_eq_self_of_mem_cornerCurve (s : unitInterval) {x : EuclideanHalfSpace 2}
    (hx : x ∈ cornerCurve) (h : flatten s x ∈ cornerCurve) : flatten s x = x := by
  have h1 : 4 * (flatten s x).1 0 = 1 - (flatten s x).1 1 ^ 2 := h
  have h2 : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
  rw [flatten_val_one] at h1
  exact ext_val (by linarith) (flatten_val_one s x)

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **Cutting off a half-disc.**  In a Hausdorff surface let the diagram `D` be an arc that
cuts off a half-disc, in the sense of `Skein.IsTrivialArc`: the image of the standard curve
`4 x₀ = 1 - x₁²` of the half-plane under a topological chart at the boundary.  Then every path
in `D` between two boundary points is a trivial arc of `D`: the chart carries the homotopy
`(x₀, x₁) ↦ ((1 - s) x₀, x₁)`, which pushes the standard curve into the boundary line, to a
homotopy that fixes the end points, meets `D` only in the points of the path and ends in one
boundary edge. -/
theorem isTrivialArcOf_of_isTrivialArc [T2Space S] {D : Set S} {γ : unitInterval → S}
    (hγ : Continuous γ) (h0 : γ 0 ∈ I.boundary S) (h1 : γ 1 ∈ I.boundary S)
    (hsub : range γ ⊆ D) (hD : IsTrivialArc I D) : IsTrivialArcOf I D γ := by
  obtain ⟨ψ, hψ, hinj, hb, rfl⟩ := hD
  have hKsub : cornerCurve ⊆ standardHalfDisc :=
    ReducedStatedSanity.cornerCurve_subset_standardHalfDisc
  have hclosed : IsClosed cornerCurve := by
    have hc : ∀ k : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.1 k := fun k =>
      (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
    exact isClosed_eq (continuous_const.mul (hc 0)) (continuous_const.sub ((hc 1).pow 2))
  have hK : IsCompact cornerCurve :=
    TwoPunctures.isCompact_standardHalfDisc.of_isClosed_subset hclosed hKsub
  have : CompactSpace cornerCurve := isCompact_iff_compactSpace.1 hK
  have hemb : Topology.IsEmbedding fun x : cornerCurve => ψ x :=
    ((hψ.comp continuous_subtype_val).isClosedEmbedding fun x y hxy =>
      Subtype.ext (hinj (hKsub x.2) (hKsub y.2) hxy)).isEmbedding
  have hmem : ∀ t, ∃ x : cornerCurve, ψ x = γ t := fun t => by
    obtain ⟨x, hx, e⟩ := hsub (mem_range_self t)
    exact ⟨⟨x, hx⟩, e⟩
  choose σ hσ using hmem
  have hσc : Continuous σ := by
    rw [hemb.continuous_iff]
    exact hγ.congr fun t => (hσ t).symm
  have hzero : ∀ t, γ t ∈ I.boundary S → (σ t).1.1 0 = 0 := fun t ht => by
    rw [← hσ t] at ht
    exact (hb _).1 ht
  have hcont : Continuous fun p : unitInterval × unitInterval => ψ (flatten p.1 (σ p.2)) :=
    hψ.comp (continuous_flatten.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp (hσc.comp continuous_snd))))
  have hend : Continuous fun t : unitInterval => ψ (flatten 1 (σ t)) :=
    hcont.comp (continuous_const.prodMk continuous_id)
  refine ⟨fun p => ψ (flatten p.1 (σ p.2)), hcont, fun t => ?_, fun s => ⟨?_, ?_⟩, ?_,
    γ 0, fun t => ?_⟩
  · change ψ (flatten 0 (σ t)) = γ t
    rw [flatten_zero, hσ]
  · change ψ (flatten s (σ 0)) = γ 0
    rw [flatten_eq_self_of_val_zero s (hzero 0 h0), hσ]
  · change ψ (flatten s (σ 1)) = γ 1
    rw [flatten_eq_self_of_val_zero s (hzero 1 h1), hσ]
  · rintro ⟨s, t⟩ ⟨y, hy, e⟩
    change ψ (flatten s (σ t)) ∈ range γ
    have e' : y = flatten s (σ t) :=
      hinj (hKsub hy) (flatten_mem_standardHalfDisc s (hKsub (σ t).2)) e
    rw [flatten_eq_self_of_mem_cornerCurve s (σ t).2 (e' ▸ hy), hσ]
    exact mem_range_self t
  · refine (isPreconnected_range hend).subset_connectedComponentIn ⟨0, ?_⟩ ?_ (mem_range_self t)
    · change ψ (flatten 1 (σ 0)) = γ 0
      rw [flatten_eq_self_of_val_zero 1 (hzero 0 h0), hσ]
    · rintro _ ⟨t', rfl⟩
      exact (hb _).2 (flatten_one_val_zero _)

/-- **Simple diagrams of one component.**  In a Hausdorff surface a connected simple tangle
diagram is a simple diagram in the sense of `Skein.IsSimpleDiagram`, where an arc is trivial
when it cuts off a half-disc: an arc that cuts off a half-disc can be moved into the boundary
edge on which the half-disc stands. -/
theorem isSimpleDiagram_of_isSimpleTangleDiagram [T2Space S] {D : Set S}
    (hD : IsPreconnected D) (h : IsSimpleTangleDiagram I D) : IsSimpleDiagram I D := by
  refine isSimpleDiagram_of_isPreconnected hD ⟨_, isRelMulticurve_of_isSimpleTangleDiagram h⟩
    fun ht => ?_
  obtain ⟨n, m, c, γ, hc, hγ, -, -, -, rfl⟩ := h
  obtain ⟨x, hxD, hxb⟩ := inter_boundary_nonempty_of_isTrivialArc ht
  rcases hxD with hx | hx
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 (hc i).2.1 hi hxb
  · obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact (hγ j).2.2 (isTrivialArcOf_of_isTrivialArc (hγ j).1.continuous
      (((hγ j).2.1 0).2 (Or.inl rfl)) (((hγ j).2.1 1).2 (Or.inr rfl))
      (subset_union_of_subset_right (subset_iUnion (fun j => range (γ j)) j) _) ht)

/-- In a Hausdorff surface a connected arc that cuts off a half-disc is not a simple tangle
diagram. -/
theorem not_isSimpleTangleDiagram_of_isTrivialArc [T2Space S] {D : Set S}
    (hD : IsPreconnected D) (ht : IsTrivialArc I D) : ¬ IsSimpleTangleDiagram I D := fun h =>
  not_isSimpleDiagram_of_isTrivialArc hD ht (isSimpleDiagram_of_isSimpleTangleDiagram hD h)

end Chart

/-! ### Examples -/

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- **An arc.**  The segment across the strip `[0, 1] × ℝ`, the bigon, is a simple tangle
diagram: its two end points lie on the two boundary edges of the strip, so no homotopy that
fixes them carries it into one boundary edge. -/
theorem isSimpleTangleDiagram_crossSegment :
    IsSimpleTangleDiagram ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) crossSegment := by
  obtain ⟨P, hP⟩ := exists_isRelMulticurve_crossSegment
  refine isSimpleTangleDiagram_of_isRelMulticurve hP fun x hx y hy hxy _ => ?_
  refine notMem_connectedComponentIn_of_mul_neg (f := fun z => (z.1 : ℝ) - 1 / 2)
    ((continuous_subtype_val.comp continuous_fst).sub continuous_const).continuousOn
    (fun z hz => ?_) ?_
  · rcases (mem_boundary_strip_iff z).1 hz with h | h <;> rw [h] <;> norm_num
  · have hx1 := (mem_boundary_strip_iff x).1 hx.2
    have hy1 := (mem_boundary_strip_iff y).1 hy.2
    have hx2 : x.2 = 0 := hx.1
    have hy2 : y.2 = 0 := hy.1
    have hne : (x.1 : ℝ) ≠ (y.1 : ℝ) := fun e =>
      hxy (Prod.ext (Subtype.ext e) (hx2.trans hy2.symm))
    rcases hx1 with h | h <;> rcases hy1 with h' | h' <;> rw [h, h'] at hne ⊢ <;>
      first | exact absurd rfl hne | norm_num

/-- **A trivial arc, with its homotopy.**  The arc of parabola `x₀ = x₁ (1 - x₁)` of the
half-plane, run through as `t ↦ (t (1 - t), t)`, is a trivial arc of the diagram that it
forms: it can be pushed into the boundary line. -/
theorem isTrivialArcOf_parabola :
    IsTrivialArcOf (𝓡∂ 2) parabola fun t : unitInterval => arch id (t : ℝ) := by
  have hcont : Continuous fun t : unitInterval => arch id (t : ℝ) :=
    (contMDiffOn_arch contDiff_id).continuousOn.comp_continuous continuous_subtype_val
      fun t => t.2
  refine isTrivialArcOf_of_isTrivialArc hcont
    ((arch_mem_boundary_iff id (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    ((arch_mem_boundary_iff id (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)) ?_
    isTrivialArc_parabola
  rintro _ ⟨t, rfl⟩
  rw [← arch_image_eq_parabola]
  exact ⟨t, t.2, rfl⟩

/-- **Avoiding the other components.**  The arc of parabola `x₀ = x₁ (1 - x₁)` of the
half-plane is no longer a trivial arc once the points of the boundary line are added to the
diagram: a homotopy that fixes its end points `(0, 0)` and `(0, 1)` and ends in the boundary
line passes through the boundary point `(0, 1/2)`, which is not on the arc. -/
theorem not_isTrivialArcOf_parabola_union_boundary :
    ¬ IsTrivialArcOf (𝓡∂ 2) (parabola ∪ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      fun t : unitInterval => arch id (t : ℝ) := by
  rintro ⟨h, hc, -, hends, havoid, x, hx⟩
  have hb : ∀ t, h (1, t) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun t =>
    connectedComponentIn_subset _ _ (hx t)
  have hf : Continuous fun t : unitInterval => (h (1, t)).val 1 :=
    (EuclideanSpace.proj 1).continuous.comp
      (continuous_subtype_val.comp (hc.comp (continuous_const.prodMk continuous_id)))
  have h0 : (h (1, 0)).val 1 = 0 := by
    rw [(hends 1).1]
    simp [arch_val_one]
  have h1 : (h (1, 1)).val 1 = 1 := by
    rw [(hends 1).2]
    simp [arch_val_one]
  obtain ⟨t, ht⟩ := (isPreconnected_range hf).Icc_subset ⟨0, h0⟩ ⟨1, h1⟩
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
  have ht' : (h (1, t)).val 1 = 1 / 2 := ht
  obtain ⟨t', e⟩ := havoid (1, t) (Or.inr (hb t))
  have e : arch id (t' : ℝ) = h (1, t) := e
  have e0 : (arch id (t' : ℝ)).val 0 = 0 := by
    rw [e]
    exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 (hb t)
  have e1 : (arch id (t' : ℝ)).val 1 = 1 / 2 := by rw [e, ht']
  rw [arch_val_one] at e1
  rw [arch_val_zero, show ((t' : ℝ)) = 1 / 2 from e1] at e0
  norm_num at e0

/-- **The homotopy avoids the rest of the diagram.**  The arc of parabola
`x₀ = x₁ (1 - x₁)` of the half-plane is a trivial arc of the diagram that it forms, which is
therefore not simple; but it is not a trivial arc of a diagram that also contains the boundary
line, through which every homotopy into the boundary edge with fixed end points passes. -/
theorem isTrivialArcOf_parabola_and_not :
    ¬ IsSimpleTangleDiagram (𝓡∂ 2) parabola ∧
      IsTrivialArcOf (𝓡∂ 2) parabola (fun t : unitInterval => arch id (t : ℝ)) ∧
      ¬ IsTrivialArcOf (𝓡∂ 2) (parabola ∪ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        fun t : unitInterval => arch id (t : ℝ) :=
  ⟨not_isSimpleTangleDiagram_of_isTrivialArc isPreconnected_parabola isTrivialArc_parabola,
    isTrivialArcOf_parabola, not_isTrivialArcOf_parabola_union_boundary⟩

/-- **A trivial arc is not simple.**  The arc of parabola `x₀ = x₁ (1 - x₁)` of the half-plane
is a properly embedded arc, but it is not a simple tangle diagram: it can be pushed into the
boundary line, its end points staying fixed. -/
theorem not_isSimpleTangleDiagram_parabola :
    (∃ P, Surface.IsRelMulticurve (𝓡∂ 2) P parabola) ∧
      ¬ IsSimpleTangleDiagram (𝓡∂ 2) parabola :=
  ⟨exists_isRelMulticurve_parabola,
    not_isSimpleTangleDiagram_of_isTrivialArc isPreconnected_parabola isTrivialArc_parabola⟩

/-- **On a punctured bordered surface.**  The closed half-plane is a punctured bordered surface
in the sense of `Surface.IsPuncturedBordered`, the closed disc minus one point of its boundary,
and its boundary is a single boundary edge.  There the empty diagram is simple, and the arc of
parabola `x₀ = x₁ (1 - x₁)` is not. -/
theorem isSimpleTangleDiagram_monogon :
    Surface.IsPuncturedBordered halfPlaneOrientation ∧
      IsPreconnected ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ∧
      IsSimpleTangleDiagram (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2)) ∧
      ¬ IsSimpleTangleDiagram (𝓡∂ 2) parabola := by
  refine ⟨Surface.PuncturedBorderedSanity.isPuncturedBordered_halfPlane _, ?_,
    isSimpleTangleDiagram_empty, not_isSimpleTangleDiagram_parabola.2⟩
  rw [HalfPlaneArc.boundary_eq_range]
  exact isPreconnected_range HalfPlaneArc.continuous_pt_zero

/-- The arc `x₀ = (x₁ (1 - x₁))²` of the half-plane, which touches the boundary line at both
ends, is not a simple tangle diagram: it is a trivial arc. -/
theorem not_isSimpleTangleDiagram_tangentArc :
    ¬ IsSimpleTangleDiagram (𝓡∂ 2) TangentArc.tangentArc :=
  not_isSimpleTangleDiagram_of_isTrivialArc TangentArc.isPreconnected_tangentArc
    isTrivialArc_tangentArc

/-- **Triviality depends on the surface.**  In the half-plane the arc of parabola
`4 x₀ = 1 - x₁²` around the origin is not a simple tangle diagram.  In the half-plane without
the origin, where it goes around a puncture, the same arc is one: its end points `(0, -1)` and
`(0, 1)` lie on the two boundary edges that the puncture separates. -/
theorem isSimpleTangleDiagram_image_cornerCurve :
    ¬ IsSimpleTangleDiagram (𝓡∂ 2) cornerCurve ∧
      IsSimpleTangleDiagram (𝓡∂ 2) (incl '' cornerCurve) := by
  refine ⟨not_isSimpleTangleDiagram_of_isTrivialArc CornerProjection.isPreconnected_cornerCurve
    isTrivialArc_cornerCurve_and_not.1, ?_⟩
  obtain ⟨P, hP⟩ := exists_isRelMulticurve_image_cornerCurve
  refine isSimpleTangleDiagram_of_isRelMulticurve hP fun x hx y hy hxy _ => ?_
  have hcoord : ∀ z ∈ incl '' cornerCurve ∩ (𝓡∂ 2).boundary puncturedHalfPlane,
      (z : EuclideanHalfSpace 2).val 0 = 0 ∧ (z : EuclideanHalfSpace 2).val 1 ^ 2 = 1 := by
    rintro _ ⟨⟨a, ha, rfl⟩, hb⟩
    have h0 := (PuncturedHalfPlane.mem_boundary_iff _).1 hb
    rw [coe_incl (ne_zero_of_mem_cornerCurve ha)] at h0 ⊢
    have h1 : 4 * a.val 0 = 1 - a.val 1 ^ 2 := ha
    exact ⟨h0, by linarith⟩
  refine notMem_connectedComponentIn_of_mul_neg
    (f := fun z : puncturedHalfPlane => (z : EuclideanHalfSpace 2).val 1)
    ((EuclideanSpace.proj 1).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).continuousOn (fun z hz e => ?_) ?_
  · exact z.2 (ext_val ((PuncturedHalfPlane.mem_boundary_iff z).1 hz) e)
  · obtain ⟨hx0, hx1⟩ := hcoord x hx
    obtain ⟨hy0, hy1⟩ := hcoord y hy
    have hne : (x : EuclideanHalfSpace 2).val 1 ≠ (y : EuclideanHalfSpace 2).val 1 := fun e =>
      hxy (Subtype.ext (ext_val (hx0.trans hy0.symm) e))
    have hsum : (x : EuclideanHalfSpace 2).val 1 + (y : EuclideanHalfSpace 2).val 1 = 0 := by
      have h : ((x : EuclideanHalfSpace 2).val 1 - (y : EuclideanHalfSpace 2).val 1) *
          ((x : EuclideanHalfSpace 2).val 1 + (y : EuclideanHalfSpace 2).val 1) = 0 := by
        nlinarith
      exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
    change (x : EuclideanHalfSpace 2).val 1 * (y : EuclideanHalfSpace 2).val 1 < 0
    nlinarith

/-- Two boundary points of the half-plane without the origin whose second coordinates have
opposite signs lie on different boundary edges. -/
theorem notMem_connectedComponentIn_boundary_puncturedHalfPlane {x y : puncturedHalfPlane}
    (h : (x : EuclideanHalfSpace 2).val 1 * (y : EuclideanHalfSpace 2).val 1 < 0) :
    y ∉ connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) x :=
  notMem_connectedComponentIn_of_mul_neg
    (f := fun z : puncturedHalfPlane => (z : EuclideanHalfSpace 2).val 1)
    ((EuclideanSpace.proj 1).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).continuousOn
    (fun z hz e => z.2 (ext_val ((PuncturedHalfPlane.mem_boundary_iff z).1 hz) e)) h

/-- **Two components.**  The projection of the two parallel arcs around the puncture of the
half-plane without the origin is a simple tangle diagram that is not connected: each of the
two arcs joins the two boundary edges. -/
theorem isSimpleTangleDiagram_cornerPair (μ ν : ℤˣ) :
    IsSimpleTangleDiagram (𝓡∂ 2) (Prod.fst '' (cornerPair μ ν).1.1) ∧
      ¬ IsPreconnected (Prod.fst '' (cornerPair μ ν).1.1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rw [fst_image_cornerPair]
  constructor
  · obtain ⟨P, hP⟩ := exists_isRelMulticurve_pair
    refine isSimpleTangleDiagram_of_isRelMulticurve hP fun x hx y hy hxy hcomp => ?_
    refine notMem_connectedComponentIn_boundary_puncturedHalfPlane ?_
    rcases hx.1 with hxA | hxB
    · rw [connectedComponentIn_pair_inner hxA] at hcomp
      obtain ⟨t, ht, rfl⟩ := hxA
      obtain ⟨t', ht', rfl⟩ := hcomp
      have e := (curve_mem_boundary_iff ht).1 hx.2
      have e' := (curve_mem_boundary_iff ht').1 hy.2
      rw [curve_val_one, curve_val_one]
      rcases e with rfl | rfl <;> rcases e' with rfl | rfl <;>
        first | exact absurd rfl hxy | norm_num
    · rw [connectedComponentIn_pair_outer hxB] at hcomp
      obtain ⟨t, ht, rfl⟩ := hxB
      obtain ⟨t', ht', rfl⟩ := hcomp
      have e := (outerCurve_mem_boundary_iff ht).1 hx.2
      have e' := (outerCurve_mem_boundary_iff ht').1 hy.2
      rw [outerCurve_val_one, outerCurve_val_one]
      rcases e with rfl | rfl <;> rcases e' with rfl | rfl <;>
        first | exact absurd rfl hxy | norm_num
  · intro hconn
    have hx : curve 0 ∈ curve '' Icc (0 : ℝ) 1 := mem_image_of_mem _ h0
    have hy : outerCurve 0 ∈ outerCurve '' Icc (0 : ℝ) 1 := mem_image_of_mem _ h0
    have h1 := connectedComponentIn_pair_inner hx
    rw [hconn.connectedComponentIn (Or.inl hx)] at h1
    exact Set.disjoint_left.1 disjoint_arcs (h1 ▸ Or.inr hy) hy

/-- **A trivial loop is not simple.**  The unit circle of the plane is not a simple tangle
diagram: it bounds a disc. -/
theorem not_isSimpleTangleDiagram_unit_circle :
    ¬ IsSimpleTangleDiagram 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1) := fun h =>
  not_isSimpleDiagram_unit_circle
    (isSimpleDiagram_iff_isMulticurve.2 (isSimpleTangleDiagram_iff_isMulticurve.1 h))

/-- **Loops.**  For coprime `p` and `q` the curve of slope `(p, q)` of the torus is a simple
tangle diagram: a simple closed curve that bounds no disc. -/
theorem isSimpleTangleDiagram_torusCurve {p q : ℤ} (h : IsCoprime p q) :
    IsSimpleTangleDiagram ((𝓡 1).prod (𝓡 1)) (torusCurve p q) :=
  isSimpleTangleDiagram_iff_isMulticurve.2
    (isSimpleDiagram_iff_isMulticurve.1 (isSimpleDiagram_torusCurve h))

/-- **A double point.**  The union of the curves of slopes `(1, 0)` and `(0, 1)` of the torus,
which cross at one point, is not a simple tangle diagram. -/
theorem not_isSimpleTangleDiagram_torus_cross :
    ¬ IsSimpleTangleDiagram ((𝓡 1).prod (𝓡 1)) (torusCurve 1 0 ∪ torusCurve 0 1) := fun h =>
  not_isSimpleDiagram_torus_cross
    (isSimpleDiagram_iff_isMulticurve.2 (isSimpleTangleDiagram_iff_isMulticurve.1 h))

/-- The radial segment of the closed annulus, a compact surface, is a simple tangle diagram:
it joins the two boundary circles. -/
theorem isSimpleTangleDiagram_radialSegment :
    IsSimpleTangleDiagram ((𝓡∂ 1).prod (𝓡 1)) AnnulusArc.radialSegment := by
  obtain ⟨P, hP⟩ := AnnulusArc.exists_isRelMulticurve_radialSegment
  refine isSimpleTangleDiagram_of_isRelMulticurve hP fun x hx y hy hxy _ => ?_
  refine notMem_connectedComponentIn_of_mul_neg (f := fun z => (z.1 : ℝ) - 1 / 2)
    ((continuous_subtype_val.comp continuous_fst).sub continuous_const).continuousOn
    (fun z hz => ?_) ?_
  · rcases (AnnulusArc.mem_boundary_iff z).1 hz with h | h <;> rw [h] <;> norm_num
  · have hx1 := (AnnulusArc.mem_boundary_iff x).1 hx.2
    have hy1 := (AnnulusArc.mem_boundary_iff y).1 hy.2
    have hx2 : x.2 = 1 := hx.1
    have hy2 : y.2 = 1 := hy.1
    have hne : (x.1 : ℝ) ≠ (y.1 : ℝ) := fun e =>
      hxy (Prod.ext (Subtype.ext e) (hx2.trans hy2.symm))
    rcases hx1 with h | h <;> rcases hy1 with h' | h' <;> rw [h, h'] at hne ⊢ <;>
      first | exact absurd rfl hne | norm_num

end Skein.SimpleTangleDiagramSanity
