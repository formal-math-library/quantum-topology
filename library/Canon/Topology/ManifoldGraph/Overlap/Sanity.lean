import Canon.Lemmas.Skein.Web.KinkModel
import Canon.Lemmas.Topology.ManifoldGraph.ConcentricCircles
import Canon.Lemmas.Topology.ManifoldGraph.HalfLine
import Canon.Lemmas.Topology.ManifoldGraph.LinearAutomorphism
import Canon.Lemmas.Topology.ManifoldGraph.Local
import Canon.Lemmas.Topology.ManifoldGraph.ModelOrientation
import Canon.Topology.ManifoldGraph.Overlap
import Canon.Topology.ManifoldGraph.Overlap.Widening.Agreement
import Canon.Topology.ManifoldGraph.Overlap.Widening.SeamLemma
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Tests for reduction rules of graphs in manifolds and the reductions they induce

The tests read `LabeledManifoldGraph.ReductionRule`, `LabeledManifoldGraph.AgreesOff` and
`LabeledManifoldGraph.ReductionRule.Induces` on three families of graphs, and the first tests say
what the graphs and maps of the first two families are:

* concentric circles in the plane, with the rule that replaces a circle by a multiple of the empty
  graph, the rule that replaces it by a combination of the empty graph and the circle itself, and
  the map that shrinks the plane onto the open unit disc;
* the arc from `1` to the boundary point `0` of the half-line, inside the segment from `1` to `-1`
  of the line;
* the kink and the straight arc in the plane.

The last tests apply the first rule through two linear maps of the plane, the dilation `z ↦ 4 z`
and complex conjugation, with and without orientations.
-/

namespace LabeledManifoldGraph.OverlapSanity

open Set Metric Topology ManifoldGraph ManifoldGraph.KinkModel ManifoldGraph.Circles
  ManifoldGraph.HalfLine
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H H₀ : Type*}
  [TopologicalSpace H] [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H}
  {I₀ : ModelWithCorners ℝ E H₀} {M M₀ : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M₀] [ChartedSpace H₀ M₀] {Λ : Type*} {τ : Λ → Λ}

/-! ### The graphs and maps of the examples -/

/-- The graph `oneCircle`: no vertex, no edge and one loop, the round circle of radius `ρ` about
the origin, run once in unit time in the direction `w = ±1` and labelled `ℓ` along that direction
and `τ ℓ` against it. -/
theorem oneCircle_data (hτ : Function.Involutive τ) (ρ : ℝ) (hρ : 0 < ρ) (w : ℤ)
    (hw : w = 1 ∨ w = -1) (ℓ : Λ) (β : ℂ → Λ) :
    (oneCircle hτ ρ hρ w hw ℓ β).V = ∅ ∧ (oneCircle hτ ρ hρ w hw ℓ β).nE = 0 ∧
      (oneCircle hτ ρ hρ w hw ℓ β).nC = 1 ∧
      (oneCircle hτ ρ hρ w hw ℓ β).support = sphere 0 ρ ∧
      (∀ k t, (oneCircle hτ ρ hρ w hw ℓ β).loop k t =
        ρ * Complex.exp (((2 * Real.pi * w * t : ℝ) : ℂ) * Complex.I)) ∧
      ∀ k, (oneCircle hτ ρ hρ w hw ℓ β).label (.inr k) true = ℓ ∧
        (oneCircle hτ ρ hρ w hw ℓ β).label (.inr k) false = τ ℓ :=
  ⟨rfl, rfl, rfl, by rw [support_oneCircle, range_circ hρ hw], fun _ _ => rfl,
    fun _ => ⟨rfl, rfl⟩⟩

/-- The graph `twoCircles`: no vertex, no edge and two loops, the round circles of radii `3/5`
and `3` about the origin, run counterclockwise and labelled `ℓ` and `ℓ'` along that direction. -/
theorem twoCircles_data (hτ : Function.Involutive τ) (ℓ ℓ' : Λ) (β : ℂ → Λ) :
    (twoCircles hτ ℓ ℓ' β).V = ∅ ∧ (twoCircles hτ ℓ ℓ' β).nE = 0 ∧
      (twoCircles hτ ℓ ℓ' β).nC = 2 ∧
      (twoCircles hτ ℓ ℓ' β).support = sphere 0 (3 / 5) ∪ sphere 0 3 ∧
      (twoCircles hτ ℓ ℓ' β).label (.inr (0 : Fin 2)) true = ℓ ∧
      (twoCircles hτ ℓ ℓ' β).label (.inr (1 : Fin 2)) true = ℓ' :=
  ⟨rfl, rfl, rfl, by
    rw [support_twoCircles, range_circ (by norm_num) (Or.inl rfl),
      range_circ (by norm_num) (Or.inl rfl)], rfl, rfl⟩

/-- The map `shrink` is `z ↦ z / √(1 + |z|²)`, and its image is the open unit disc. -/
theorem shrink_data :
    (∀ z : ℂ, shrink z = (√(1 + ‖z‖ ^ 2))⁻¹ • z) ∧ range shrink = ball 0 1 := by
  refine ⟨fun z => OpenPartialHomeomorph.univUnitBall_apply z, ?_⟩
  have h := (OpenPartialHomeomorph.univUnitBall (E := ℂ)).image_source_eq_target
  rw [OpenPartialHomeomorph.univUnitBall_source, image_univ,
    OpenPartialHomeomorph.univUnitBall_target] at h
  exact h

/-- The empty graph has no points. -/
theorem empty_data (hτ : Function.Involutive τ) (β : M → Λ) :
    (WithBoundary.empty I M hτ β).support = ∅ :=
  WithBoundary.support_empty I M hτ β

/-- The graph `halfArc` in the half-line `[0, ∞)`: the two vertices of coordinates `1` and `0`
and one edge, run from the first to the second and labelled `ℓ` along that direction and `τ ℓ`
against it; its points are the points of coordinate in `[0, 1]`. Here `hpt s` is the point of
coordinate `s ≥ 0`. -/
theorem halfArc_data (hτ : Function.Involutive τ) (ℓ : Λ) :
    (∀ s : ℝ, 0 ≤ s → (hpt s).1 0 = s) ∧ (halfArc hτ ℓ).V = {hpt 1, hpt 0} ∧
      (halfArc hτ ℓ).nE = 1 ∧ (halfArc hτ ℓ).nC = 0 ∧
      (∀ i t, (halfArc hτ ℓ).edge i t = hpt (1 - t)) ∧
      (halfArc hτ ℓ).support = {x | x.1 0 ≤ 1} ∧
      ∀ i, (halfArc hτ ℓ).label (.inl i) true = ℓ ∧ (halfArc hτ ℓ).label (.inl i) false = τ ℓ := by
  have hcoord : ∀ s : ℝ, 0 ≤ s → (hpt s).1 0 = s := fun s hs => by
    have h := congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) (incl_hpt hs)
    simpa using h
  refine ⟨hcoord, rfl, rfl, rfl, fun i t => ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
  · show hpt (1 + -1 * t) = hpt (1 - t)
    congr 1
    ring
  · rw [support_halfArc]
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      show (hpt s).1 0 ≤ 1
      rw [hcoord s hs.1]
      exact hs.2
    · intro hx
      have h0 : (0 : ℝ) ≤ x.1 0 := x.2
      refine ⟨x.1 0, ⟨h0, hx⟩, ?_⟩
      apply Subtype.ext
      ext i
      rw [Subsingleton.elim i 0]
      exact hcoord _ h0

/-- The graph `segment` in the line: the two vertices of coordinates `1` and `-1` and one edge,
run from the first to the second and labelled `ℓ` along that direction; its points are the points
of coordinate in `[-1, 1]`. Here `pt s` is the point of coordinate `s`. -/
theorem segment_data (hτ : Function.Involutive τ) (ℓ : Λ) (β : EuclideanSpace ℝ (Fin 1) → Λ) :
    (∀ s : ℝ, pt s 0 = s) ∧ (segment hτ ℓ β).V = {pt 1, pt (-1)} ∧ (segment hτ ℓ β).nE = 1 ∧
      (segment hτ ℓ β).nC = 0 ∧ (∀ i t, (segment hτ ℓ β).edge i t = pt (1 - 2 * t)) ∧
      (segment hτ ℓ β).support = {y | y 0 ∈ Icc (-1 : ℝ) 1} ∧
      ∀ i, (segment hτ ℓ β).label (.inl i) true = ℓ := by
  refine ⟨pt_apply, rfl, rfl, rfl, fun i t => ?_, ?_, fun _ => rfl⟩
  · show pt (1 + -2 * t) = pt (1 - 2 * t)
    congr 1
    ring
  · rw [support_segment]
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      show pt s 0 ∈ Icc (-1 : ℝ) 1
      rwa [pt_apply]
    · intro hy
      exact ⟨y 0, hy, (eq_pt y).symm⟩

/-- The graphs `kinkGraph` and `arcGraph` of the plane: the first has the three vertices `-3`,
`0`, `3` and three edges, the second the two vertices `-3`, `3` and one edge, the straight
segment from `-3` to `3`; the set `kinkPhi '' ball 0 1` is the open disc of radius `2`. -/
theorem kink_data :
    kinkGraph.V = {-3, 0, 3} ∧ kinkGraph.nE = 3 ∧ kinkGraph.nC = 0 ∧ arcGraph.V = {-3, 3} ∧
      arcGraph.nE = 1 ∧ arcGraph.nC = 0 ∧
      (∀ i t, arcGraph.edge i t = ((-3 + 6 * t : ℝ) : ℂ)) ∧ kinkPhi '' ball 0 1 = ball 0 2 := by
  refine ⟨?_, rfl, rfl, ?_, rfl, rfl, fun _ t => arcEdge_eq t, ?_⟩
  · show range kinkVtx = _
    ext z
    simp only [kinkVtx, Matrix.range_cons, Matrix.range_empty, mem_union, mem_singleton_iff,
      mem_insert_iff, mem_empty_iff_false, or_false]
  · show range arcVtx = _
    ext z
    simp only [arcVtx, Matrix.range_cons, Matrix.range_empty, mem_union, mem_singleton_iff,
      mem_insert_iff, mem_empty_iff_false, or_false]
  · ext y
    rw [mem_kinkPhi_ball, mem_ball_zero_iff]

/-! ### Agreement of two graphs off a set -/

/-- Every graph agrees with itself off every set. -/
theorem agreesOff_refl (S : Set M) (Γ : LabeledManifoldGraph I M Λ τ) : AgreesOff S Γ Γ :=
  agreesOff_self S Γ

/-- Off the whole manifold any two graphs agree: nothing is compared. -/
theorem agreesOff_univ (Γ Γ' : LabeledManifoldGraph I M Λ τ) : AgreesOff univ Γ Γ' :=
  ⟨by simp, by simp, fun _ _ _ h => (h (mem_univ _)).elim⟩

/-- Graphs that agree off a set agree off every larger set. -/
theorem agreesOff_mono {S S' : Set M} {Γ Γ' : LabeledManifoldGraph I M Λ τ}
    (h : AgreesOff S Γ Γ') (hS : S ⊆ S') : AgreesOff S' Γ Γ' := by
  have key : ∀ A A' : Set M, A \ S = A' \ S → A \ S' = A' \ S' := by
    intro A A' hA
    ext x
    constructor
    · rintro ⟨hx, hxS⟩
      exact ⟨(hA.subset ⟨hx, fun h => hxS (hS h)⟩).1, hxS⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨(hA.symm.subset ⟨hx, fun h => hxS (hS h)⟩).1, hxS⟩
  exact ⟨key _ _ h.1, key _ _ h.2.1, fun c s hs hsS => h.2.2 c s hs fun h' => hsS (hS h')⟩

/-- Graphs that agree off the empty set have the same support and the same vertices. -/
theorem agreesOff_empty {Γ Γ' : LabeledManifoldGraph I M Λ τ} (h : AgreesOff ∅ Γ Γ') :
    Γ.support = Γ'.support ∧ Γ.V = Γ'.V := by
  simpa using And.intro h.1 h.2.1

/-- The cell clause of `AgreesOff` reads from the first graph to the second, and away from the
vertices the converse follows: through every point of a cell of the second graph that lies off
`S` and is not a vertex passes a cell of the first graph that runs there along that cell of the
second graph, with the same labels. -/
theorem agreesOff_exists_cell_of_notMem_V {S : Set M} {Γ Γ' : LabeledManifoldGraph I M Λ τ}
    (h : AgreesOff S Γ Γ') (c' : Fin Γ'.nE ⊕ Fin Γ'.nC) {s' : ℝ} (hs' : s' ∈ Γ'.dom c')
    (hS : Γ'.path c' s' ∉ S) (hV : Γ'.path c' s' ∉ Γ'.V) :
    ∃ d, ∃ u ∈ Γ.dom d, Γ.path d u = Γ'.path c' s' ∧ ∃ r, ∃ g : ℝ → ℝ, ∃ δ > 0,
      (if r then StrictAntiOn g (Γ.dom d ∩ Ioo (u - δ) (u + δ))
        else StrictMonoOn g (Γ.dom d ∩ Ioo (u - δ) (u + δ))) ∧
      MapsTo g (Γ.dom d ∩ Ioo (u - δ) (u + δ)) (Γ'.dom c') ∧
      (∀ v ∈ Γ.dom d ∩ Ioo (u - δ) (u + δ), Γ.path d v = Γ'.path c' (g v)) ∧
      ∀ b, Γ'.label c' (b ^^ r) = Γ.label d b := by
  have hx' : Γ'.path c' s' ∈ Γ'.support := Or.inr (mem_iUnion.2 ⟨c', s', hs', rfl⟩)
  have hx : Γ'.path c' s' ∈ Γ.support := (h.1.symm.subset ⟨hx', hS⟩).1
  have hVΓ : Γ'.path c' s' ∉ Γ.V := fun hm => hV (h.2.1.subset ⟨hm, hS⟩).1
  obtain ⟨c, s, hs, hcs⟩ : ∃ c, ∃ s ∈ Γ.dom c, Γ.path c s = Γ'.path c' s' := by
    rcases Γ.exists_of_mem_support_of_notMem hx hVΓ with ⟨i, s, hs, hi⟩ | ⟨k, s, hk⟩
    · exact ⟨.inl i, s, Ioo_subset_Icc_self hs, hi⟩
    · exact ⟨.inr k, s, mem_univ s, hk⟩
  obtain ⟨c'', r, ψ, ε, hε, hmono, hmaps, hpath, hlab⟩ := h.2.2 c s hs (hcs ▸ hS)
  have hsε : s ∈ Γ.dom c ∩ Ioo (s - ε) (s + ε) := ⟨hs, by constructor <;> linarith⟩
  have heq : Γ'.path c'' (ψ s) = Γ'.path c' s' := (hpath s hsε).symm.trans hcs
  have hψ : ψ s ∈ Γ'.dom c'' := hmaps hsε
  have hc : c'' = c' := by
    rcases c'' with i'' | k'' <;> rcases c' with i' | k'
    · have hs'' : s' ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hs'.1 ?_, lt_of_le_of_ne hs'.2 ?_⟩
        · rintro rfl
          exact hV (Γ'.edge_zero_mem i')
        · rintro rfl
          exact hV (Γ'.edge_one_mem i')
      rw [(Γ'.edge_eq_edge hs'' hψ heq.symm).1]
    · exact absurd heq (Γ'.edge_ne_loop i'' k' hψ s')
    · exact absurd heq.symm (Γ'.edge_ne_loop i' k'' hs' (ψ s))
    · rw [(Γ'.loop_eq_loop heq).1]
  subst hc
  exact ⟨c, s, hs, hcs, r, ψ, ε, hε, hmono, hmaps, hpath, hlab⟩

/-- In a Hausdorff manifold, a graph that restricts along `j` to a graph of `M₀` meets the image
of `j` in a closed set, the image of a compact set. So no cell of such a graph runs inside the
image up to an end off the image: if a point of a cell lies off the image, so do the points of
that cell near it. -/
theorem isRestriction_eventually_notMem_range [T2Space M] {j : M₀ → M}
    {T : LabeledManifoldGraph I₀ M₀ Λ τ} {Γ' : LabeledManifoldGraph I M Λ τ}
    (h : IsRestriction j T Γ') (c' : Fin Γ'.nE ⊕ Fin Γ'.nC) {s' : ℝ} (hs' : s' ∈ Γ'.dom c')
    (hS : Γ'.path c' s' ∉ range j) :
    IsClosed (Γ'.support ∩ range j) ∧ ∀ᶠ t in 𝓝[Γ'.dom c'] s', Γ'.path c' t ∉ range j := by
  obtain ⟨e, rfl, -⟩ := h.2.2
  have hcl : IsClosed (Γ'.support ∩ range e.toFun) := by
    rw [h.1]
    exact (T.isCompact_support.image e.isSmoothEmbedding.isEmbedding.continuous).isClosed
  refine ⟨hcl, ?_⟩
  have hcont : ContinuousWithinAt (Γ'.path c') (Γ'.dom c') s' := by
    rcases c' with i' | k'
    · exact Γ'.continuousOn_edge i' s' hs'
    · exact (Γ'.contMDiff_loop k').continuous.continuousWithinAt
  filter_upwards [hcont (hcl.isOpen_compl.mem_nhds fun hm => hS hm.2),
    eventually_mem_nhdsWithin] with t ht hdom hr
  exact ht ⟨Or.inr (mem_iUnion.2 ⟨c', t, hdom, rfl⟩), hr⟩

/-- The converse of the cell clause where `AgreesOff` is used, off the image of a map `j` and
for a graph `Γ'` that restricts along `j` to a graph of `M₀`, in a Hausdorff manifold: if `Γ`
agrees with `Γ'` off the image, then near every point of a cell of `Γ'` off the image, every
point of that cell that is not a vertex lies on a cell of `Γ` that runs there along the cell of
`Γ'`, with the same labels. -/
theorem agreesOff_range_converse [T2Space M] {j : M₀ → M} {T : LabeledManifoldGraph I₀ M₀ Λ τ}
    {Γ Γ' : LabeledManifoldGraph I M Λ τ} (hres : IsRestriction j T Γ')
    (h : AgreesOff (range j) Γ Γ') (c' : Fin Γ'.nE ⊕ Fin Γ'.nC) {s' : ℝ}
    (hs' : s' ∈ Γ'.dom c') (hS : Γ'.path c' s' ∉ range j) :
    ∀ᶠ t' in 𝓝[Γ'.dom c'] s', Γ'.path c' t' ∉ Γ'.V →
      ∃ d, ∃ u ∈ Γ.dom d, Γ.path d u = Γ'.path c' t' ∧ ∃ r, ∃ g : ℝ → ℝ, ∃ δ > 0,
        (if r then StrictAntiOn g (Γ.dom d ∩ Ioo (u - δ) (u + δ))
          else StrictMonoOn g (Γ.dom d ∩ Ioo (u - δ) (u + δ))) ∧
        MapsTo g (Γ.dom d ∩ Ioo (u - δ) (u + δ)) (Γ'.dom c') ∧
        (∀ v ∈ Γ.dom d ∩ Ioo (u - δ) (u + δ), Γ.path d v = Γ'.path c' (g v)) ∧
        ∀ b, Γ'.label c' (b ^^ r) = Γ.label d b := by
  filter_upwards [(isRestriction_eventually_notMem_range hres c' hs' hS).2,
    eventually_mem_nhdsWithin] with t' ht' hdom hV
  exact agreesOff_exists_cell_of_notMem_V h c' hdom ht' hV

/-- The kink and the straight arc in the plane agree off the open disc of radius `2`, each way:
the disc contains the double point and the lobe of the kink.  The kink has the three vertices
`-3`, `0`, `3` and three edges, from `-3` to `0`, from `0` to `0` and from `0` to `3`; the arc
has the two vertices `-3`, `3` and one edge, the straight segment from `-3` to `3`. -/
theorem agreesOff_kinkGraph_arcGraph :
    AgreesOff (ball 0 2) kinkGraph arcGraph ∧ AgreesOff (ball 0 2) arcGraph kinkGraph ∧
      (kinkGraph.V = {-3, 0, 3} ∧ kinkGraph.nE = 3 ∧ kinkGraph.nC = 0 ∧ arcGraph.V = {-3, 3} ∧
        arcGraph.nE = 1 ∧ arcGraph.nC = 0 ∧
        (∀ i t, arcGraph.edge i t = ((-3 + 6 * t : ℝ) : ℂ)) ∧ kinkPhi '' ball 0 1 = ball 0 2) ∧
      kinkGraph.edge (0 : Fin 3) 0 = -3 ∧ kinkGraph.edge (0 : Fin 3) 1 = 0 ∧
      kinkGraph.edge (1 : Fin 3) 0 = 0 ∧ kinkGraph.edge (1 : Fin 3) 1 = 0 ∧
      kinkGraph.edge (2 : Fin 3) 0 = 0 ∧ kinkGraph.edge (2 : Fin 3) 1 = 3 := by
  have h := kinkEdge_end
  have hk := agreesOff_kink_arc
  rw [kink_data.2.2.2.2.2.2.2] at hk
  exact ⟨hk.1, hk.2, kink_data,
    (by simpa [kinkVtx, kinkEndIdx] using h (0, false) : kinkEdge 0 0 = -3),
    (by simpa [kinkVtx, kinkEndIdx] using h (0, true) : kinkEdge 0 1 = 0),
    (by simpa [kinkVtx, kinkEndIdx] using h (1, false) : kinkEdge 1 0 = 0),
    (by simpa [kinkVtx, kinkEndIdx] using h (1, true) : kinkEdge 1 1 = 0),
    (by simpa [kinkVtx, kinkEndIdx] using h (2, false) : kinkEdge 2 0 = 0),
    (by simpa [kinkVtx, kinkEndIdx] using h (2, true) : kinkEdge 2 1 = 3)⟩

/-- The kink and the straight arc do not agree off the empty set: the double point of the kink
is a vertex of the kink and not of the arc. -/
theorem not_agreesOff_empty_kinkGraph_arcGraph : ¬ AgreesOff ∅ kinkGraph arcGraph := by
  intro h
  have h0 := kinkGraph_V_inter_disc
  rw [(agreesOff_empty h).2, arcGraph_V_inter_disc] at h0
  exact singleton_ne_empty _ h0.symm

section Circles

variable (hτ : Function.Involutive τ)

/-- The circles of radii `3/5` and `3` agree with the circle of radius `3` alone off the shrunk
plane, which contains the first circle and does not meet the second. -/
theorem agreesOff_twoCircles_oneCircle (ℓ ℓ' : Λ) (β : ℂ → Λ) :
    AgreesOff (range shrink) (twoCircles hτ ℓ ℓ' β).toLabeledManifoldGraph
      (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β).toLabeledManifoldGraph := by
  refine ⟨?_, rfl, ?_⟩
  · rw [support_twoCircles, support_oneCircle]
    ext y
    constructor
    · rintro ⟨⟨t, rfl⟩ | ⟨t, rfl⟩, hy⟩
      · exact absurd ⟨_, shrink_circ 1 t⟩ hy
      · exact ⟨⟨t, rfl⟩, hy⟩
    · rintro ⟨⟨t, rfl⟩, hy⟩
      exact ⟨Or.inr ⟨t, rfl⟩, hy⟩
  · rintro (i | k) s - hs
    · exact i.elim0
    · change Fin 2 at k
      fin_cases k
      · exact absurd ⟨_, shrink_circ 1 s⟩ hs
      · exact ⟨(.inr (0 : Fin 1) : Fin 0 ⊕ Fin 1), false, id, 1, one_pos, fun _ _ _ _ h => h,
          fun _ _ => mem_univ _, fun t _ => rfl, fun b => by cases b <;> rfl⟩

/-- Conversely the circle of radius `3` alone agrees with the circles of radii `3/5` and `3` off
the shrunk plane. -/
theorem agreesOff_oneCircle_twoCircles (ℓ ℓ' : Λ) (β : ℂ → Λ) :
    AgreesOff (range shrink)
      (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β).toLabeledManifoldGraph
      (twoCircles hτ ℓ ℓ' β).toLabeledManifoldGraph := by
  refine ⟨?_, rfl, ?_⟩
  · rw [support_twoCircles, support_oneCircle]
    ext y
    constructor
    · rintro ⟨⟨t, rfl⟩, hy⟩
      exact ⟨Or.inr ⟨t, rfl⟩, hy⟩
    · rintro ⟨⟨t, rfl⟩ | ⟨t, rfl⟩, hy⟩
      · exact absurd ⟨_, shrink_circ 1 t⟩ hy
      · exact ⟨⟨t, rfl⟩, hy⟩
  · rintro (i | k) s - -
    · exact i.elim0
    · exact ⟨(.inr (1 : Fin 2) : Fin 0 ⊕ Fin 2), false, id, 1, one_pos, fun _ _ _ _ h => h,
        fun _ _ => mem_univ _, fun t _ => rfl, fun b => by cases b <;> rfl⟩

/-- The two circles do not agree with the circle of radius `3` alone off the empty set: the
circle of radius `3/5` is a part of the first graph only. -/
theorem not_agreesOff_empty_twoCircles_oneCircle (ℓ ℓ' : Λ) (β : ℂ → Λ) :
    ¬ AgreesOff ∅ (twoCircles hτ ℓ ℓ' β).toLabeledManifoldGraph
      (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β).toLabeledManifoldGraph := by
  intro h
  have hmem : circ (3 / 5) 1 0 ∈ (twoCircles hτ ℓ ℓ' β).support := by
    rw [support_twoCircles]
    exact Or.inl ⟨0, rfl⟩
  rw [(agreesOff_empty h).1, support_oneCircle] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hn := congrArg norm ht
  rw [norm_circ, norm_circ] at hn
  norm_num at hn

/-- The circle example in full. The graph `twoCircles` has no vertex, no edge and two loops, the
round circles of radii `3/5` and `3` about the origin, labelled `ℓ` and `ℓ'` along the
counterclockwise direction; the graph `oneCircle` of radius `3` has no vertex, no edge and one
loop, the round circle of radius `3`, labelled `ℓ'` along that direction; the map `shrink` is
`z ↦ z / √(1 + |z|²)`, with image the open unit disc.  Off that disc the two graphs agree, each
way. -/
theorem agreesOff_ball_twoCircles_oneCircle (ℓ ℓ' : Λ) (β : ℂ → Λ) :
    ((∀ z : ℂ, shrink z = (√(1 + ‖z‖ ^ 2))⁻¹ • z) ∧ range shrink = ball 0 1) ∧
      ((twoCircles hτ ℓ ℓ' β).V = ∅ ∧ (twoCircles hτ ℓ ℓ' β).nE = 0 ∧
        (twoCircles hτ ℓ ℓ' β).nC = 2 ∧
        (twoCircles hτ ℓ ℓ' β).support = sphere 0 (3 / 5) ∪ sphere 0 3 ∧
        (twoCircles hτ ℓ ℓ' β).label (.inr (0 : Fin 2)) true = ℓ ∧
        (twoCircles hτ ℓ ℓ' β).label (.inr (1 : Fin 2)) true = ℓ') ∧
      ((oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β).V = ∅ ∧
        (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β).nE = 0 ∧
        (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β).nC = 1 ∧
        (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β).support = sphere 0 3 ∧
        ∀ k, (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β).label (.inr k) true = ℓ') ∧
      AgreesOff (ball 0 1) (twoCircles hτ ℓ ℓ' β).toLabeledManifoldGraph
        (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β).toLabeledManifoldGraph ∧
      AgreesOff (ball 0 1) (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β).toLabeledManifoldGraph
        (twoCircles hτ ℓ ℓ' β).toLabeledManifoldGraph := by
  have h1 := oneCircle_data hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β
  refine ⟨shrink_data, twoCircles_data hτ ℓ ℓ' β,
    ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, fun k => (h1.2.2.2.2.2 k).1⟩, ?_, ?_⟩
  · rw [← shrink_data.2]
    exact agreesOff_twoCircles_oneCircle hτ ℓ ℓ' β
  · rw [← shrink_data.2]
    exact agreesOff_oneCircle_twoCircles hτ ℓ ℓ' β

/-- The circle of radius `3` alone does not agree with the two circles off the empty set either:
the second graph has a circle that the first has not. -/
theorem not_agreesOff_empty_oneCircle_twoCircles (ℓ ℓ' : Λ) (β : ℂ → Λ) :
    ¬ AgreesOff ∅ (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β).toLabeledManifoldGraph
      (twoCircles hτ ℓ ℓ' β).toLabeledManifoldGraph := by
  intro h
  have hmem : circ (3 / 5) 1 0 ∈ (twoCircles hτ ℓ ℓ' β).support := by
    rw [support_twoCircles]
    exact Or.inl ⟨0, rfl⟩
  rw [← (agreesOff_empty h).1, support_oneCircle] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hn := congrArg norm ht
  rw [norm_circ, norm_circ] at hn
  norm_num at hn

/-- A circle run counterclockwise and labelled `ℓ` along that direction agrees, off the empty
set, with the same circle run clockwise and labelled `τ ℓ` along that direction: the two have the
same label on each of the two orientations of the circle. -/
theorem agreesOff_oneCircle_reversed (ρ : ℝ) (hρ : 0 < ρ) (ℓ : Λ) (β : ℂ → Λ) :
    AgreesOff ∅ (oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ β).toLabeledManifoldGraph
      (oneCircle hτ ρ hρ (-1) (Or.inr rfl) (τ ℓ) β).toLabeledManifoldGraph := by
  refine ⟨?_, rfl, ?_⟩
  · rw [support_oneCircle, support_oneCircle]
    congr 1
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by rw [circ_neg, neg_neg]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨-t, (circ_neg ρ 1 t).symm⟩
  · rintro (i | k) s - -
    · exact i.elim0
    · refine ⟨(.inr (0 : Fin 1) : Fin 0 ⊕ Fin 1), true, Neg.neg, 1, one_pos,
        fun _ _ _ _ h => neg_lt_neg h, fun _ _ => mem_univ _, fun t _ => ?_, fun b => ?_⟩
      · exact (by rw [circ_neg, neg_neg] : circ ρ 1 t = circ ρ (-1) (-t))
      · cases b
        · rfl
        · exact hτ ℓ

/-- The circle of radius `3` without orientation, labelled `0` both ways, does not agree off the
empty set with the same circle oriented counterclockwise, labelled `1` along that direction and
`-1` against it: the labels differ. -/
theorem not_agreesOff_oneCircle_of_label_ne :
    ¬ AgreesOff ∅
      (oneCircle (neg_neg : Function.Involutive (Neg.neg : SignType → SignType)) 3 (by norm_num)
        1 (Or.inl rfl) 0 fun _ => 0).toLabeledManifoldGraph
      (oneCircle neg_neg 3 (by norm_num) 1 (Or.inl rfl) 1 fun _ => 0).toLabeledManifoldGraph := by
  rintro ⟨-, -, h⟩
  obtain ⟨c', r, ψ, ε, -, -, -, -, hl⟩ :=
    h (.inr (0 : Fin 1)) 0 (mem_univ _) (notMem_empty _)
  rcases c' with i | k
  · exact i.elim0
  · have h1 : cond (true ^^ r) (1 : SignType) (-1) = 0 := hl true
    cases r <;> exact absurd h1 (by decide)

end Circles

/-! ### Reduction rules -/

/-- The loop rule in the plane: the circle of radius `3/4`, labelled `ℓ` along the
counterclockwise direction, is replaced by `δ` times the empty graph.  The plane has no boundary,
so neither side has external vertices. -/
noncomputable def loopRule (hτ : Function.Involutive τ) (ℓ : Λ) (R : Type*) [Zero R] (δ : R) :
    ReductionRule 𝓘(ℝ, ℂ) ℂ τ R where
  B := ∅
  β := fun _ => ℓ
  lhs := oneCircle hτ (3 / 4) (by norm_num) 1 (Or.inl rfl) ℓ _
  rhs := Finsupp.single (Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _)) δ

/-- A rule in the half-line `[0, ∞)` with an external vertex: the arc from `1` to the boundary
point `0`, labelled `ℓ` on the orientation that points to the boundary, is replaced by `r` times
itself.  Both sides have the external vertex `0`, with the outward label `ℓ`. -/
noncomputable def arcRule (hτ : Function.Involutive τ) (ℓ : Λ) (R : Type*) [Zero R] (r : R) :
    ReductionRule (𝓡∂ 1) (EuclideanHalfSpace 1) τ R where
  B := {hpt 0}
  β := fun _ => ℓ
  lhs := halfArc hτ ℓ
  rhs := Finsupp.single (Quot.mk _ (halfArc hτ ℓ)) r

/-- A rule in the plane with two graphs on its right side: the circle of radius `3/4` is replaced
by `a` times the empty graph plus `b` times itself. -/
noncomputable def loopSplitRule (hτ : Function.Involutive τ) (ℓ : Λ) (R : Type*)
    [AddCommMonoid R] (a b : R) : ReductionRule 𝓘(ℝ, ℂ) ℂ τ R where
  B := ∅
  β := fun _ => ℓ
  lhs := oneCircle hτ (3 / 4) (by norm_num) 1 (Or.inl rfl) ℓ _
  rhs := Finsupp.single (Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _)) a +
    Finsupp.single (Quot.mk _ (oneCircle hτ (3 / 4) (by norm_num) 1 (Or.inl rfl) ℓ _)) b

/-- The loop rule in full: no external vertex; on the left side the graph with no vertex, no edge
and one loop, the round circle of radius `3/4` about the origin, labelled `ℓ` along the
counterclockwise direction and `τ ℓ` against it; on the right side `δ` times the class of a graph
without points. -/
theorem loopRule_data (hτ : Function.Involutive τ) (ℓ : Λ) (R : Type*) [Zero R] (δ : R) :
    (loopRule hτ ℓ R δ).B = ∅ ∧ (loopRule hτ ℓ R δ).lhs.V = ∅ ∧
      (loopRule hτ ℓ R δ).lhs.nE = 0 ∧ (loopRule hτ ℓ R δ).lhs.nC = 1 ∧
      (loopRule hτ ℓ R δ).lhs.support = sphere 0 (3 / 4) ∧
      (∀ k, (loopRule hτ ℓ R δ).lhs.label (.inr k) true = ℓ ∧
        (loopRule hτ ℓ R δ).lhs.label (.inr k) false = τ ℓ) ∧
      ∃ T : WithBoundary 𝓘(ℝ, ℂ) ℂ τ (loopRule hτ ℓ R δ).B (loopRule hτ ℓ R δ).β,
        T.support = ∅ ∧ (loopRule hτ ℓ R δ).rhs = Finsupp.single (Quot.mk _ T) δ := by
  have h1 := oneCircle_data hτ (3 / 4) (by norm_num) 1 (Or.inl rfl) ℓ fun _ => ℓ
  exact ⟨rfl, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2,
    WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _, empty_data hτ _, rfl⟩

/-- The arc rule in full: the half-line `[0, ∞)` with `hpt s` its point of coordinate `s ≥ 0`;
one external vertex, the boundary point `0`, with outward label `ℓ`; on the left side the graph
with the two vertices of coordinates `1` and `0` and one edge, run from the first to the second
and labelled `ℓ` along that direction and `τ ℓ` against it, whose points are the points of
coordinate in `[0, 1]`; on the right side `r` times the class of the same graph. -/
theorem arcRule_data (hτ : Function.Involutive τ) (ℓ : Λ) (R : Type*) [Zero R] (r : R) :
    (∀ s : ℝ, 0 ≤ s → (hpt s).1 0 = s) ∧ (arcRule hτ ℓ R r).B = {hpt 0} ∧
      (arcRule hτ ℓ R r).β (hpt 0) = ℓ ∧ (arcRule hτ ℓ R r).lhs.V = {hpt 1, hpt 0} ∧
      (arcRule hτ ℓ R r).lhs.nE = 1 ∧ (arcRule hτ ℓ R r).lhs.nC = 0 ∧
      (∀ i t, (arcRule hτ ℓ R r).lhs.edge i t = hpt (1 - t)) ∧
      (arcRule hτ ℓ R r).lhs.support = {x | x.1 0 ≤ 1} ∧
      (∀ i, (arcRule hτ ℓ R r).lhs.label (.inl i) true = ℓ ∧
        (arcRule hτ ℓ R r).lhs.label (.inl i) false = τ ℓ) ∧
      (arcRule hτ ℓ R r).rhs = Finsupp.single (Quot.mk _ (arcRule hτ ℓ R r).lhs) r := by
  have h1 := halfArc_data hτ ℓ
  exact ⟨h1.1, rfl, rfl, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2, rfl⟩

/-- The external vertices of the arc rule are the boundary point `0` alone, those of the loop
rule are none. -/
theorem extVertices_arcRule_loopRule (hτ : Function.Involutive τ) (ℓ : Λ) (R : Type*) [Zero R]
    (r : R) : (arcRule hτ ℓ R r).lhs.extVertices = {hpt 0} ∧
      (loopRule hτ ℓ R r).lhs.extVertices = ∅ :=
  ⟨(halfArc hτ ℓ).ext_eq, empty_inter _⟩

/-- In a rule, every graph that the right side may contain has the external vertices of the graph
on the left side. -/
theorem extVertices_eq_lhs {R : Type*} [Zero R] (S : ReductionRule I₀ M₀ τ R)
    (T : WithBoundary I₀ M₀ τ S.B S.β) : T.extVertices = S.lhs.extVertices :=
  T.ext_eq.trans S.lhs.ext_eq.symm

/-- Over a ring `R` the right side of a rule is, as in the source, a combination `∑ rᵢ Tᵢ` of
finitely many graphs of the manifold of the rule with coefficients in `R`, each graph with the
external vertices of the graph on the left side. -/
theorem rhs_eq_sum_smul {R : Type*} [Ring R] (S : ReductionRule I₀ M₀ τ R) :
    ∃ (k : ℕ) (r : Fin k → R) (T : Fin k → WithBoundary I₀ M₀ τ S.B S.β),
      S.rhs = ∑ i, r i • Finsupp.single (Quot.mk _ (T i)) (1 : R) ∧
        ∀ i, (T i).extVertices = S.lhs.extVertices := by
  classical
  let e := S.rhs.support.equivFin
  refine ⟨S.rhs.support.card, fun i => S.rhs (e.symm i), fun i => (e.symm i).1.out, ?_,
    fun i => extVertices_eq_lhs S _⟩
  simp only [Quot.out_eq, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Fintype.sum_equiv e.symm (fun i => Finsupp.single (e.symm i).1 (S.rhs (e.symm i).1))
    (fun a : S.rhs.support => Finsupp.single a.1 (S.rhs a.1)) (fun _ => rfl),
    Finset.sum_coe_sort S.rhs.support (fun a => Finsupp.single a (S.rhs a))]
  exact (Finsupp.sum_single S.rhs).symm

/-- In a rule, at a common external vertex, an edge of a graph of the right side that ends there
and the edge of the left side that ends there carry the same label on the orientation that points
to the vertex. -/
theorem outward_label_eq_lhs {R : Type*} [Zero R] (S : ReductionRule I₀ M₀ τ R)
    (T : WithBoundary I₀ M₀ τ S.B S.β) (p : Fin S.lhs.nE × Bool) (q : Fin T.nE × Bool)
    (hp : S.lhs.edge p.1 (if p.2 then 1 else 0) ∈ S.B)
    (hq : T.edge q.1 (if q.2 then 1 else 0) = S.lhs.edge p.1 (if p.2 then 1 else 0)) :
    T.label (.inl q.1) q.2 = S.lhs.label (.inl p.1) p.2 := by
  rw [T.label_outward q.1 q.2 (hq ▸ hp), S.lhs.label_outward p.1 p.2 hp, hq]

/-- The arc in the half-line whose orientation towards the boundary point is labelled `1` and the
same arc with that orientation labelled `-1` are not the left side and a graph of the right side
of one rule: their labels at the common external vertex differ. -/
theorem not_exists_rule_of_label_ne {R : Type*} [Zero R] :
    ¬ ∃ S : ReductionRule (𝓡∂ 1) (EuclideanHalfSpace 1) (Neg.neg : SignType → SignType) R,
      S.lhs.toLabeledManifoldGraph = (halfArc neg_neg 1).toLabeledManifoldGraph ∧
        ∃ T : WithBoundary (𝓡∂ 1) (EuclideanHalfSpace 1) Neg.neg S.B S.β,
          T.toLabeledManifoldGraph = (halfArc neg_neg (-1)).toLabeledManifoldGraph := by
  rintro ⟨⟨B, β, ⟨Γ, hext, hlab⟩, _⟩, hΓ, ⟨Δ, _, hlab'⟩, hΔ⟩
  dsimp only at hΓ hΔ hlab'
  subst hΓ hΔ
  have hB : B = {hpt 0} := hext.symm.trans (halfArc neg_neg 1).ext_eq
  subst hB
  have h1 : (1 : SignType) = β (hpt 0) := by
    have h := hlab (0 : Fin 1) true (by simpa using halfArc_edge_one neg_neg 1 (0 : Fin 1))
    rwa [show (halfArc neg_neg (1 : SignType)).edge (0 : Fin 1) (if true then 1 else 0) = hpt 0
      from halfArc_edge_one neg_neg 1 (0 : Fin 1)] at h
  have h2 : (-1 : SignType) = β (hpt 0) := by
    have h := hlab' (0 : Fin 1) true (by simpa using halfArc_edge_one neg_neg (-1) (0 : Fin 1))
    rwa [show (halfArc neg_neg (-1 : SignType)).edge (0 : Fin 1) (if true then 1 else 0) = hpt 0
      from halfArc_edge_one neg_neg (-1) (0 : Fin 1)] at h
  exact absurd (h1.trans h2.symm) (by decide)

/-- A rule need have no external vertex: some rule in the plane has none, with a circle on its
left side. -/
theorem exists_rule_without_extVertices :
    ∃ S : ReductionRule 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) ℕ, S.B = ∅ ∧ S.lhs.nC = 1 :=
  ⟨loopRule (fun _ => rfl) () ℕ 1, rfl, rfl⟩

/-- The left side may recur on the right: some rule in the plane has its left side there with
coefficient `1`. -/
theorem exists_rule_lhs_recurs :
    ∃ S : ReductionRule 𝓘(ℝ, ℂ) ℂ (id : Unit → Unit) ℕ, S.rhs (Quot.mk _ S.lhs) = 1 :=
  ⟨⟨∅, fun _ => (), WithBoundary.empty 𝓘(ℝ, ℂ) ℂ (fun _ => rfl) _,
    Finsupp.single (Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ (fun _ => rfl) _)) 1⟩,
    Finsupp.single_eq_same⟩

/-- No rule has the arc in the half-line on its left side and, among the graphs that its right
side may contain, a graph without vertices: the arc has an external vertex. -/
theorem not_exists_rule_of_extVertices_ne (hτ : Function.Involutive τ) (ℓ : Λ) {R : Type*}
    [Zero R] :
    ¬ ∃ S : ReductionRule (𝓡∂ 1) (EuclideanHalfSpace 1) τ R, S.lhs.V = (halfArc hτ ℓ).V ∧
      ∃ T : WithBoundary (𝓡∂ 1) (EuclideanHalfSpace 1) τ S.B S.β, T.V = ∅ := by
  rintro ⟨S, hS, T, hT⟩
  have h := (extVertices_eq_lhs S T).symm
  rw [ManifoldGraph.extVertices, ManifoldGraph.extVertices, hS, hT, empty_inter] at h
  exact singleton_ne_empty _ ((halfArc hτ ℓ).ext_eq.symm.trans h)

/-- The external vertices of a rule lie on the boundary of the manifold of the rule, where both
of its sides end. -/
theorem rule_extVertices_subset_boundary {R : Type*} [Zero R] (S : ReductionRule I₀ M₀ τ R) :
    S.B ⊆ I₀.boundary M₀ := fun _ hx => (S.lhs.ext_eq.symm ▸ hx).2

/-! ### Induced reductions -/

/-- A graph in a manifold whose points are closed restricts to itself along the identity. -/
theorem isRestriction_id [T1Space M] [IsManifold I ∞ M] (Γ : LabeledManifoldGraph I M Λ τ) :
    IsRestriction id Γ Γ :=
  ⟨by simp, by simp, Embedding.refl Γ, rfl, rfl⟩

section Induced

variable [FiniteDimensional ℝ E] {R : Type*} [AddCommMonoid R]

/-- The constant isotopy shows that a labelled graph is isotopic to itself. -/
theorem labeled_isotopic_refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {Λ : Type*} {τ : Λ → Λ} (Γ : LabeledManifoldGraph I M Λ τ) :
    Γ.Isotopic Γ :=
  ⟨{ toFun := fun _ => Homeomorph.refl M
     continuous_uncurry := continuous_snd
     toFun_zero := rfl
     fix_boundary := fun _ _ _ => rfl
     image_V := image_id _
     σ := Equiv.refl _
     rev := fun _ => false
     reparam := fun _ => ⟨id, strictMono_id.strictMonoOn _, image_id _, fun _ _ => rfl⟩ },
    fun _ _ => by simp⟩

/-- What is induced along an embedding is induced. -/
theorem induces_of_inducesAlong {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {Λ : Type*} {τ : Λ → Λ} {R : Type*} [AddCommMonoid R] {S : ReductionRule I₀ M₀ τ R}
    {φ : OrientationFlavor} {o₀ : φ.Data I₀ M₀} {o : φ.Data I M} {B : Set M} {β : M → Λ}
    {Γ : WithBoundary I M τ B β} {Y : LinearManifoldGraph I M τ R B β} {j : M₀ → M}
    (h : S.InducesAlong φ o₀ o j Γ Y) : S.Induces φ o₀ o Γ Y :=
  ⟨S.lhs, Γ, j, labeled_isotopic_refl _, labeled_isotopic_refl _, h⟩

/-- The constant isotopy, with its end named. -/
theorem labeled_isotopic_refl_end {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {Λ : Type*} {τ : Λ → Λ} (Γ : LabeledManifoldGraph I M Λ τ) :
    ∃ i : Γ.Isotopy Γ.toManifoldGraph, i.toFun 1 = Homeomorph.refl M ∧
      ∀ c b, Γ.label (i.σ c) (b ^^ i.rev c) = Γ.label c b :=
  ⟨{ toFun := fun _ => Homeomorph.refl M
     continuous_uncurry := continuous_snd
     toFun_zero := rfl
     fix_boundary := fun _ _ _ => rfl
     image_V := image_id _
     σ := Equiv.refl _
     rev := fun _ => false
     reparam := fun _ => ⟨id, strictMono_id.strictMonoOn _, image_id _, fun _ _ => rfl⟩ },
    rfl, fun _ _ => by simp⟩

/-- An isotopy carries loops to loops and edges to edges. -/
theorem isotopy_isLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {Γ Γ' : ManifoldGraph I M} (h : Γ.Isotopy Γ')
    (c : Fin Γ.nE ⊕ Fin Γ.nC) : (h.σ c).isLeft = c.isLeft := by
  obtain ⟨φ, hφ, him, -⟩ := h.reparam c
  generalize h.σ c = c' at him
  rcases c with i | k <;> rcases c' with i' | k'
  · rfl
  · exfalso
    have hd : φ '' Icc (0 : ℝ) 1 = univ := him
    obtain ⟨x, hx, hxe⟩ := hd.symm.subset (mem_univ (max (φ 0) (φ 1) + 1))
    have hle : φ x ≤ max (φ 0) (φ 1) := by
      cases hr : h.rev (.inl i) <;> rw [hr] at hφ
      · exact le_max_of_le_right (hφ.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2)
      · exact le_max_of_le_left (hφ.antitoneOn (left_mem_Icc.2 zero_le_one) hx hx.1)
    linarith
  · exfalso
    have hd : φ '' univ = Icc (0 : ℝ) 1 := him
    obtain ⟨x, -, hxe⟩ := hd.symm.subset (right_mem_Icc.2 zero_le_one)
    have h1 : φ (x + 1) ≤ 1 := (hd.subset ⟨x + 1, trivial, rfl⟩).2
    have h2 : φ (x - 1) ≤ 1 := (hd.subset ⟨x - 1, trivial, rfl⟩).2
    cases hr : h.rev (.inr k) <;> rw [hr] at hφ
    · exact absurd (hφ (mem_univ x) (mem_univ (x + 1)) (lt_add_one x)) (by rw [hxe]; linarith)
    · exact absurd (hφ (mem_univ (x - 1)) (mem_univ x) (sub_one_lt x)) (by rw [hxe]; linarith)
  · rfl

/-- Every rule induces itself: along the identity of its manifold, whose points are assumed
closed, the graph on the left side reduces to the right side, in the oriented and in the
unoriented setting. -/
theorem induces_self [T1Space M₀] [IsManifold I₀ ∞ M₀] (S : ReductionRule I₀ M₀ τ R)
    (φ : OrientationFlavor) (o : φ.Data I₀ M₀) : S.Induces φ o o S.lhs S.rhs := by
  refine induces_of_inducesAlong (j := id) ⟨Manifold.IsSmoothEmbedding.id, isRestriction_id _, ⟨Embedding.refl _, rfl, ?_⟩,
    id, fun c _ => ?_, Finsupp.mapDomain_id.symm⟩
  · cases φ with
    | oriented =>
      intro x
      refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, by rw [Orientation.map_refl]; rfl⟩
      have hd : mfderiv I₀ I₀ (Embedding.refl S.lhs.toLabeledManifoldGraph).toFun x =
          ContinuousLinearMap.id ℝ (TangentSpace I₀ x) := mfderiv_id
      rw [hd]
      rfl
    | unoriented => trivial
  · obtain ⟨T, rfl⟩ := Quot.exists_rep c
    exact ⟨T, T, rfl, rfl, isRestriction_id _, by rw [range_id]; exact agreesOff_univ _ _⟩

/-- The loop rule, applied through the map that shrinks the plane onto the open unit disc,
reduces the two circles of radii `3/5` and `3` to `δ` times the circle of radius `3`: the inner
circle, the image of the circle of the rule, is erased and the outer one is kept. -/
theorem loopRule_induces (hτ : Function.Involutive τ) (ℓ ℓ' : Λ) (β : ℂ → Λ) (δ : R) :
    (loopRule hτ ℓ R δ).Induces .unoriented PUnit.unit PUnit.unit (twoCircles hτ ℓ ℓ' β)
      (Finsupp.single (Quot.mk _ (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β)) δ) := by
  refine induces_of_inducesAlong (j := shrink) ⟨isSmoothEmbedding_shrink,
    ⟨support_twoCircles_inter_range_shrink hτ ℓ ℓ' ℓ β _, ?_, shrinkEmbedding hτ ℓ ℓ' β _, rfl,
      rfl⟩,
    ⟨shrinkEmbedding hτ ℓ ℓ' β _, rfl, trivial⟩,
    fun _ => Quot.mk _ (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β), fun c hc => ?_,
    (Finsupp.mapDomain_single
      (f := fun _ => Quot.mk _ (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β))).symm⟩
  · show (∅ ∩ range shrink) \ _ = shrink '' (∅ \ _)
    simp
  · have hc' : Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _) = c := by
      by_contra hne
      exact hc (Finsupp.single_eq_of_ne' hne)
    refine ⟨WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _, oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β,
      hc', rfl,
      ⟨?_, ?_, Embedding.ofCells shrink isSmoothEmbedding_shrink ?_ (W := ∅) isOpen_empty ?_ ?_,
        rfl, rfl⟩, agreesOff_twoCircles_oneCircle hτ ℓ ℓ' β⟩
    · rw [support_oneCircle, WithBoundary.support_empty, image_empty]
      ext y
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨t, rfl⟩
      exact circ_three_notMem_range_shrink 1 t
    · show (∅ ∩ range shrink) \ _ = shrink '' (∅ \ _)
      simp
    · rw [WithBoundary.support_empty]
      exact mapsTo_empty _ _
    · rw [WithBoundary.support_empty]
      simp
    · rintro (i | i) <;> exact i.elim0

/-- The rule with two graphs on its right side, applied through the map that shrinks the plane
onto the open unit disc, reduces the two circles of radii `3/5` and `3` to `a` times the circle of
radius `3` plus `b` times the two circles: in the first graph the inner circle is erased, in the
second it is kept. -/
theorem loopSplitRule_induces (hτ : Function.Involutive τ) (ℓ ℓ' : Λ) (β : ℂ → Λ) (a b : R) :
    (loopSplitRule hτ ℓ R a b).Induces .unoriented PUnit.unit PUnit.unit (twoCircles hτ ℓ ℓ' β)
      (Finsupp.single (Quot.mk _ (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β)) a +
        Finsupp.single (Quot.mk _ (twoCircles hτ ℓ ℓ' β)) b) := by
  classical
  have hres : IsRestriction shrink
      (oneCircle hτ (3 / 4) (by norm_num) 1 (Or.inl rfl) ℓ fun _ => ℓ).toLabeledManifoldGraph
      (twoCircles hτ ℓ ℓ' β).toLabeledManifoldGraph := by
    refine ⟨support_twoCircles_inter_range_shrink hτ ℓ ℓ' ℓ β _, ?_, shrinkEmbedding hτ ℓ ℓ' β _,
      rfl, rfl⟩
    show (∅ ∩ range shrink) \ _ = shrink '' (∅ \ _)
    simp
  have hne : (Quot.mk _ (oneCircle hτ (3 / 4) (by norm_num) 1 (Or.inl rfl) ℓ fun _ => ℓ) :
      Quot fun Δ Δ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ (fun _ => ℓ) ↦
        Δ.Isotopic Δ'.toLabeledManifoldGraph) ≠
      Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _) := by
    intro h
    have h0 := WithBoundary.support_eq_empty_of_quot_eq h rfl rfl rfl
    rw [support_oneCircle] at h0
    exact (range_nonempty _).ne_empty h0
  let ρ : (Quot fun Δ Δ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ (fun _ => ℓ) ↦
      Δ.Isotopic Δ'.toLabeledManifoldGraph) →
      Quot fun Δ Δ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ β ↦ Δ.Isotopic Δ'.toLabeledManifoldGraph :=
    fun c => if c = Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _) then
      Quot.mk _ (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β)
    else Quot.mk _ (twoCircles hτ ℓ ℓ' β)
  have key : ∀ {α : Type _} (x y c : α) (a b : R),
      (Finsupp.single x a + Finsupp.single y b) c ≠ 0 → x = c ∨ y = c := by
    intro α x y c a b h
    by_contra hcon
    rw [not_or] at hcon
    exact h (by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' hcon.1,
      Finsupp.single_eq_of_ne' hcon.2, add_zero])
  refine induces_of_inducesAlong (j := shrink) ⟨isSmoothEmbedding_shrink, hres,
    ⟨shrinkEmbedding hτ ℓ ℓ' β _, rfl, trivial⟩, ρ, fun c hc => ?_, ?_⟩
  · rcases key _ _ c a b hc with h1 | h2
    · subst h1
      refine ⟨WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _,
        oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β, rfl, (if_pos rfl).symm,
        ⟨?_, ?_, Embedding.ofCells shrink isSmoothEmbedding_shrink ?_ (W := ∅) isOpen_empty ?_ ?_,
          rfl, rfl⟩, agreesOff_twoCircles_oneCircle hτ ℓ ℓ' β⟩
      · rw [support_oneCircle, WithBoundary.support_empty, image_empty]
        ext y
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨t, rfl⟩
        exact circ_three_notMem_range_shrink 1 t
      · show (∅ ∩ range shrink) \ _ = shrink '' (∅ \ _)
        simp
      · rw [WithBoundary.support_empty]
        exact mapsTo_empty _ _
      · rw [WithBoundary.support_empty]
        simp
      · rintro (i | i) <;> exact i.elim0
    · subst h2
      exact ⟨_, twoCircles hτ ℓ ℓ' β, rfl, (if_neg hne).symm, hres, agreesOff_refl _ _⟩
  · show _ = Finsupp.mapDomain ρ (Finsupp.single _ a + Finsupp.single _ b)
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    show _ = Finsupp.single (if _ = _ then _ else _) a +
      Finsupp.single (if _ = _ then _ else _) b
    rw [if_pos rfl, if_neg hne]

/-- The right side of a rule is a combination of graphs up to isotopy: in the rule with two graphs
on its right side, the coefficient of the round circle of any radius `ρ > 0`, labelled `ℓ` along
the counterclockwise direction, is `b`, the coefficient of the circle of radius `3/4`, and the
coefficient of the empty graph is `a`. -/
theorem loopSplitRule_rhs_apply (hτ : Function.Involutive τ) (ℓ : Λ) (a b : R) (ρ : ℝ)
    (hρ : 0 < ρ) :
    (loopSplitRule hτ ℓ R a b).rhs (Quot.mk _ (oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ _)) = b ∧
      (loopSplitRule hτ ℓ R a b).rhs (Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _)) = a := by
  have hne : (Quot.mk _ (oneCircle hτ (3 / 4) (by norm_num) 1 (Or.inl rfl) ℓ fun _ => ℓ) :
      Quot fun Δ Δ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ (fun _ => ℓ) ↦
        Δ.Isotopic Δ'.toLabeledManifoldGraph) ≠
      Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _) := by
    intro h
    have h0 := WithBoundary.support_eq_empty_of_quot_eq h rfl rfl rfl
    rw [support_oneCircle] at h0
    exact (range_nonempty _).ne_empty h0
  have hcl : (Quot.mk _ (oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ fun _ => ℓ) :
      Quot fun Δ Δ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ (fun _ => ℓ) ↦
        Δ.Isotopic Δ'.toLabeledManifoldGraph) =
      Quot.mk _ (oneCircle hτ (3 / 4) (by norm_num) 1 (Or.inl rfl) ℓ fun _ => ℓ) :=
    Quot.sound (oneCircle_isotopic hτ hρ (by norm_num) 1 (Or.inl rfl) ℓ _)
  constructor
  · show (Finsupp.single _ a + Finsupp.single _ b : _ →₀ R)
      (Quot.mk _ (oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ fun _ => ℓ)) = b
    rw [hcl, Finsupp.add_apply, Finsupp.single_eq_of_ne' hne.symm, Finsupp.single_eq_same,
      zero_add]
  · show (Finsupp.single _ a + Finsupp.single _ b : _ →₀ R)
      (Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ fun _ => ℓ)) = a
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne, add_zero]

/-- The result of an induced reduction is a combination of graphs up to isotopy: the loop rule,
applied through the map that shrinks the plane onto the open unit disc, reduces the two circles of
radii `3/5` and `3` to `δ` times the round circle of any radius `ρ > 0` labelled `ℓ'` along the
counterclockwise direction. -/
theorem loopRule_induces_of_radius (hτ : Function.Involutive τ) (ℓ ℓ' : Λ) (β : ℂ → Λ) (δ : R)
    (ρ : ℝ) (hρ : 0 < ρ) :
    (loopRule hτ ℓ R δ).Induces .unoriented PUnit.unit PUnit.unit (twoCircles hτ ℓ ℓ' β)
      (Finsupp.single (Quot.mk _ (oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ' β)) δ) := by
  rw [show (Quot.mk _ (oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ' β) :
      Quot fun Δ Δ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ β ↦ Δ.Isotopic Δ'.toLabeledManifoldGraph) =
      Quot.mk _ (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ' β) from
    Quot.sound (oneCircle_isotopic hτ hρ (by norm_num) 1 (Or.inl rfl) ℓ' β)]
  exact loopRule_induces hτ ℓ ℓ' β δ

/-- The arc rule, applied through the inclusion of the half-line in the line, reduces the segment
from `1` to `-1` to `r` times itself.  The segment meets the closed half-line in the image of the
arc, and the image of the external vertex of the arc is not a vertex of the segment, which runs
through it.  Here `pt s` is the point of the line of coordinate `s`, the inclusion carries the
point of coordinate `s ≥ 0` to the point of coordinate `s`, and the segment has the two vertices
of coordinates `1` and `-1` and one edge, run from the first to the second and labelled `ℓ` along
that direction; its points are the points of coordinate in `[-1, 1]`. -/
theorem arcRule_induces (hτ : Function.Involutive τ) (ℓ : Λ)
    (β : EuclideanSpace ℝ (Fin 1) → Λ) (r : R) :
    (arcRule hτ ℓ R r).Induces .unoriented PUnit.unit PUnit.unit (segment hτ ℓ β)
        (Finsupp.single (Quot.mk _ (segment hτ ℓ β)) r) ∧
      (𝓡∂ 1) (hpt 0) ∉ (segment hτ ℓ β).V ∧ (∀ s : ℝ, 0 ≤ s → (𝓡∂ 1) (hpt s) = pt s) ∧
      (∀ s : ℝ, pt s 0 = s) ∧ (segment hτ ℓ β).V = {pt 1, pt (-1)} ∧ (segment hτ ℓ β).nE = 1 ∧
      (segment hτ ℓ β).nC = 0 ∧ (∀ i t, (segment hτ ℓ β).edge i t = pt (1 - 2 * t)) ∧
      (segment hτ ℓ β).support = {y | y 0 ∈ Icc (-1 : ℝ) 1} ∧
      ∀ i, (segment hτ ℓ β).label (.inl i) true = ℓ := by
  have hres : IsRestriction (𝓡∂ 1) (halfArc hτ ℓ).toLabeledManifoldGraph
      (segment hτ ℓ β).toLabeledManifoldGraph :=
    ⟨support_segment_inter_range hτ ℓ ℓ β, V_segment_inter_range hτ ℓ ℓ β,
      inclEmbedding hτ ℓ β, rfl, rfl⟩
  refine ⟨induces_of_inducesAlong (j := 𝓡∂ 1) ⟨isSmoothEmbedding_incl, hres,
    ⟨inclEmbedding hτ ℓ β, rfl, trivial⟩,
    fun _ => Quot.mk _ (segment hτ ℓ β), fun c hc => ?_,
    (Finsupp.mapDomain_single (f := fun _ => Quot.mk _ (segment hτ ℓ β))).symm⟩,
    incl_hpt_zero_notMem_V_segment hτ ℓ β, fun s hs => incl_hpt hs, segment_data hτ ℓ β⟩
  have hc' : Quot.mk _ (halfArc hτ ℓ) = c := by
    by_contra hne
    exact hc (Finsupp.single_eq_of_ne' hne)
  exact ⟨halfArc hτ ℓ, segment hτ ℓ β, hc', rfl, hres, agreesOff_refl _ _⟩

/-- The loop rule reduces no graph without loops, in any manifold modelled on the plane: a loop
does not embed in an edge. -/
theorem loopRule_not_induces_of_nC_eq_zero (hτ : Function.Involutive τ) (ℓ : Λ) (δ : R)
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ ℂ H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] {B' : Set M'} {β' : M' → Λ}
    (Γ : WithBoundary I' M' τ B' β') (hC : Γ.nC = 0) (φ : OrientationFlavor)
    (o₀ : φ.Data 𝓘(ℝ, ℂ) ℂ) (o : φ.Data I' M') (Y : LinearManifoldGraph I' M' τ R B' β') :
    ¬ (loopRule hτ ℓ R δ).Induces φ o₀ o Γ Y := by
  rintro ⟨T₀, Γ', j, ⟨h, -⟩, ⟨h', -⟩, -, ⟨-, -, e, he, -⟩, -⟩
  obtain ⟨c, hc⟩ : ∃ c, h.σ (.inr (0 : Fin 1)) = .inr c := by
    have := isotopy_isLeft h (.inr (0 : Fin 1))
    rcases hσ : h.σ (.inr (0 : Fin 1)) with i | k
    · rw [hσ] at this
      exact absurd (show true = false from this) Bool.noConfusion
    · exact ⟨k, rfl⟩
  have hC' : Γ'.nC = 0 := by
    rcases Nat.eq_zero_or_pos Γ'.nC with h0 | h0
    · exact h0
    · obtain ⟨d, hd⟩ := h'.σ.surjective (.inr ⟨0, h0⟩)
      have := isotopy_isLeft h' d
      rw [hd] at this
      rcases d with i | k
      · simp at this
      · exact absurd k.2 (by omega)
  obtain ⟨c', r, ψ, hψ, hmaps, hpath, -⟩ := e.map_cell (.inr c)
  rcases c' with i | k
  · have hm : ∀ t, ψ t ∈ Icc (0 : ℝ) 1 := fun t => hmaps (mem_univ t)
    have h01 : Γ'.edge i (ψ 0) = Γ'.edge i (ψ 1) := by
      have h0 : e.toFun (T₀.loop c 0) = Γ'.edge i (ψ 0) := hpath 0 (mem_univ _)
      have h1 : e.toFun (T₀.loop c 1) = Γ'.edge i (ψ 1) := hpath 1 (mem_univ _)
      rw [← h0, ← h1, ← zero_add (1 : ℝ), T₀.periodic_loop c 0]
    have hne : ψ 0 ≠ ψ 1 ∧ ψ 0 ∈ Ioo (0 : ℝ) 1 ∧ ψ 1 ∈ Ioo (0 : ℝ) 1 := by
      cases r
      · have hmono : StrictMonoOn ψ univ := hψ
        have a := hmono (mem_univ (-1)) (mem_univ 0) (by norm_num)
        have b := hmono (mem_univ 0) (mem_univ 1) (by norm_num)
        have c := hmono (mem_univ 1) (mem_univ 2) (by norm_num)
        exact ⟨b.ne, ⟨by linarith [(hm (-1)).1], by linarith [(hm 2).2]⟩,
          ⟨by linarith [(hm (-1)).1], by linarith [(hm 2).2]⟩⟩
      · have hanti : StrictAntiOn ψ univ := hψ
        have a := hanti (mem_univ (-1)) (mem_univ 0) (by norm_num)
        have b := hanti (mem_univ 0) (mem_univ 1) (by norm_num)
        have c := hanti (mem_univ 1) (mem_univ 2) (by norm_num)
        exact ⟨b.ne', ⟨by linarith [(hm 2).1], by linarith [(hm (-1)).2]⟩,
          ⟨by linarith [(hm 2).1], by linarith [(hm (-1)).2]⟩⟩
    exact hne.1 (Γ'.cell_inj (.inl i) (.inl i) (ψ 0) (ψ 1) hne.2.1 hne.2.2 h01).2
  · exact absurd k.2 (by omega)

variable {S : ReductionRule I₀ M₀ τ R} {φ : OrientationFlavor} {o₀ : φ.Data I₀ M₀}
  {B' : Set M} {β' : M → Λ} {Γ : WithBoundary I M τ B' β'}
  {Y : LinearManifoldGraph I M τ R B' β'}

/-- An induced reduction has the coefficients of the rule: the sum of the coefficients of the
result is the sum of the coefficients of the right side of the rule. -/
theorem induces_sum_eq {o : φ.Data I M} (h : S.Induces φ o₀ o Γ Y) :
    (Y.sum fun _ r => r) = S.rhs.sum fun _ r => r := by
  obtain ⟨T₀, Γ', j, -, -, -, -, -, ρ, -, rfl⟩ := h
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl

/-- The labels of the left side of a rule are kept in a graph that the rule reduces: every label
of an edge or a loop of the left side, on either orientation, is a label of an edge or a loop of
the reduced graph. -/
theorem induces_exists_label_eq {o : φ.Data I M} (h : S.Induces φ o₀ o Γ Y)
    (c : Fin S.lhs.nE ⊕ Fin S.lhs.nC) (b : Bool) : ∃ c' b', Γ.label c' b' = S.lhs.label c b := by
  obtain ⟨T₀, Γ', j, ⟨g, hg⟩, ⟨g', hg'⟩, -, ⟨-, -, e, -, he⟩, -⟩ := h
  obtain ⟨c', r, -, -, -, -, hl⟩ := e.map_cell (g.σ c)
  refine ⟨g'.σ.symm c', ((b ^^ g.rev c) ^^ r) ^^ g'.rev (g'.σ.symm c'), ?_⟩
  rw [← hg', Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Equiv.apply_symm_apply, hl, he]
  exact hg c b

/-- The loop rule for the label `ℓ` reduces no graph of the plane in which no edge and no loop
carries the label `ℓ`. -/
theorem loopRule_not_induces_of_label_ne (hτ : Function.Involutive τ) (ℓ : Λ) (δ : R)
    {B'' : Set ℂ} {β'' : ℂ → Λ} (Γ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ B'' β'')
    (hΓ : ∀ c b, Γ'.label c b ≠ ℓ) (φ : OrientationFlavor) (o₀ o : φ.Data 𝓘(ℝ, ℂ) ℂ)
    (Y : LinearManifoldGraph 𝓘(ℝ, ℂ) ℂ τ R B'' β'') :
    ¬ (loopRule hτ ℓ R δ).Induces φ o₀ o Γ' Y := fun h => by
  obtain ⟨c', b', h'⟩ := induces_exists_label_eq h (.inr (0 : Fin 1)) true
  exact hΓ c' b' h'

/-- With the labels `true` and `false` and no orientation of edges, the loop rule for the label
`true` does not reduce a circle labelled `false`. -/
theorem loopRule_true_not_induces_oneCircle_false (δ : R) (ρ : ℝ) (hρ : 0 < ρ) (β : ℂ → Bool)
    (φ : OrientationFlavor) (o₀ o : φ.Data 𝓘(ℝ, ℂ) ℂ)
    (Y : LinearManifoldGraph 𝓘(ℝ, ℂ) ℂ (id : Bool → Bool) R ∅ β) :
    ¬ (loopRule (fun _ => rfl : Function.Involutive (id : Bool → Bool)) true R δ).Induces φ o₀ o
      (oneCircle (fun _ => rfl) ρ hρ 1 (Or.inl rfl) false β) Y := by
  refine loopRule_not_induces_of_label_ne _ true δ _ ?_ φ o₀ o Y
  rintro (i | k) b
  · exact i.elim0
  · cases b <;> exact Bool.false_ne_true

/-- If the loop rule with coefficient `δ` reduces a graph to `δ'` times one graph, then
`δ' = δ`. -/
theorem loopRule_induces_single (hτ : Function.Involutive τ) (ℓ : Λ) (δ δ' : R)
    {B'' : Set ℂ} {β'' : ℂ → Λ} {Γ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ B'' β''} (φ : OrientationFlavor)
    (o₀ o : φ.Data 𝓘(ℝ, ℂ) ℂ) (c : Quot fun Δ Δ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ B'' β'' ↦
      Δ.Isotopic Δ'.toLabeledManifoldGraph)
    (h : (loopRule hτ ℓ R δ).Induces φ o₀ o Γ' (Finsupp.single c δ')) : δ' = δ := by
  simpa [loopRule] using induces_sum_eq h

/-- Every graph of the result of an induced reduction is a graph that agrees with the reduced
graph off the image of the manifold of the rule. -/
theorem inducesAlong_exists_agreesOff {o : φ.Data I M} {j : M₀ → M}
    (h : S.InducesAlong φ o₀ o j Γ Y) (c' : Quot fun Δ Δ' : WithBoundary I M τ B' β' ↦
      Δ.Isotopic Δ'.toLabeledManifoldGraph) (hc' : Y c' ≠ 0) :
    ∃ Γ' : WithBoundary I M τ B' β', Quot.mk _ Γ' = c' ∧
      AgreesOff (range j) Γ.toLabeledManifoldGraph Γ'.toLabeledManifoldGraph := by
  classical
  obtain ⟨-, -, -, ρ, hρ, rfl⟩ := h
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hc'))
  obtain ⟨T, Γ', -, h2, -, h4⟩ := hρ c (Finsupp.mem_support_iff.1 hc)
  exact ⟨Γ', h2, h4⟩

/-- The circle of radius `3` lies outside the image of the map that shrinks the plane onto the
open unit disc, so it survives every reduction through that map: whatever a rule of the plane
reduces it to through that map, every graph of the result is a graph through the point
`circ 3 1 0` of that circle. -/
theorem inducesAlong_shrink_oneCircle_three (hτ : Function.Involutive τ) (ℓ : Λ) (β : ℂ → Λ)
    (S' : ReductionRule 𝓘(ℝ, ℂ) ℂ τ R) (φ : OrientationFlavor) (o₀ o : φ.Data 𝓘(ℝ, ℂ) ℂ)
    (Y : LinearManifoldGraph 𝓘(ℝ, ℂ) ℂ τ R ∅ β)
    (h : S'.InducesAlong φ o₀ o shrink (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ β) Y)
    (c' : Quot fun Δ Δ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ β ↦ Δ.Isotopic Δ'.toLabeledManifoldGraph)
    (hc' : Y c' ≠ 0) :
    ∃ Γ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ β, Quot.mk _ Γ' = c' ∧ circ 3 1 0 ∈ Γ'.support := by
  obtain ⟨Γ', hΓ', hag⟩ := inducesAlong_exists_agreesOff h c' hc'
  have hmem : circ 3 1 0 ∈ (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ β).support \
      range shrink :=
    ⟨by rw [support_oneCircle]; exact ⟨0, rfl⟩, circ_three_notMem_range_shrink 1 0⟩
  rw [hag.1] at hmem
  exact ⟨Γ', hΓ', hmem.1⟩

/-- Inside the image of the manifold of the rule, every graph of the result of an induced
reduction is a graph that restricts to a graph of the right side of the rule. -/
theorem inducesAlong_exists_support_inter {o : φ.Data I M} {j : M₀ → M}
    (h : S.InducesAlong φ o₀ o j Γ Y) (c' : Quot fun Δ Δ' : WithBoundary I M τ B' β' ↦
      Δ.Isotopic Δ'.toLabeledManifoldGraph) (hc' : Y c' ≠ 0) :
    ∃ (Γ' : WithBoundary I M τ B' β') (T : WithBoundary I₀ M₀ τ S.B S.β), Quot.mk _ Γ' = c' ∧
      S.rhs (Quot.mk _ T) ≠ 0 ∧ Γ'.support ∩ range j = j '' T.support := by
  classical
  obtain ⟨-, -, -, ρ, hρ, rfl⟩ := h
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hc'))
  obtain ⟨T, Γ', rfl, h2, h3, -⟩ := hρ c (Finsupp.mem_support_iff.1 hc)
  exact ⟨Γ', T, h2, Finsupp.mem_support_iff.1 hc, h3.1⟩

/-- Whatever the loop rule reduces the two circles of radii `3/5` and `3` to through the map
that shrinks the plane onto the open unit disc, each graph of the result is a graph whose points
are the points of the circle of radius `3`: the inner circle is erased, and what lies outside the
image of the manifold of the rule is kept. -/
theorem loopRule_inducesAlong_shrink (hτ : Function.Involutive τ) (ℓ ℓ' : Λ) (β : ℂ → Λ) (δ : R)
    (Y : LinearManifoldGraph 𝓘(ℝ, ℂ) ℂ τ R ∅ β)
    (h : (loopRule hτ ℓ R δ).InducesAlong .unoriented PUnit.unit PUnit.unit shrink
      (twoCircles hτ ℓ ℓ' β) Y)
    (c' : Quot fun Δ Δ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ β ↦ Δ.Isotopic Δ'.toLabeledManifoldGraph)
    (hc' : Y c' ≠ 0) :
    ∃ Γ' : WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ β, Quot.mk _ Γ' = c' ∧ Γ'.support = range (circ 3 1) := by
  classical
  obtain ⟨-, -, -, ρ, hρ, rfl⟩ := h
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hc'))
  have hc0 := Finsupp.mem_support_iff.1 hc
  obtain ⟨T, Γ', hT, h2, h3, h4⟩ := hρ c hc0
  have hce : Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _) = c := by
    by_contra hne
    exact hc0 (Finsupp.single_eq_of_ne' hne)
  have hin : Γ'.support ∩ range shrink = ∅ := by
    rw [h3.1, WithBoundary.support_eq_empty_of_quot_eq (hT.trans hce.symm) rfl rfl rfl,
      image_empty]
  have hout : Γ'.support \ range shrink = range (circ 3 1) := by
    rw [← h4.1, support_twoCircles]
    ext y
    constructor
    · rintro ⟨⟨t, rfl⟩ | ⟨t, rfl⟩, hy⟩
      · exact absurd ⟨_, shrink_circ 1 t⟩ hy
      · exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Or.inr ⟨t, rfl⟩, circ_three_notMem_range_shrink 1 t⟩
  refine ⟨Γ', h2, ?_⟩
  rw [← hout, ← Set.inter_union_sdiff Γ'.support (range shrink), hin, empty_union]
  exact (sdiff_eq_left.2 (disjoint_sdiff_left)).symm

/-- In a Hausdorff manifold, every graph of the result of an induced reduction is a graph with
the vertices of the reduced graph on the image of the boundary of the manifold of the rule:
whether the image of an external vertex of the rule is a vertex is the same before and after. -/
theorem inducesAlong_exists_V_inter_eq [T2Space M] {o : φ.Data I M} {j : M₀ → M}
    (h : S.InducesAlong φ o₀ o j Γ Y) (c' : Quot fun Δ Δ' : WithBoundary I M τ B' β' ↦
      Δ.Isotopic Δ'.toLabeledManifoldGraph) (hc' : Y c' ≠ 0) :
    ∃ Γ' : WithBoundary I M τ B' β', Quot.mk _ Γ' = c' ∧
      Γ'.V ∩ j '' I₀.boundary M₀ = Γ.V ∩ j '' I₀.boundary M₀ := by
  classical
  obtain ⟨ρ, hρ, rfl⟩ := h.vertices_inter_image_boundary_eq_of_t2
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hc'))
  obtain ⟨T, Γ', -, h2, -, -, h5⟩ := hρ c (Finsupp.mem_support_iff.1 hc)
  exact ⟨Γ', h2, h5⟩

/-- A graph that a rule reduces along a map `j` has no vertex on the image of the boundary of the
manifold of the rule other than the images of the external vertices of the rule. -/
theorem inducesAlong_V_inter_boundary_subset {o : φ.Data I M} {j : M₀ → M}
    (h : S.InducesAlong φ o₀ o j Γ Y) : Γ.V ∩ j '' I₀.boundary M₀ ⊆ j '' S.B :=
  S.lhs.vertices_inter_image_boundary_subset h.2.1

/-- Along the identity of its manifold a rule reduces only graphs with the support of its left
side. -/
theorem inducesAlong_id_support_eq {o : φ.Data I₀ M₀} {B₀ : Set M₀} {β₀ : M₀ → Λ}
    {Γ₀ : WithBoundary I₀ M₀ τ B₀ β₀} {Y₀ : LinearManifoldGraph I₀ M₀ τ R B₀ β₀}
    (h : S.InducesAlong φ o₀ o id Γ₀ Y₀) : Γ₀.support = S.lhs.support := by
  simpa using h.2.1.1

/-- The values of `β` off the external vertices are not part of a rule: two rules with the same
external vertices, the same outward labels there, the same graph on the left side and the same
coefficients on the right side induce the same reductions. -/
theorem induces_iff_of_eqOn {S' : ReductionRule I₀ M₀ τ R} {o : φ.Data I M} (hB : S.B = S'.B)
    (hβ : EqOn S.β S'.β S.B) (hl : S.lhs.toLabeledManifoldGraph = S'.lhs.toLabeledManifoldGraph)
    (hr : ∀ (T : WithBoundary I₀ M₀ τ S.B S.β) (T' : WithBoundary I₀ M₀ τ S'.B S'.β),
      T.toLabeledManifoldGraph = T'.toLabeledManifoldGraph →
        S.rhs (Quot.mk _ T) = S'.rhs (Quot.mk _ T')) :
    S.Induces φ o₀ o Γ Y ↔ S'.Induces φ o₀ o Γ Y :=
  ReductionRule.induces_iff_of_eqOn_β hB hβ hl hr φ o₀ o Γ Y

/-- Over a ring `R` the result of an induced reduction is the linear combination `∑ rᵢ Γᵢ` of
the source: the sum, over the graphs `Tᵢ` of the right side of the rule with their coefficients
`rᵢ`, of `rᵢ` times a graph `Γᵢ` that restricts to `Tᵢ` on the image of the manifold of the rule
and agrees with the reduced graph off it. -/
theorem inducesAlong_eq_sum_smul {R : Type*} [Ring R] {S : ReductionRule I₀ M₀ τ R}
    {φ : OrientationFlavor} {o₀ : φ.Data I₀ M₀} {o : φ.Data I M} {B' : Set M} {β' : M → Λ}
    {Γ : WithBoundary I M τ B' β'} {Y : LinearManifoldGraph I M τ R B' β'} {j : M₀ → M}
    (h : S.InducesAlong φ o₀ o j Γ Y) :
    ∃ Γs : (Quot fun T T' : WithBoundary I₀ M₀ τ S.B S.β ↦ T.Isotopic T'.toLabeledManifoldGraph) →
        WithBoundary I M τ B' β',
      (∀ c, S.rhs c ≠ 0 → ∃ T : WithBoundary I₀ M₀ τ S.B S.β, Quot.mk _ T = c ∧
        (Γs c).support ∩ range j = j '' T.support ∧
        AgreesOff (range j) Γ.toLabeledManifoldGraph (Γs c).toLabeledManifoldGraph) ∧
      Y = S.rhs.sum fun c r => r • Finsupp.single (Quot.mk _ (Γs c)) (1 : R) := by
  classical
  obtain ⟨-, -, -, ρ, hρ, rfl⟩ := h
  choose T Γ' hT hΓ' hres hag using hρ
  refine ⟨fun c => if hc : S.rhs c ≠ 0 then Γ' c hc else Γ, fun c hc => ⟨T c hc, hT c hc, ?_, ?_⟩,
    ?_⟩
  · simpa only [dif_pos hc] using (hres c hc).1
  · simpa only [dif_pos hc] using hag c hc
  · rw [Finsupp.mapDomain]
    refine Finsupp.sum_congr fun c hc => ?_
    have hc' := Finsupp.mem_support_iff.1 hc
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one, dif_pos hc', hΓ' c hc']

/-- In the oriented setting the embedding of an induced reduction respects the orientations: no
rule in a vector space of positive dimension with a constant orientation reduces a graph along
the identity when the space of the graph carries the opposite orientation. -/
theorem not_inducesAlong_id_of_neg [Nontrivial E]
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) (S' : ReductionRule 𝓘(ℝ, E) E τ R)
    {B₀ : Set E} {β₀ : E → Λ} (Γ₀ : WithBoundary 𝓘(ℝ, E) E τ B₀ β₀)
    (Y₀ : LinearManifoldGraph 𝓘(ℝ, E) E τ R B₀ β₀) :
    ¬ S'.InducesAlong .oriented (ManifoldOrientation.const o) (ManifoldOrientation.const (-o)) id
      Γ₀ Y₀ := by
  rintro ⟨-, -, ⟨e, he, hadm⟩, -⟩
  exact e.toEmbedding.not_isOrientationPreserving_const_neg he o hadm

/-- Through a linear automorphism `L` of the plane that carries the circle of the loop rule onto
a round circle, point by point, the loop rule reduces that circle, labelled `ℓ` along the
direction in which it is run, to `δ` times the empty graph, as soon as the embeddings with the
map `L` are admissible for the orientations. -/
theorem loopRule_inducesAlong_linear (hτ : Function.Involutive τ) (ℓ : Λ) (β : ℂ → Λ) (δ : R)
    (L : ℂ ≃L[ℝ] ℂ) {ρ' : ℝ} (hρ' : 0 < ρ') {w' : ℤ} (hw' : w' = 1 ∨ w' = -1)
    (hL : ∀ t, L (circ (3 / 4) 1 t) = circ ρ' w' t) {φ : OrientationFlavor}
    {o₀ o : φ.Data 𝓘(ℝ, ℂ) ℂ}
    (hadm : ∀ e : (loopRule hτ ℓ R δ).lhs.1.Embedding (oneCircle hτ ρ' hρ' w' hw' ℓ β).1,
      e.toFun = L → e.toEmbedding.IsAdmissible φ o₀ o) :
    (loopRule hτ ℓ R δ).InducesAlong φ o₀ o L (oneCircle hτ ρ' hρ' w' hw' ℓ β)
      (Finsupp.single (Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β)) δ) := by
  have hrange : range L = univ := L.surjective.range_eq
  refine ⟨isSmoothEmbedding_continuousLinearEquiv L,
    ⟨?_, ?_, linearEmbedding hτ L (by norm_num) hρ' (Or.inl rfl) hw' hL ℓ β _, rfl, rfl⟩,
    ⟨linearEmbedding hτ L (by norm_num) hρ' (Or.inl rfl) hw' hL ℓ β _, rfl, hadm _ rfl⟩,
    fun _ => Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β), fun c hc => ?_,
    (Finsupp.mapDomain_single
      (f := fun _ => Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β))).symm⟩
  · rw [hrange, inter_univ]
    exact (image_support_oneCircle hτ L _ hρ' _ hw' hL ℓ ℓ β _).symm
  · show (∅ ∩ range L) \ _ = L '' (∅ \ _)
    simp
  · have hc' : Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _) = c := by
      by_contra hne
      exact hc (Finsupp.single_eq_of_ne' hne)
    refine ⟨WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ _, WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β, hc', rfl,
      ⟨?_, ?_, Embedding.ofCells L (isSmoothEmbedding_continuousLinearEquiv L) ?_ (W := ∅)
        isOpen_empty ?_ ?_, rfl, rfl⟩, ?_⟩
    · rw [WithBoundary.support_empty, WithBoundary.support_empty, image_empty, empty_inter]
    · show (∅ ∩ range L) \ _ = L '' (∅ \ _)
      simp
    · rw [WithBoundary.support_empty]
      exact mapsTo_empty _ _
    · rw [WithBoundary.support_empty, WithBoundary.support_empty]
      simp
    · rintro (i | i) <;> exact i.elim0
    · rw [hrange]
      exact agreesOff_univ _ _

/-- The orientation clause, met along a map that is not the identity: in the oriented setting,
the plane carrying one orientation `o` at every point, the loop rule, applied through the
dilation `z ↦ 4 z`, reduces the circle of radius `3`, run counterclockwise and labelled `ℓ` along
that direction, to `δ` times the empty graph. -/
theorem loopRule_inducesAlong_dilation_oriented (hτ : Function.Involutive τ) (ℓ : Λ) (β : ℂ → Λ)
    (δ : R) (o : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) :
    (loopRule hτ ℓ R δ).InducesAlong .oriented (ManifoldOrientation.const o)
      (ManifoldOrientation.const o) (fun z => 4 * z)
      (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ β)
      (Finsupp.single (Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β)) δ) := by
  rw [← coe_dilation]
  exact loopRule_inducesAlong_linear hτ ℓ β δ dilation (by norm_num) (Or.inl rfl)
    (dilation_circ 1) fun e he => e.toEmbedding.isOrientationPreserving_const_of_det_pos
      dilation he (by rw [det_dilation]; norm_num) o

/-- Hence the loop rule reduces the circle of radius `3` to `δ` times the empty graph in the
oriented setting as well, the plane carrying one orientation `o` at every point. -/
theorem loopRule_induces_oriented (hτ : Function.Involutive τ) (ℓ : Λ) (β : ℂ → Λ) (δ : R)
    (o : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) :
    (loopRule hτ ℓ R δ).Induces .oriented (ManifoldOrientation.const o)
      (ManifoldOrientation.const o) (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ β)
      (Finsupp.single (Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β)) δ) :=
  induces_of_inducesAlong (loopRule_inducesAlong_dilation_oriented hτ ℓ β δ o)

/-- Reductions are taken up to isotopy of the graph: in the oriented setting the loop rule, whose
circle has radius `3/4`, reduces the round circle of any radius `ρ > 0`, run in the same direction,
to `δ` times the empty graph along the identity, after an isotopy of that circle. -/
theorem loopRule_induces_oneCircle_of_radius (hτ : Function.Involutive τ) (ℓ : Λ) (β : ℂ → Λ)
    (δ : R) (ρ : ℝ) (hρ : 0 < ρ) (o : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) :
    (loopRule hτ ℓ R δ).Induces .oriented (ManifoldOrientation.const o)
      (ManifoldOrientation.const o) (oneCircle hτ ρ hρ 1 (Or.inl rfl) ℓ β)
      (Finsupp.single (Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β)) δ) :=
  ⟨(loopRule hτ ℓ R δ).lhs, oneCircle hτ (3 / 4) (by norm_num) 1 (Or.inl rfl) ℓ β,
    ContinuousLinearEquiv.refl ℝ ℂ, labeled_isotopic_refl _,
    oneCircle_isotopic hτ hρ (by norm_num) 1 (Or.inl rfl) ℓ β,
    loopRule_inducesAlong_linear hτ ℓ β δ (ContinuousLinearEquiv.refl ℝ ℂ) (by norm_num)
      (Or.inl rfl) (fun _ => rfl) fun e he => e.toEmbedding.isOrientationPreserving_const_of_det_pos
        (ContinuousLinearEquiv.refl ℝ ℂ) he (by simp) o⟩

/-- A reflection is allowed in the unoriented setting: the loop rule, applied through complex
conjugation, reduces the mirror image of its circle, the circle of radius `3/4` run clockwise
and labelled `ℓ` along that direction, to `δ` times the empty graph. -/
theorem loopRule_inducesAlong_conj_unoriented (hτ : Function.Involutive τ) (ℓ : Λ) (β : ℂ → Λ)
    (δ : R) :
    (loopRule hτ ℓ R δ).InducesAlong .unoriented PUnit.unit PUnit.unit (starRingEnd ℂ)
      (oneCircle hτ (3 / 4) (by norm_num) (-1) (Or.inr rfl) ℓ β)
      (Finsupp.single (Quot.mk _ (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β)) δ) :=
  loopRule_inducesAlong_linear hτ ℓ β δ Complex.conjCLE (by norm_num) (Or.inr rfl)
    (conjCLE_circ _ 1) fun _ _ => trivial

/-- In the oriented setting a reflection is not allowed: when the plane carries one orientation
`o` at every point, no rule reduces any graph along complex conjugation. -/
theorem not_inducesAlong_conj_oriented (o : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)))
    (S' : ReductionRule 𝓘(ℝ, ℂ) ℂ τ R) {B₀ : Set ℂ} {β₀ : ℂ → Λ}
    (Γ₀ : WithBoundary 𝓘(ℝ, ℂ) ℂ τ B₀ β₀) (Y₀ : LinearManifoldGraph 𝓘(ℝ, ℂ) ℂ τ R B₀ β₀) :
    ¬ S'.InducesAlong .oriented (ManifoldOrientation.const o) (ManifoldOrientation.const o)
      (starRingEnd ℂ) Γ₀ Y₀ := by
  rintro ⟨-, -, ⟨e, he, hadm⟩, -⟩
  exact e.toEmbedding.not_isOrientationPreserving_const_of_det_neg Complex.conjCLE he
    (by rw [det_conjCLE]; norm_num) o hadm

end Induced

section Overlaps

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] {φ : OrientationFlavor}

/-- The identity is allowed in either setting, between one datum and itself. -/
theorem isAdmissible_refl (Γ : LabeledManifoldGraph I M Λ τ) (o : φ.Data I M) :
    (Embedding.refl Γ).toEmbedding.IsAdmissible φ o o := by
  cases φ with
  | oriented =>
    intro x
    refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, by rw [Orientation.map_refl]; rfl⟩
    have hd : mfderiv I I (Embedding.refl Γ).toFun x =
        ContinuousLinearMap.id ℝ (TangentSpace I x) := mfderiv_id
    rw [hd]
    rfl
  | unoriented => trivial

/-- The trivial overlap of a graph with itself: both embeddings are the identity. -/
abbrev trivialOverlap (Γ : LabeledManifoldGraph I M Λ τ) (o : φ.Data I M) :
    Overlap I φ o o Γ Γ where
  M := M
  o := o
  Γ := Γ
  ι₁ := Quot.mk _ ⟨Embedding.refl Γ, rfl, isAdmissible_refl Γ o⟩
  ι₂ := Quot.mk _ ⟨Embedding.refl Γ, rfl, isAdmissible_refl Γ o⟩

/-- A graph overlaps itself in itself. -/
theorem exists_overlap_self (Γ : LabeledManifoldGraph I M Λ τ) (o : φ.Data I M) :
    ∃ O : Overlap I φ o o Γ Γ, O.M = M :=
  ⟨trivialOverlap Γ o, rfl⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- An embedding of labelled graphs is isotopic to itself. -/
theorem embedding_isotopic_refl {Γ₁ Γ₂ : LabeledManifoldGraph I M Λ τ} (e : Γ₁.Embedding Γ₂) :
    e.Isotopic e :=
  have hi : ∃ i : Γ₂.Isotopy Γ₂.toManifoldGraph, i.toFun 1 = Homeomorph.refl M ∧
      ∀ c b, Γ₂.label (i.σ c) (b ^^ i.rev c) = Γ₂.label c b :=
    ⟨{ toFun := fun _ => Homeomorph.refl M
       continuous_uncurry := continuous_snd
       toFun_zero := rfl
       fix_boundary := fun _ _ _ => rfl
       image_V := image_id _
       σ := Equiv.refl _
       rev := fun _ => false
       reparam := fun _ => ⟨id, strictMono_id.strictMonoOn _, image_id _, fun _ _ => rfl⟩ },
      rfl, fun _ _ => by simp⟩
  ⟨rfl, fun p => e.toFun p.2, fun _ => Homeomorph.refl M,
    (e.isSmoothEmbedding.contMDiff.comp contMDiff_snd).contMDiffOn, fun _ => rfl, fun _ => rfl,
    continuous_snd, rfl, hi, fun _ => ⟨Γ₂, hi, e, rfl, rfl⟩⟩

/-- Every overlap factors through itself, by the identity. -/
theorem exists_factorization_self {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₀ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₀ M₂] {o₁ : φ.Data I₀ M₁} {o₂ : φ.Data I₀ M₂}
    {Γ₁ : LabeledManifoldGraph I₀ M₁ Λ τ} {Γ₂ : LabeledManifoldGraph I₀ M₂ Λ τ}
    (O : Overlap I₀ φ o₁ o₂ Γ₁ Γ₂) : ∃ F : O.Factorization O, F.f.toFun = id := by
  obtain ⟨e₁, h₁⟩ := Quot.exists_rep O.ι₁
  obtain ⟨e₂, h₂⟩ := Quot.exists_rep O.ι₂
  refine ⟨{ f := Embedding.refl O.Γ
            isAdmissible := isAdmissible_refl O.Γ O.o
            comp_ι₁ := ⟨e₁, e₁, h₁, h₁, rfl, by ext; rfl⟩
            comp_ι₂ := ⟨e₂, e₂, h₂, h₂, rfl, by ext; rfl⟩ }, rfl⟩

end Overlaps

section PlaneOverlaps

variable (hτ : Function.Involutive τ) (ℓ : Λ) (β : ℂ → Λ)

/-- The empty graph of the plane, embedded by the identity in the circle of radius `3`. -/
def emptyToCircle : (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β).Embedding
    (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ β).toLabeledManifoldGraph where
  toFun := id
  isSmoothEmbedding := Manifold.IsSmoothEmbedding.id
  mapsTo := fun x hx => by
    rw [empty_data] at hx
    exact hx.elim
  isOpenMap := by
    intro U _
    have : IsEmpty ↥((WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β).support \
        (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β).extVertices) :=
      ⟨fun x => (eq_empty_iff_forall_notMem.1 (empty_data hτ β) _) x.2.1⟩
    rw [eq_empty_of_isEmpty U, image_empty]
    exact isOpen_empty
  labelMap := Function.Embedding.refl Λ
  map_cell := fun c => c.elim (fun i => i.elim0) fun j => j.elim0

include ℓ in
/-- The overlap of the empty graph with itself inside the circle of radius `3` factors through
the trivial overlap, and not conversely: the circle does not embed in the empty graph. -/
theorem exists_overlap_factorsThrough_and_not :
    ∃ O O' : Overlap.{0} 𝓘(ℝ, ℂ) OrientationFlavor.unoriented PUnit.unit PUnit.unit
        (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β).toLabeledManifoldGraph
        (WithBoundary.empty 𝓘(ℝ, ℂ) ℂ hτ β).toLabeledManifoldGraph,
      Nonempty (O'.Factorization O) ∧ ¬ Nonempty (O.Factorization O') := by
  refine ⟨{ M := ℂ
            o := PUnit.unit
            Γ := (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ β).toLabeledManifoldGraph
            ι₁ := Quot.mk _ ⟨emptyToCircle hτ ℓ β, rfl, trivial⟩
            ι₂ := Quot.mk _ ⟨emptyToCircle hτ ℓ β, rfl, trivial⟩ },
    trivialOverlap (φ := OrientationFlavor.unoriented) _ PUnit.unit, ?_, ?_⟩
  · exact ⟨{ f := emptyToCircle hτ ℓ β
             isAdmissible := trivial
             comp_ι₁ := ⟨_, _, rfl, rfl, rfl, by ext; rfl⟩
             comp_ι₂ := ⟨_, _, rfl, rfl, rfl, by ext; rfl⟩ }⟩
  · rintro ⟨F⟩
    have h3 : Circles.circ 3 1 0 ∈
        (oneCircle hτ 3 (by norm_num) 1 (Or.inl rfl) ℓ β).toLabeledManifoldGraph.support := by
      rw [support_oneCircle]
      exact mem_range_self _
    exact (eq_empty_iff_forall_notMem.1 (empty_data hτ β) _) (F.f.mapsTo h3)

end PlaneOverlaps

section CircleOverlaps

set_option backward.isDefEq.respectTransparency false in
/-- An overlap of two graphs that are not empty and differ: the circle of radius `3/4` and the two
circles of radii `3/5` and `3` meet in the two circles, the first through the map that shrinks
the plane onto the unit disc, the second through the identity, and share the inner circle. -/
theorem exists_overlap_circle_twoCircles (hτ : Function.Involutive τ) (ℓ ℓ' : Λ) (β : ℂ → Λ) :
    ∃ (O : Overlap.{0} 𝓘(ℝ, ℂ) OrientationFlavor.unoriented PUnit.unit PUnit.unit
          (oneCircle hτ (3 / 4) (by norm_num) 1 (Or.inl rfl) ℓ β).toLabeledManifoldGraph
          (twoCircles hτ ℓ ℓ' β).toLabeledManifoldGraph) (f : O.M ≃ ℂ) (e₁ : _) (e₂ : _),
      O.Γ.nC = 2 ∧ Quot.mk _ e₁ = O.ι₁ ∧ Quot.mk _ e₂ = O.ι₂ ∧
        f ∘ e₁.1.toFun = shrink ∧ f ∘ e₂.1.toFun = id :=
  ⟨{ M := ℂ
     o := PUnit.unit
     Γ := (twoCircles hτ ℓ ℓ' β).toLabeledManifoldGraph
     ι₁ := Quot.mk _ ⟨shrinkEmbedding hτ ℓ ℓ' β β, rfl, trivial⟩
     ι₂ := Quot.mk _ ⟨Embedding.refl _, rfl, trivial⟩ },
    Equiv.refl ℂ, _, _, rfl, rfl, rfl, rfl, rfl⟩

end CircleOverlaps

section LineOverlaps

variable (hτ : Function.Involutive τ) (β : ℝ → Λ)

/-- A linear automorphism of the line, as an embedding of the empty graph in itself. -/
noncomputable def lineEmbedding (L : ℝ ≃L[ℝ] ℝ) :
    {e : (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph.Embedding
        (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph //
      e.labelMap = Function.Embedding.refl Λ ∧ e.toEmbedding.IsAdmissible
        OrientationFlavor.unoriented PUnit.unit PUnit.unit} :=
  ⟨Embedding.ofCells L (isSmoothEmbedding_continuousLinearEquiv L)
    (by rw [WithBoundary.support_empty]; exact mapsTo_empty _ _) (W := ∅) isOpen_empty
    (by simp [WithBoundary.support_empty])
    (by rintro (i | i) <;> exact i.elim0), rfl, trivial⟩

omit hτ β in
/-- Isotopic embeddings of the line in itself put `0` and `1` in the same order. -/
theorem lineEmbedding_isotopic_order {Γ Γ' : LabeledManifoldGraph 𝓘(ℝ, ℝ) ℝ Λ τ}
    {e e' : Γ.Embedding Γ'} (h : e.Isotopic e') :
    e.toFun 0 < e.toFun 1 ↔ e'.toFun 0 < e'.toFun 1 := by
  obtain ⟨-, F, hh, hF, hF0, hF1, -, -, -, ht⟩ := h
  have hc : ∀ x, ContinuousOn (fun t => F (t, x)) (Icc 0 1) := fun x =>
    hF.continuousOn.comp ((continuous_id.prodMk continuous_const).continuousOn)
      fun t ht' => ⟨ht', mem_univ x⟩
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, F (t, 1) - F (t, 0) ≠ 0 := by
    intro t ht' h0
    obtain ⟨Γ'', -, eₜ, he, -⟩ := ht ⟨t, ht'⟩
    refine one_ne_zero (eₜ.isSmoothEmbedding.isEmbedding.injective (a₁ := (1 : ℝ)) (a₂ := 0) ?_)
    rw [he]
    exact sub_eq_zero.1 h0
  have hg : ContinuousOn (fun t => F (t, 1) - F (t, 0)) (Icc 0 1) := (hc 1).sub (hc 0)
  rw [← hF0 0, ← hF0 1, ← hF1 0, ← hF1 1]
  constructor <;> intro hlt <;> by_contra hle
  · obtain ⟨t, ht', h0⟩ := intermediate_value_Icc' zero_le_one hg
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [not_lt.1 hle], by linarith⟩)
    exact hne t ht' h0
  · obtain ⟨t, ht', h0⟩ := intermediate_value_Icc zero_le_one hg
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [not_lt.1 hle], by linarith⟩)
    exact hne t ht' h0

/-- A value of the quotient by isotopy: the identity of the line and the dilation `x ↦ 2 x` give
one class of embeddings of the empty graph in itself. -/
theorem embeddingClass_id_eq_double
    (e e' : {e : (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph.Embedding
        (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph //
      e.labelMap = Function.Embedding.refl Λ ∧ e.toEmbedding.IsAdmissible
        OrientationFlavor.unoriented PUnit.unit PUnit.unit})
    (he : e.1.toFun = id) (he' : e'.1.toFun = fun x => 2 * x) :
    (Quot.mk _ e : EmbeddingClass OrientationFlavor.unoriented PUnit.unit PUnit.unit
      (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph
      (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph) = Quot.mk _ e' := by
  refine Quot.sound ⟨e.2.1.trans e'.2.1.symm, fun q => (1 + q.1) * q.2,
    fun _ => Homeomorph.refl ℝ, ?_, fun x => by simp [he], fun x => by rw [he']; norm_num,
    continuous_snd, rfl, labeled_isotopic_refl_end _, fun t => ?_⟩
  · exact ((((contDiff_const (c := (1 : ℝ))).add contDiff_fst).mul contDiff_snd).contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffOn
  · have ht : (1 : ℝ) + t ≠ 0 := by linarith [t.2.1]
    refine ⟨_, labeled_isotopic_refl_end _,
      (lineEmbedding hτ β (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ ht))).1, ?_,
      e.2.1.symm⟩
    funext x
    exact mul_comm _ _

/-- The hypotheses of the previous test are met. -/
theorem exists_lineEmbeddings :
    ∀ a : ℝ, a ≠ 0 → ∃ e : (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph.Embedding
      (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph,
      e.toFun = (fun x => a * x) ∧ e.labelMap = Function.Embedding.refl Λ := fun a ha =>
  ⟨(lineEmbedding hτ β (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha))).1,
    funext fun _ => mul_comm _ _, rfl⟩

/-- A reflection of the line is not isotopic to the identity: the two give different classes. -/
theorem embeddingClass_id_ne_neg
    (e e' : {e : (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph.Embedding
        (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph //
      e.labelMap = Function.Embedding.refl Λ ∧ e.toEmbedding.IsAdmissible
        OrientationFlavor.unoriented PUnit.unit PUnit.unit})
    (he : e.1.toFun = id) (he' : e'.1.toFun = fun x => -x) :
    (Quot.mk _ e : EmbeddingClass OrientationFlavor.unoriented PUnit.unit PUnit.unit
      (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph
      (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph) ≠ Quot.mk _ e' := fun h => by
  have := congrArg (Quot.lift (fun a => (a.1.toFun 0 < a.1.toFun 1 : Prop))
    fun a b hab => propext (lineEmbedding_isotopic_order hab)) h
  change (e.1.toFun 0 < e.1.toFun 1) = (e'.1.toFun 0 < e'.1.toFun 1) at this
  rw [he, he'] at this
  norm_num at this

/-- A factorization carries both classes: the overlap of the empty graph of the line with itself
by the identity twice does not factor through the one by the identity and the reflection. -/
theorem isEmpty_factorization_id_neg
    (e e' : {e : (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph.Embedding
        (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph //
      e.labelMap = Function.Embedding.refl Λ ∧ e.toEmbedding.IsAdmissible
        OrientationFlavor.unoriented PUnit.unit PUnit.unit})
    (he : e.1.toFun = id) (he' : e'.1.toFun = fun x => -x) :
    IsEmpty (Overlap.Factorization
      ({ M := ℝ, o := PUnit.unit,
         Γ := (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph,
         ι₁ := Quot.mk _ e, ι₂ := Quot.mk _ e' } :
        Overlap.{0} 𝓘(ℝ, ℝ) OrientationFlavor.unoriented PUnit.unit PUnit.unit
          (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph
          (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph)
      { M := ℝ, o := PUnit.unit,
        Γ := (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph,
        ι₁ := Quot.mk _ e, ι₂ := Quot.mk _ e }) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨a', a, ha', ha, hfa, -⟩ := F.comp_ι₁
  obtain ⟨b', b, hb', hb, hfb, -⟩ := F.comp_ι₂
  have key := fun {x y} (h : Quot.mk _ x = Quot.mk _ y) =>
    iff_of_eq (congrArg (Quot.lift
      (fun a : {e : (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph.Embedding
          (WithBoundary.empty 𝓘(ℝ, ℝ) ℝ hτ β).toLabeledManifoldGraph //
        e.labelMap = Function.Embedding.refl Λ ∧ e.toEmbedding.IsAdmissible
          OrientationFlavor.unoriented PUnit.unit PUnit.unit} =>
        (a.1.toFun 0 < a.1.toFun 1 : Prop))
      fun a b hab => propext (lineEmbedding_isotopic_order hab)) h)
  have hid : e.1.toFun 0 < e.1.toFun 1 := by rw [he]; exact one_pos
  have hneg : ¬ e'.1.toFun 0 < e'.1.toFun 1 := by rw [he']; norm_num
  have h1' := (key ha').2 hid
  have h1 : F.f.toFun (a'.1.toFun 0) < F.f.toFun (a'.1.toFun 1) := by
    have h : a.1.toFun 0 < a.1.toFun 1 := (key ha).2 hid
    rwa [← hfa] at h
  have h2' : b'.1.toFun 1 ≤ b'.1.toFun 0 := not_lt.1 fun h => hneg ((key hb').1 h)
  have h2 : F.f.toFun (b'.1.toFun 0) < F.f.toFun (b'.1.toFun 1) := by
    have h : b.1.toFun 0 < b.1.toFun 1 := (key hb).2 hid
    rwa [← hfb] at h
  rcases F.f.isSmoothEmbedding.isEmbedding.continuous.strictMono_of_inj
    F.f.isSmoothEmbedding.isEmbedding.injective with hm | hm
  · exact absurd (hm.monotone h2') (not_le.2 h2)
  · exact absurd (hm.antitone h1'.le) (not_le.2 h1)

end LineOverlaps

/-- In the oriented setting the map of a factorization respects the orientations: no overlap in
the line with the segment run from `1` to `-1` and labelled `ℓ` maps to one with the same segment
labelled `τ ℓ ≠ ℓ`, both lines carrying one orientation `o`, since only a decreasing map of the
line carries the first segment to the second with its labels. -/
theorem isEmpty_factorization_segment_reversed (hτ : Function.Involutive τ) (ℓ : Λ)
    (hℓ : τ ℓ ≠ ℓ) (β : EuclideanSpace ℝ (Fin 1) → Λ)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))))) {M₁ : Type}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₁]
    (o₁ : OrientationFlavor.oriented.Data 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) M₁)
    (Γ₁ : LabeledManifoldGraph 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) M₁ Λ τ)
    (e' : {e : Γ₁.Embedding (segment hτ ℓ β).toLabeledManifoldGraph //
      e.labelMap = Function.Embedding.refl Λ ∧ e.toEmbedding.IsAdmissible
        OrientationFlavor.oriented o₁ (ManifoldOrientation.const o)})
    (e : {e : Γ₁.Embedding (segment hτ (τ ℓ) β).toLabeledManifoldGraph //
      e.labelMap = Function.Embedding.refl Λ ∧ e.toEmbedding.IsAdmissible
        OrientationFlavor.oriented o₁ (ManifoldOrientation.const o)}) :
    IsEmpty (Overlap.Factorization
      ({ M := EuclideanSpace ℝ (Fin 1), o := ManifoldOrientation.const o,
         Γ := (segment hτ ℓ β).toLabeledManifoldGraph,
         ι₁ := Quot.mk _ e', ι₂ := Quot.mk _ e' } :
        Overlap.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) OrientationFlavor.oriented o₁ o₁ Γ₁ Γ₁)
      { M := EuclideanSpace ℝ (Fin 1), o := ManifoldOrientation.const o,
        Γ := (segment hτ (τ ℓ) β).toLabeledManifoldGraph,
        ι₁ := Quot.mk _ e, ι₂ := Quot.mk _ e }) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨a', a, -, -, -, hla⟩ := F.comp_ι₁
  obtain ⟨c', r, ψ, hψ, hmaps, hpath, hl⟩ := F.f.map_cell (.inl (0 : Fin 1))
  rcases c' with i | j
  swap
  · exact j.elim0
  have hlab : F.f.labelMap ℓ = ℓ := by
    have h := congrArg (fun m : Λ ↪ Λ => m ℓ) hla
    rw [a'.2.1, a.2.1] at h
    exact h
  cases r with
  | false => exact hℓ (show τ ℓ = ℓ from (hl true).trans hlab)
  | true =>
    have hψ' : StrictAntiOn ψ (Icc 0 1) := hψ
    have hf : Differentiable ℝ F.f.toFun :=
      (contMDiff_iff_contDiff.1 F.f.isSmoothEmbedding.contMDiff).differentiable (by simp)
    let g : ℝ → ℝ := fun s => F.f.toFun (pt s) 0
    have hg : ∀ s, HasDerivAt g (fderiv ℝ F.f.toFun (pt s) (pt 1) 0) s := by
      intro s
      have h1 : HasDerivAt pt (pt 1) s := by simpa using hasDerivAt_pt 0 1 s
      have h2 := (hf (pt s)).hasFDerivAt.comp_hasDerivAt s h1
      exact (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivAt s h2
    have hv : ∀ t ∈ Icc (0 : ℝ) 1, g (1 + -2 * t) = 1 + -2 * ψ t := fun t ht => by
      have h : F.f.toFun (pt (1 + -2 * t)) = pt (1 + -2 * ψ t) := hpath t ht
      show F.f.toFun (pt (1 + -2 * t)) 0 = _
      rw [h, pt_apply]
    have h0 : g 1 < g 0 := by
      have a0 := hv 0 ⟨le_rfl, zero_le_one⟩
      have a1 := hv (1 / 2) ⟨by norm_num, by norm_num⟩
      norm_num at a0 a1
      have := hψ' (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1) (by norm_num)
      linarith
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g _ zero_lt_one
      (fun x _ => (hg x).continuousAt.continuousWithinAt) fun x _ => hg x
    obtain ⟨A, hA, hmap⟩ := F.isAdmissible (pt c)
    have hdet := (Orientation.map_eq_iff_det_pos o A (Fintype.card_fin _)).1 hmap
    have hA1 : (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
        (A (pt 1) 0) • LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      have hv' : v = v 0 • pt 1 := by simpa [pt] using eq_pt v
      show A v = A (pt 1) 0 • v
      conv_rhs => rw [hv']
      conv_lhs => rw [hv', map_smul, eq_pt (A (pt 1))]
      simp [pt, smul_smul, mul_comm]
    rw [hA1, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, pow_one, mul_one]
      at hdet
    have hneg : A (pt 1) 0 < 0 := by
      have : A (pt 1) = fderiv ℝ F.f.toFun (pt c) (pt 1) := by
        have h := hA (pt 1)
        simp only [mfderiv_eq_fderiv] at h
        exact h
      rw [this, hc]
      linarith
    linarith

section DiskRemoved

variable [T2Space M] [IsManifold I ∞ M]

/-- The inclusion of an open set of a manifold, as an embedding of empty graphs. -/
noncomputable def openInclusion (hτ : Function.Involutive τ) (β : M → Λ)
    (U : TopologicalSpace.Opens M) :
    (WithBoundary.empty I U hτ fun x => β x.1).toLabeledManifoldGraph.Embedding
      (WithBoundary.empty I M hτ β).toLabeledManifoldGraph :=
  Embedding.ofCells Subtype.val (Manifold.IsSmoothEmbedding.of_opens U)
    (by rw [WithBoundary.support_empty]; exact mapsTo_empty _ _) (W := ∅) isOpen_empty
    (by simp [WithBoundary.support_empty])
    (by rintro (i | i) <;> exact i.elim0)

end DiskRemoved

set_option backward.isDefEq.respectTransparency false in
/-- The same in every manifold `F`, in particular in every surface whose components have
non-empty boundary, and with any non-empty closed set `K` removed, in particular a disk: an overlap
in `F` factors through one in `F` less `K` by the inclusion, which is not onto. -/
theorem exists_factorization_removed {F : Type} [TopologicalSpace F] [ChartedSpace H₀ F]
    [T2Space F] [IsManifold I₀ ∞ F] [FiniteDimensional ℝ E] (hτ : Function.Involutive τ) (ℓ : Λ)
    (K : Set F) (hK : IsClosed K) (hne : K.Nonempty) :
    ∃ (U : TopologicalSpace.Opens F)
      (O' O : Overlap.{0} I₀ OrientationFlavor.unoriented PUnit.unit PUnit.unit
        (WithBoundary.empty I₀ U hτ fun _ => ℓ).toLabeledManifoldGraph
        (WithBoundary.empty I₀ U hτ fun _ => ℓ).toLabeledManifoldGraph),
      (U : Set F) = Kᶜ ∧ O'.M = U ∧ O.M = F ∧
        ∃ f : O'.Factorization O, ¬ Function.Surjective f.f.toFun := by
  let U : TopologicalSpace.Opens F := ⟨Kᶜ, hK.isOpen_compl⟩
  let e₀ : {e : (WithBoundary.empty I₀ U hτ fun _ => ℓ).toLabeledManifoldGraph.Embedding
      (WithBoundary.empty I₀ U hτ fun _ => ℓ).toLabeledManifoldGraph //
      e.labelMap = Function.Embedding.refl Λ ∧ e.toEmbedding.IsAdmissible
        OrientationFlavor.unoriented PUnit.unit PUnit.unit} :=
    ⟨Embedding.refl _, rfl, trivial⟩
  let e₁ : {e : (WithBoundary.empty I₀ U hτ fun _ => ℓ).toLabeledManifoldGraph.Embedding
      (WithBoundary.empty I₀ F hτ fun _ => ℓ).toLabeledManifoldGraph //
      e.labelMap = Function.Embedding.refl Λ ∧ e.toEmbedding.IsAdmissible
        OrientationFlavor.unoriented PUnit.unit PUnit.unit} :=
    ⟨openInclusion hτ (fun _ => ℓ) U, rfl, trivial⟩
  refine ⟨U,
    { M := U, o := PUnit.unit, Γ := (WithBoundary.empty I₀ U hτ fun _ => ℓ).toLabeledManifoldGraph,
      ι₁ := Quot.mk _ e₀, ι₂ := Quot.mk _ e₀ },
    { M := F, o := PUnit.unit, Γ := (WithBoundary.empty I₀ F hτ fun _ => ℓ).toLabeledManifoldGraph,
      ι₁ := Quot.mk _ e₁, ι₂ := Quot.mk _ e₁ },
    rfl, rfl, rfl,
    { f := openInclusion hτ (fun _ => ℓ) U
      isAdmissible := trivial
      comp_ι₁ := ⟨_, _, rfl, rfl, rfl, by ext; rfl⟩
      comp_ι₂ := ⟨_, _, rfl, rfl, rfl, by ext; rfl⟩ }, fun hsurj => ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨⟨y, hy⟩, rfl⟩ := hsurj x
  exact hy hx

set_option backward.isDefEq.respectTransparency false in
/-- A half-plane with a disk removed near its boundary: an overlap of empty graphs in the
half-plane factors through one in the half-plane less the closed disk of radius `1` about `(2, 0)`,
by a map that is not onto. -/
theorem exists_factorization_halfPlane_diskRemoved (hτ : Function.Involutive τ) (ℓ : Λ) :
    ∃ (U : TopologicalSpace.Opens (EuclideanHalfSpace 2))
      (O' O : Overlap.{0} (𝓡∂ 2) OrientationFlavor.unoriented PUnit.unit PUnit.unit
        (WithBoundary.empty (𝓡∂ 2) U hτ fun _ => ℓ).toLabeledManifoldGraph
        (WithBoundary.empty (𝓡∂ 2) U hτ fun _ => ℓ).toLabeledManifoldGraph),
      (∀ x : EuclideanHalfSpace 2, x ∈ U ↔ 1 < dist x.1 (EuclideanSpace.single 0 2)) ∧
        O'.M = U ∧ O.M = EuclideanHalfSpace 2 ∧
          ∃ F : O'.Factorization O, ¬ Function.Surjective F.f.toFun := by
  have : T2Space (EuclideanHalfSpace 2) :=
    (modelWithCornersEuclideanHalfSpace 2).isClosedEmbedding.isEmbedding.t2Space
  have : T2Space (EuclideanHalfSpace 2) :=
    (modelWithCornersEuclideanHalfSpace 2).isClosedEmbedding.isEmbedding.t2Space
  obtain ⟨U, O', O, hU, h', h, f, hf⟩ := exists_factorization_removed (I₀ := 𝓡∂ 2) hτ ℓ
    {x : EuclideanHalfSpace 2 | dist x.1 (EuclideanSpace.single 0 2) ≤ 1}
    (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const)
    ⟨⟨EuclideanSpace.single 0 2, by simp⟩, by simp⟩
  refine ⟨U, O', O, fun x => ?_, h', h, f, hf⟩
  rw [← SetLike.mem_coe, hU]
  simp [not_le]

end LabeledManifoldGraph.OverlapSanity
