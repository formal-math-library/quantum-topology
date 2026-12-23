import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepStrand
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# Charts for probes

What the construction of probes needs of coordinates on a thickened graph: a sheet at each vertex
and a band along each edge. In its sheet the port `i` of a vertex is the point `(i, i, 0)`; the
band of an edge is the same plane near the points `(0, ±4, 0)` of its two ports. A set of low
points contains the sheets above the diagonal and misses them below.

## Main definitions

* `Canon.Skein.ProbeCharts`: sheets and bands with these properties.
* `Canon.Skein.ProbeCharts.ends`: the ends at a vertex in the order of its sheet.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)

/-- The points of the drawing plane of a sheet with `n` ports that are low: above all the ports,
or a little to the left of one and not far below it. -/
def upperSide (n : ℕ) : Set Space :=
  {z | z 2 = 0 ∧ ((n : ℝ) + 1 ≤ z 1 ∨ ∃ i : Fin n,
    -(1 / 8) ≤ z 0 - (i : ℕ) ∧ z 0 - (i : ℕ) ≤ -(1 / 14) ∧ -(1 / 5) ≤ z 1 - (i : ℕ))}

/-- The points of the drawing plane of a sheet with `n` ports that are high: below all the ports,
or a little to the right of one and not far above it. -/
def lowerSide (n : ℕ) : Set Space :=
  {z | z 2 = 0 ∧ (z 1 ≤ -1 ∨ ∃ i : Fin n,
    1 / 14 ≤ z 0 - (i : ℕ) ∧ z 0 - (i : ℕ) ≤ 1 / 8 ∧ z 1 - (i : ℕ) ≤ 1 / 5)}

/-- The part of space in which the band of an edge is used. -/
def bandRoom : Set Space := {p | |p 0| ≤ 1 / 8 ∧ |p 1| ≤ 5 ∧ |p 2| ≤ 2}

/-- The height of the port of an end in the band of its edge. -/
def portLevel (s : Bool) : ℝ := bif s then 4 else -4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Sheets at the vertices and bands along the edges of a graph in a manifold, apart but for the
ports, and placed as said with respect to a set of low points. -/
structure ProbeCharts (o : ManifoldOrientation I N) {Vertex Edge : Type}
    (endPoint : Edge × Bool → Vertex) (low : Set N) where
  /-- The number of ports of a vertex. -/
  degree : Vertex → ℕ
  /-- The ports of a vertex in the order of its sheet. -/
  portAt : ∀ v, Fin (degree v) ≃ {a : Edge × Bool // endPoint a = v}
  /-- The sheet of a vertex. -/
  sheet : Vertex → Space → N
  /-- The band of an edge. -/
  band : Edge → Space → N
  isPositiveEmbedding_sheet : ∀ v, IsPositiveEmbedding o (sheet v)
  isPositiveEmbedding_band : ∀ e, IsPositiveEmbedding o (band e)
  band_eq_sheet : ∀ v i (u Y : ℝ), |u| ≤ 1 / 8 → |Y| ≤ 1 / 5 →
    band (portAt v i).1.1 !₂[u, portLevel (portAt v i).1.2 + Y, 0] =
      sheet v !₂[((i : ℕ) : ℝ) + u, ((i : ℕ) : ℝ) + Y, 0]
  eq_of_sheet_eq : ∀ v v' z z', sheet v z = sheet v' z' → v = v'
  eq_of_band_eq : ∀ e e', ∀ p ∈ bandRoom, ∀ p' ∈ bandRoom, band e p = band e' p' → e = e'
  band_ne_sheet : ∀ e v, ∀ p ∈ bandRoom, |p 0| ≤ 1 / 16 →
    ∀ z ∈ upperSide (degree v) ∪ lowerSide (degree v), band e p ≠ sheet v z
  band_mem : ∀ e, ∀ p ∈ bandRoom, p 0 ≤ 0 → p 2 = 0 → -(3 / 128) ≤ p 0 ∨ 2 ≤ |p 1| →
    band e p ∈ low
  band_notMem : ∀ e, ∀ p ∈ bandRoom,
    0 < p 0 ∨ |p 1| ≤ 1 ∧ (1 / 2 ≤ |p 2| ∨ p 0 ≤ -(1 / 32)) → band e p ∉ low
  sheet_mem : ∀ v, ∀ z ∈ upperSide (degree v), sheet v z ∈ low
  sheet_notMem : ∀ v, ∀ z ∈ lowerSide (degree v), sheet v z ∉ low

namespace ProbeCharts

variable {o : ManifoldOrientation I N} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set N} (P : ProbeCharts o endPoint low)

/-- The ends at a vertex in the order of its sheet. -/
def ends (v : Vertex) : List (Edge × Bool) := List.ofFn fun i => (P.portAt v i).1

/-- Each end is listed once, at its vertex. -/
theorem ends_spec (v : Vertex) :
    (P.ends v).Nodup ∧ ∀ a, a ∈ P.ends v ↔ endPoint a = v := by
  refine ⟨List.nodup_ofFn.2 (Subtype.val_injective.comp (P.portAt v).injective), fun a => ?_⟩
  rw [ends, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (P.portAt v i).2,
    fun h => ⟨(P.portAt v).symm ⟨a, h⟩, by rw [Equiv.apply_symm_apply]⟩⟩

/-- Points of the bands in their rooms have one edge and one point. -/
theorem band_inj {e e' : Edge} {p p' : Space} (hp : p ∈ bandRoom) (hp' : p' ∈ bandRoom)
    (h : P.band e p = P.band e' p') : e = e' ∧ p = p' := by
  obtain rfl := P.eq_of_band_eq e e' p hp p' hp' h
  exact ⟨rfl, (P.isPositiveEmbedding_band e).1.injective h⟩

/-- Points of the sheets have one vertex and one point. -/
theorem sheet_inj {v v' : Vertex} {z z' : Space} (h : P.sheet v z = P.sheet v' z') :
    v = v' ∧ z = z' := by
  obtain rfl := P.eq_of_sheet_eq v v' z z' h
  exact ⟨rfl, (P.isPositiveEmbedding_sheet v).1.injective h⟩

end ProbeCharts

end Canon.Skein

end
