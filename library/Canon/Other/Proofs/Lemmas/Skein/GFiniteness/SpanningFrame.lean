import Canon.Other.Proofs.Lemmas.Skein.Finiteness.GraphModels
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Collar

/-!
# Frames of cubes for spanning in a thickened graph

A frame chooses a cube at every vertex and one across the middle of every edge. The first meet the
slabs only beyond `3 / 2` from their middles, the second only up to `3 / 2 + scale * band`, and
in the band where both are present both are affine in the coordinates of the slab and differ by a
translation, so that a flat square there is flat and upright in both.

## Main definitions

* `Canon.Skein.GraphModel.SpanningFrame`: cubes at the vertices and across the edges.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.GraphModel

open RibbonTangle (Space)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

/-- Cubes at the vertices and across the edges of a thickened graph. The exits of the ends of the
edges are on the bottom faces of the cubes at the vertices and on the top faces of those across
the edges; near them both are affine in the slab, with one scale. Away from the exits the planar
middle parts of either kind of cube keep off the other kind, and thin lanes along the axes of the
slabs cross the faces only at the exits. -/
structure SpanningFrame (Γ : GraphModel o) where
  /-- The cubes at the vertices. -/
  star : Γ.Vertex → Space → M
  /-- The cubes across the edges. -/
  mid : Γ.Edge → Space → M
  /-- The place of an end on the bottom face of the cube of its vertex. -/
  exit : Γ.Edge × Bool → ℝ
  /-- The place of an end on the top face of the cube across its edge. -/
  top : Γ.Edge × Bool → ℝ
  /-- The scale of the cubes near the exits. -/
  scale : ℝ
  /-- The size of the boxes about the exits on which the cubes are affine. -/
  size : ℝ
  /-- The depth of the band in which both kinds of cubes are present. -/
  band : ℝ
  /-- The bound on the lanes. -/
  lane : ℝ
  /-- The depth of the collars which lanes cross only at the exits. -/
  collar : ℝ
  scale_pos : 0 < scale
  band_pos : 0 < band
  band_lt_size : band < size
  size_le : size ≤ 1 / 8
  scale_mul_le : scale * (size + band) ≤ 1 / 30
  lane_pos : 0 < lane
  lane_le : lane ≤ scale * size
  lane_le_one : lane ≤ 1
  collar_pos : 0 < collar
  isPositiveEmbedding_star : ∀ v, IsPositiveEmbedding o (star v)
  isPositiveEmbedding_mid : ∀ e, IsPositiveEmbedding o (mid e)
  range_star : ∀ v, range (star v) ⊆ Γ.ball v '' Metric.ball 0 3
  range_mid : ∀ e, range (mid e) ⊆ Γ.tube e '' {p ∈ openSlab | |p 0| < 5 / 3}
  exit_mem : ∀ h, |exit h| + 2 * size < 1 / 2
  top_mem : ∀ h, |top h| + 2 * size < 1 / 2
  exit_sep : ∀ h h', h ≠ h' → Γ.endPoint h = Γ.endPoint h' → 2 * size < |exit h - exit h'|
  top_sep : ∀ e, top (e, true) + 2 * size < top (e, false)
  star_eq : ∀ e s, ∀ z : Space, |z 0 - exit (e, s)| ≤ size → |z 1 + 1| ≤ size → |z 2| ≤ size →
    star (Γ.endPoint (e, s)) z = Γ.tube e !₂[endSign s * (3 / 2 + scale * (z 1 + 1)),
      -(endSign s * scale * (z 0 - exit (e, s))), scale * z 2]
  mid_eq : ∀ e s, ∀ z : Space, |z 0 - top (e, s)| ≤ size → |z 1 - 1| ≤ size → |z 2| ≤ size →
    mid e z = Γ.tube e !₂[endSign s * (3 / 2 + scale * band + scale * (z 1 - 1)),
      -(endSign s * scale * (z 0 - top (e, s))), scale * z 2]
  star_slab : ∀ v e, ∀ z ∈ closedBox, ∀ p ∈ openSlab, star v z = Γ.tube e p →
    ∃ s, Γ.endPoint (e, s) = v ∧ 3 / 2 ≤ endSign s * p 0
  mid_slab : ∀ e, ∀ z ∈ closedBox, ∀ p ∈ openSlab, mid e z = Γ.tube e p →
    |p 0| ≤ 3 / 2 + scale * band
  star_central : ∀ h, ∀ q : Space, |q 0| ≤ 3 / 4 → q 1 ∈ Icc (-1 + size) (3 / 4) → q 2 = 0 →
    star (Γ.endPoint h) q ∉ mid h.1 '' closedBox
  mid_central : ∀ e, ∀ q : Space, |q 0| ≤ 3 / 4 → q 1 ∈ Icc (-(3 / 4)) (1 - size) → q 2 = 0 →
    ∃ p ∈ openSlab, |p 0| < 3 / 2 ∧ mid e q = Γ.tube e p
  star_ball : ∀ v, Γ.ball v '' Metric.closedBall 0 (12 / 5) ⊆
    star v '' {z | z ∈ modelBox ∧ -1 + collar < z 1}
  star_lane : ∀ e s, ∀ p ∈ openSlab, 1 / 2 ≤ endSign s * p 0 → |p 0| ≤ 5 / 3 → |p 1| ≤ lane →
    p 2 = 0 → (3 / 2 ≤ endSign s * p 0 → Γ.tube e p ∈ star (Γ.endPoint (e, s)) '' closedBox) ∧
    ∀ z ∈ closedBox, star (Γ.endPoint (e, s)) z = Γ.tube e p →
      (|z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1) ∧
      (z 1 ≤ -1 + collar → |z 0 - exit (e, s)| < size ∧ |z 1 + 1| < size ∧ |z 2| < size)
  mid_lane : ∀ e, ∀ p ∈ openSlab, |p 0| ≤ 5 / 3 → |p 1| ≤ lane → p 2 = 0 →
    (|p 0| ≤ 3 / 2 + scale * band → Γ.tube e p ∈ mid e '' closedBox) ∧
    ∀ z ∈ closedBox, mid e z = Γ.tube e p → (|z 0| < 1 ∧ |z 2| < 1 ∧ -1 < z 1) ∧
      (1 - collar ≤ z 1 →
        ∀ s, 0 ≤ endSign s * p 0 →
          |z 0 - top (e, s)| < size ∧ |z 1 - 1| < size ∧ |z 2| < size)

namespace SpanningFrame

variable {Γ : GraphModel o} (F : Γ.SpanningFrame)

/-- The size is positive. -/
lemma size_pos : 0 < F.size := F.band_pos.trans F.band_lt_size

/-- The length of framing vectors of one unit of a slab. -/
def unit : ℝ := F.scale⁻¹

/-- The unit is positive. -/
lemma unit_pos : 0 < F.unit := inv_pos.2 F.scale_pos

/-- The cubes at the vertices lie in the thickening. -/
lemma star_mem_region (v : Γ.Vertex) (z : Space) : F.star v z ∈ Γ.regionOpens :=
  .inl (mem_iUnion.2 ⟨v, F.range_star v (mem_range_self z)⟩)

/-- The cubes across the edges lie in the thickening. -/
lemma mid_mem_region (e : Γ.Edge) (z : Space) : F.mid e z ∈ Γ.regionOpens := by
  obtain ⟨p, ⟨hp, -⟩, he⟩ := F.range_mid e (mem_range_self z)
  exact .inr (mem_iUnion.2 ⟨e, p, hp, he⟩)

/-- In the band the cube of a vertex and the cube across the edge differ by a translation. -/
lemma mid_eq_star (e : Γ.Edge) (s : Bool) {z : Space} (h0 : |z 0 - F.top (e, s)| ≤ F.size)
    (h1 : |z 1 - 1| ≤ F.size) (h1' : |z 1 - 1 + F.band| ≤ F.size) (h2 : |z 2| ≤ F.size) :
    F.mid e z = F.star (Γ.endPoint (e, s))
      !₂[z 0 - F.top (e, s) + F.exit (e, s), z 1 - 2 + F.band, z 2] := by
  rw [F.mid_eq e s z h0 h1 h2, F.star_eq e s]
  · congr 1
    ext i
    fin_cases i <;> simp
    ring_nf
    simp
  · simpa using h0
  · simpa [show z 1 - 2 + F.band + 1 = z 1 - 1 + F.band by ring] using h1'
  · simpa using h2

end SpanningFrame

end Canon.Skein.GraphModel
