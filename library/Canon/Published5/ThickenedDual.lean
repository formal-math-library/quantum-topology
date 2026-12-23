/-
The thickened fat graph dual to an ideal triangulation and the triangulated surface.
-/
import Canon.Published5.DualFatGraph
import Canon.Surface.IdealTriangulation.InteriorEdge

/-!
# The thickened dual fat graph of an ideal triangulation

Thickening a fat graph gives an open surface, `CombinatorialMap.surface`, which consists of a strip
on the left of every half-edge.  For the fat graph dual to an ideal triangulation of a surface
without boundary this is the triangulated surface.  Each strip goes to two triangles: half of it to
a part of the triangle where the half-edge starts and half of it to a part of the triangle where the
half-edge ends.

## Main definitions

* `Published5.IsTriangulationHomeomorph T Φ`: the homeomorphism `Φ` is the identification of the
  thickened dual fat graph with the surface.
-/

noncomputable section

open Surface Surface.IdealRealization unitInterval Set

namespace Published5

variable {S : Type*} [TopologicalSpace S] {F : Type} {E : Type*} (T : IdealTriangulation S F E)

/-- The coordinates of `spokePoint` are those of a point of the ideal triangle. -/
theorem spokePoint_mem (k j : Fin 3) (s : I) (y : Ico (0 : ℝ) 1) :
    (fun i => (1 - (y : ℝ)) * ((1 - s) * (1 / 3) + s * (if i = k + 2 then 0 else 1 / 2)) +
      y * (if i = j then 1 else 0)) ∈ idealTriangle := by
  obtain ⟨s, hs0, hs1⟩ := s
  obtain ⟨y, hy0, hy1⟩ := y
  have h (i : Fin 3) : 0 ≤ (1 - s) * (1 / 3) + s * (if i = k + 2 then 0 else 1 / 2) ∧
      (1 - s) * (1 / 3) + s * (if i = k + 2 then 0 else 1 / 2) ≤ 1 / 2 := by
    split_ifs <;> constructor <;> nlinarith
  have h' (i : Fin 3) : 0 ≤ y * (if i = j then 1 else 0) ∧ y * (if i = j then 1 else 0) ≤ y := by
    split_ifs <;> simp [hy0]
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ne_of_lt ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) (h i).1) (h' i).1
  · rw [Fin.sum_univ_three]
    fin_cases k <;> fin_cases j <;> simp <;> ring
  · nlinarith [h i, h' i]

/-- The point of the ideal triangle on the segment from a point `p` to the vertex `j`, at the
parameter `y`, where `p` is on the segment from the centre to the middle of the side `k`, at the
parameter `s`. -/
def spokePoint (k j : Fin 3) (s : I) (y : Ico (0 : ℝ) 1) : idealTriangle :=
  ⟨fun i => (1 - y) * ((1 - s) * (1 / 3) + s * (if i = k + 2 then 0 else 1 / 2)) +
    y * (if i = j then 1 else 0), spokePoint_mem k j s y⟩

/-- The image in the triangulated surface of the point `(x, y)` of the strip on the left of the
half-edge across the side `h` of a triangle.  The half-edge runs from the centre of this triangle to
the middle of the side, for `x ≤ 1 / 2`, and then to the centre of the next triangle; for fixed `x`
and growing `y` the point moves straight to the vertex on the left. -/
def dualFatGraph.strip (h : F × Fin 3) (x : I) (y : Ico (0 : ℝ) 1) : S :=
  if (x : ℝ) ≤ 1 / 2 then
    T.faceMap h.1 (spokePoint h.2 (h.2 + 1) (projIcc 0 1 zero_le_one (2 * x)) y)
  else
    T.faceMap (partner T.side h.1 h.2).1 (spokePoint (partner T.side h.1 h.2).2
      (partner T.side h.1 h.2).2 (projIcc 0 1 zero_le_one (2 * (1 - x))) y)

/-- The homeomorphism `Φ` is the **identification of the thickened fat graph dual to an ideal
triangulation with the triangulated surface**.  The surface has no boundary: the vertices of the
triangulation are the punctures, and every edge has a triangle on either side.  A half-edge of the
graph runs from the centre of its triangle through the middle of its side to the centre of the next
triangle, and `Φ` takes the strip on its left to the parts of the two triangles between the
half-edge and the ideal vertex on the left.

Convention: p.46 obtains the surface as the surface of the dual graph; this is the homeomorphism behind it, given as a condition that exactly one homeomorphism meets.

See more: fock-goncharov-moduli-local-systems p.46 -/
def IsTriangulationHomeomorph (Φ : (dualFatGraph T).surface ≃ₜ S) : Prop :=
  (∀ e, T.IsInteriorEdge e) ∧ ∀ (h : F × Fin 3) (x : I) (y : Ico (0 : ℝ) 1),
    Φ ((dualFatGraph T).stripPoint (.inl h) x y) = dualFatGraph.strip T h x y

end Published5
