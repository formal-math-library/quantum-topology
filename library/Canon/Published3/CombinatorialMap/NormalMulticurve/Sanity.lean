import Canon.Published3.CombinatorialMap.NormalMulticurve
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.Links3.CombinatorialMap.NormalMulticurve

/-!
# Tests for normal curves on a triangulated surface

The example is the torus glued from two triangles, `thetaTorus.dual`: it has one vertex, the
triangles have the sides `0, 1, 2` and `3, 4, 5`, and the side `i` is glued to the side `i + 3`.

* The solutions of the matching equations on the torus, and the formula that gives the numbers of
  arcs at the corners of a triangle from the numbers of crossings with its sides.
* Every solution of the matching equations comes from a multicurve.
* Curves on the torus: one that crosses two edges, the circle around the vertex, and both together.
  A single arc, an arc with the wrong direction and arcs in the wrong order are no multicurve.
* Reversing the directions of a multicurve gives a multicurve.
-/

namespace Published3.CombinatorialMap.NormalMulticurveTest

open CombinatorialMapB

/-! ### Corner coordinates -/

/-- The faces of the example are triangles. -/
theorem isTrivalent_dual : thetaTorus.dual.dual.IsTrivalent := by
  decide

/-- The number of crossings with a side is the sum over the two corners at its ends. -/
theorem sideWeight_torus (d : Fin 6) :
    sideWeight thetaTorus.dual ![1, 2, 4, 8, 16, 32] d = ![3, 6, 5, 24, 48, 40] d := by
  revert d
  decide

/-- On the torus the matching equations say that opposite corners have equally many arcs. -/
theorem mem_cornerCoordinates_torus (w : Fin 6 → ℕ) :
    w ∈ cornerCoordinates thetaTorus.dual ↔ w 3 = w 0 ∧ w 4 = w 1 ∧ w 5 = w 2 := by
  have h : w ∈ cornerCoordinates thetaTorus.dual ↔
      ∀ d, sideWeight thetaTorus.dual w (thetaTorus.dual.flip d) =
        sideWeight thetaTorus.dual w d := Iff.rfl
  have e : ∀ d, (thetaTorus.dual.flip d, thetaTorus.dual.dual.rot d) =
      (![3, 4, 5, 0, 1, 2] d, ![1, 2, 0, 4, 5, 3] d) := by decide
  simp only [Prod.mk.injEq] at e
  simp only [h, sideWeight, e, Fin.forall_fin_succ]
  simp
  omega

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- In a triangle the numbers of crossings with the sides determine the numbers of arcs at the
corners: twice the number at a corner is the number of crossings with the two sides at the corner
less that with the opposite side. -/
theorem two_mul_corner (hM : M.dual.IsTrivalent) (w : D → ℕ) (d : D) :
    2 * w d + sideWeight M w (M.dual.rot d) =
      sideWeight M w d + sideWeight M w (M.dual.rot (M.dual.rot d)) := by
  simp only [sideWeight, (hM d).1]
  omega

/-- A vector of natural numbers satisfies the matching equations exactly when it gives the numbers
of arcs of a multicurve at the corners. -/
theorem mem_cornerCoordinates_iff (w : D → ℕ) :
    w ∈ cornerCoordinates M ↔ ∃ γ : NormalMulticurve M, ∀ d, (γ.arcs d).length = w d := by
  constructor
  · intro hw
    obtain ⟨γ, hγ⟩ := NormalMulticurve.exists_corners_eq M ⟨w, hw⟩
    exact ⟨γ, fun d => congrFun (congrArg Subtype.val hγ) d⟩
  · rintro ⟨γ, hγ⟩
    rw [← funext hγ]
    exact γ.corners.2

/-! ### Multicurves -/

/-- The circles around the vertices form a multicurve. -/
theorem exists_vertexCircles : ∃ γ : NormalMulticurve M, ∀ d, γ.arcs d = [true] :=
  ⟨⟨fun _ => [true], fun _ => rfl⟩, fun _ => rfl⟩

/-- A multicurve with all directions reversed is a multicurve. -/
theorem exists_reverse (γ : NormalMulticurve M) :
    ∃ γ' : NormalMulticurve M, ∀ d, γ'.arcs d = (γ.arcs d).map not := by
  have h (d : D) : sideCrossings M (fun d => (γ.arcs d).map not) d =
      (sideCrossings M γ.arcs d).map not := by
    simp only [sideCrossings, List.map_append, List.map_reverse]
  refine ⟨⟨fun d => (γ.arcs d).map not, fun d => ?_⟩, fun _ => rfl⟩
  rw [h, h, γ.glue, List.map_reverse]

/-- On the torus a closed curve crosses two of the edges once: it cuts off one corner of each
triangle, the one on its left and the other on its right. -/
theorem exists_curve_torus :
    ∃ γ : NormalMulticurve thetaTorus.dual, γ.arcs = ![[true], [], [], [false], [], []] :=
  ⟨⟨_, by decide⟩, rfl⟩

/-- The two arcs of this curve cannot both have their corners on the left. -/
theorem not_exists_curve_torus :
    ¬∃ γ : NormalMulticurve thetaTorus.dual, γ.arcs = ![[true], [], [], [true], [], []] := by
  rintro ⟨γ, h⟩
  have h0 := γ.glue 0
  rw [h] at h0
  exact absurd h0 (by decide)

/-- A single arc is no multicurve. -/
theorem not_exists_arc_torus :
    ¬∃ γ : NormalMulticurve thetaTorus.dual, γ.arcs = ![[true], [], [], [], [], []] := by
  rintro ⟨γ, h⟩
  have h0 := γ.glue 0
  rw [h] at h0
  exact absurd h0 (by decide)

/-- The same curve together with the circle around the vertex, whose arcs are nearer to the
corners. -/
theorem exists_curve_and_circle_torus :
    ∃ γ : NormalMulticurve thetaTorus.dual,
      γ.arcs = ![[true, true], [true], [true], [true, false], [true], [true]] :=
  ⟨⟨_, by decide⟩, rfl⟩

/-- The arcs of the curve cannot lie between the corners and the arcs of the circle. -/
theorem not_exists_curve_and_circle_torus :
    ¬∃ γ : NormalMulticurve thetaTorus.dual,
      γ.arcs = ![[true, true], [true], [true], [false, true], [true], [true]] := by
  rintro ⟨γ, h⟩
  have h0 := γ.glue 0
  rw [h] at h0
  exact absurd h0 (by decide)

/-- The corner coordinates of the curve with the circle. -/
theorem corners_curve_and_circle_torus (γ : NormalMulticurve thetaTorus.dual)
    (h : γ.arcs = ![[true, true], [true], [true], [true, false], [true], [true]]) :
    γ.corners.1 = ![2, 1, 1, 2, 1, 1] := by
  funext d
  show (γ.arcs d).length = _
  rw [h]
  revert d
  decide

end Published3.CombinatorialMap.NormalMulticurveTest
