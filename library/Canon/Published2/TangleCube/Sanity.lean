/-
The edges of the cube of resolutions have degree zero between the objects of its vertices, and these
objects make up the Khovanov complex.
-/
import Canon.Published2.TangleCube

/-!
# Tests of the objects of the cube of resolutions
-/

namespace Published2.TangleCube.Sanity

open BarNatan

variable (R : Type) [CommRing R] {k : ℕ}

/-- The first vertex of the cube has no shift. -/
theorem vertexObject_false (T : TangleDiagram k) :
    vertexObject R T (fun _ => false) = .of R (T.smoothing fun _ => false) 0 := by
  simp [vertexObject, cubeHeight]

/-- The last vertex of the cube is shifted by the number of crossings. -/
theorem vertexObject_true (T : TangleDiagram k) :
    vertexObject R T (fun _ => true) = .of R (T.smoothing fun _ => true) T.numCrossings := by
  simp [vertexObject, cubeHeight]

/-- The cobordism along an edge of the cube has degree `0` between the objects at its ends. -/
theorem edge_mem_shiftedHom (T : TangleDiagram k) {s s' : T.State} (h : IsCubeEdge s s') :
    Cob3Dotl.homMk R (DottedCobordism.ofCobordism (T.cubeCob s s')) ∈
      Cob3Dotl.shiftedHom R (vertexObject R T s).obj (vertexObject R T s').obj := by
  have h1 := Cob3Dotl.homMk_mem_homogeneous (R := R) (DottedCobordism.ofCobordism (T.cubeCob s s'))
  have h2 : (DottedCobordism.ofCobordism (T.cubeCob s s')).deg =
      (cubeHeight s : ℤ) - cubeHeight s' := by
    rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_ofCobordism,
      T.degree_cubeCob_of_isCubeEdge h]
  rw [h2] at h1
  exact h1

/-- The chain objects of the Khovanov complex of an oriented diagram with `n₊` positive and `n₋`
negative crossings are direct sums of the objects at vertices, shifted by `n₊ - 2 n₋`. -/
theorem dottedKhovanovComplex_X {w : List Bool} (T : OrientedTangleDiagram w)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (r : ℤ)
    (a : ((dottedKhovanovComplex R T lo so).obj.X r).ι) : ∃ s : T.State,
      (cubeHeight s : ℤ) = r + T.numNegative ∧ ((dottedKhovanovComplex R T lo so).obj.X r).X a =
        ShiftedDotted.of R (Cob3Dotl.smoothing R (vertexObject R T.toTangleDiagram s).obj.obj)
          ((vertexObject R T.toTangleDiagram s).obj.shift + T.numPositive - 2 * T.numNegative) := by
  have hs : (cubeHeight (cubeVertex so T.numNegative r a) : ℤ) = r + T.numNegative := by
    simpa [cubeLayer] using cubeVertex_mem so T.numNegative r a
  refine ⟨cubeVertex so T.numNegative r a, hs, ?_⟩
  have hm : (vertexObject R T.toTangleDiagram (cubeVertex so T.numNegative r a)).obj.shift +
      T.numPositive - 2 * T.numNegative = r + T.numPositive - T.numNegative := by
    change (cubeHeight (cubeVertex so T.numNegative r a) : ℤ) + _ - _ = _
    rw [hs]
    ring
  rw [hm]
  rfl

end Published2.TangleCube.Sanity
