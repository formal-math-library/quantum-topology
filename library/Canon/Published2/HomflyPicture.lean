import Canon.Homfly.BallSkein

/-!
# The pictures of the framed Homfly skein relations

The skein relations compare framed oriented links that differ in a cube, where they show a crossing,
its oriented smoothing or a curl. A picture is given by its framed points: the points with the
directions of the strand there and of its framing, the latter up to multiples of the former.

## Main definitions

* `Published2.HomflyPicture.positiveCrossing`, `Published2.HomflyPicture.negativeCrossing`: the
  two crossings.
* `Published2.HomflyPicture.smoothing`: their oriented smoothing.
* `Published2.HomflyPicture.curl k`: the strand with `k` positive curls.
-/

noncomputable section

namespace Published2.HomflyPicture

/-- The picture of a **positive crossing**, the term `L₊` of the relation `x⁻¹ L₊ - x L₋ = z L₀`:
the framed points of two strands over the axes of the plane. The upper one runs in the direction of
the first coordinate, the lower one in that of the second.

See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.4
Convention: the strands have the blackboard framing, the vertical direction. -/
def positiveCrossing :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  Homfly.positiveCrossing

/-- The picture of a **negative crossing**, the term `L₋` of the relation `x⁻¹ L₊ - x L₋ = z L₀`:
the positive crossing with the two strands at each other's height.

See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.4
Convention: the strands have the blackboard framing, the vertical direction. -/
def negativeCrossing :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  Homfly.negativeCrossing

/-- The picture of the **oriented smoothing** of a crossing, the term `L₀` of the relation
`x⁻¹ L₊ - x L₋ = z L₀`: two arcs in the plane, each of which comes in along one axis and goes out
along the other one.

See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.4
Convention: the arcs have the blackboard framing, the vertical direction. -/
def smoothing :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  Homfly.orientedSmoothing

/-- The picture of a strand with `k` **positive curls**, for negative `k` with `-k` negative ones:
a straight strand whose framing makes `k` right-handed turns. In the skein a positive curl is the
factor `x v⁻¹`.

See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.4
Convention: the curls of the diagram are pulled straight, which turns the blackboard framing. -/
def curl (k : ℤ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  Homfly.twistedStrand k

end Published2.HomflyPicture
