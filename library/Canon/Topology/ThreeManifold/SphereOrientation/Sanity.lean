import Canon.Topology.ThreeManifold.SphereOrientation

noncomputable section

open Topology
open scoped Manifold ContDiff
open Metric Module

namespace ThreeSphereSanity

open ThreeSphere

/-- **The inhabitant.** The 3-sphere has an orientation with an oriented cube chart. -/
theorem exists_orientation_threeSphere :
    ∃ (o : ManifoldOrientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (β : C(SkeinCube, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      β ∈ SkeinCube.orientedCharts o :=
  ⟨orientation, cubeChart, cubeChart_mem_orientedCharts⟩

/-- The cube chart is a tame ball (as every oriented cube chart is). -/
theorem cubeChart_isTameBall : IsTameBall S3 cubeChart :=
  SkeinCube.isTameBall_of_mem_orientedCharts orientation cubeChart_mem_orientedCharts

/-- The cube lies in the set `|y| ≤ 2` on which the chart `Tf` is injective. -/
theorem cube_mem_Vset (q : SkeinCube) : q.1 ∈ Vset := by
  have h1 : -1 ≤ q.1.2.1 := q.2.1.2.1
  have h2 : q.1.2.1 ≤ 1 := q.2.2.2.1
  constructor
  · show -2 ≤ q.1.2.1
    linarith
  · show q.1.2.1 ≤ 2
    linarith

/-- The cube chart is injective (it is a chart, not a collapse). -/
theorem cubeChart_injective : Function.Injective cubeChart := fun q q' h =>
  Subtype.ext (Tf_injOn (cube_mem_Vset q) (cube_mem_Vset q') h)

/-- The cube chart is, by definition, the restriction to the cube of the chart `Tf`: not a
constant map and not another map of the cube. -/
theorem cubeChart_formula (q : SkeinCube) : cubeChart q = Tf q.1 := rfl

/-- The chart `Tf`, as a point of `ℝ⁴`, is `Nf` divided by its norm. -/
theorem coe_Tf (p : ℝ × ℝ × ℝ) : ((Tf p : S3) : E4) = ‖Nf p‖⁻¹ • Nf p := rfl

/-- The value of `Nf`: `(x, y, z) ↦ (cos (y/2), sin (y/2), z/4, x/4)`, coordinate by coordinate
(no two coordinates exchanged, no sign changed). -/
theorem Nf_formula (x y z : ℝ) :
    Nf (x, y, z) = !₂[Real.cos (y / 2), Real.sin (y / 2), z / 4, x / 4] := rfl

/-- **The meaning of the orientation, in both directions.** A basis `b` of the model space `E3`
has the orientation of `orientation` at `x` exactly when the determinant of the position vector
`x` followed by the images `J x (b 0), J x (b 1), J x (b 2)` of the basis under the differential
of the inclusion is positive. -/
theorem orientation_eq_iff (x : S3) (b : Basis (Fin 3) ℝ E3) :
    b.orientation = Orientation.reindex ℝ E3 (finCongr finrank_E3) (orientation.toFun x) ↔
      0 < D4 (Fin.cons (x : E4) fun i => J x (b i)) := by
  show b.orientation = Orientation.reindex ℝ E3 (finCongr finrank_E3) (oFun x) ↔
    0 < form (x : E4) (J x) b
  rw [reindex_oFun]
  exact orientation_eq_ray_iff b _ (form_ne_zero x)

/-- The same for a basis indexed as `ManifoldOrientation` indexes it, by `Fin (finrank ℝ E3)`: it
has the orientation `orientation.toFun x` exactly when the determinant of `x` followed by the
images of the basis (read in the order `0, 1, 2`) is positive. -/
theorem orientation_toFun_eq_iff (x : S3) (b : Basis (Fin (finrank ℝ E3)) ℝ E3) :
    b.orientation = orientation.toFun x ↔
      0 < D4 (Fin.cons (x : E4) fun i => J x (b.reindex (finCongr finrank_E3) i)) := by
  constructor
  · intro h
    exact pos_of_orientation_eq x b h
  · intro h
    have h1 := orientation_eq_of_pos x (b.reindex (finCongr finrank_E3)) h
    rw [Basis.orientation_reindex] at h1
    exact (Orientation.reindex ℝ E3 (finCongr finrank_E3)).injective h1

/-- A positive frame: the position vector of the chart followed by its three partial
derivatives, in the order `x, y, z`, has positive determinant. -/
theorem D4_Ff_pos (p : ℝ × ℝ × ℝ) :
    0 < D4 ![Ff p, fderiv ℝ Ff p (sb 0), fderiv ℝ Ff p (sb 1), fderiv ℝ Ff p (sb 2)] := by
  rw [D4_Ff]
  have : 0 < ‖Nf p‖ := norm_pos_iff.2 (Nf_ne_zero p)
  positivity

/-- **Non-example.** A basis with the opposite orientation at `x` is not positive for the
determinant: the orientation tells a frame from a frame of the opposite orientation. -/
theorem not_pos_of_orientation_eq_neg (x : S3) (b : Basis (Fin 3) ℝ E3)
    (h : b.orientation =
      -Orientation.reindex ℝ E3 (finCongr finrank_E3) (orientation.toFun x)) :
    ¬ 0 < D4 (Fin.cons (x : E4) fun i => J x (b i)) := by
  intro hpos
  have h1 := (orientation_eq_iff x b).2 hpos
  exact Module.Ray.ne_neg_self _ (h1.symm.trans h)

/-- The opposite orientation is not the orientation at any point. -/
theorem neg_orientation_toFun_ne (x : S3) : -orientation.toFun x ≠ orientation.toFun x :=
  fun h => Module.Ray.ne_neg_self _ h.symm

end ThreeSphereSanity
