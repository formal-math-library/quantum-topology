/-
Tests for the longitudes of a family of disjoint solid tori.
-/
import Canon.Published2.SolidTori.Longitude
import Canon.Published2.SolidTori.Meridian.Sanity
import Canon.Published2.SolidTorus.Boundary

/-!
# Tests for longitudes of solid tori

The longitude of a solid torus of revolution in three-space is null-homotopic in the complement of
the core, while the longitude of the standard solid torus is not.  Every longitude is homotopic to
the core inside its solid torus, and the longitude of a tube of a knot in the 3-sphere is a parallel
of the knot in the library's sense.
-/

namespace Published2.SolidTori.LongitudeSanity

open Metric Topology MeridianSanity

/-- The longitude of the first of two solid tori of revolution is null-homotopic in the complement
of the two cores: it bounds a disc between the two solid tori. -/
theorem nullhomotopic_longitude_revolutionPair :
    (longitude isDisjointFamily_pair false 1).Nullhomotopic :=
  nullhomotopic_longitude_pair _ fun _ => rfl

/-- The standard solid torus `S¹ × D²`, embedded in itself. -/
theorem isDisjointFamily_id :
    IsDisjointFamily fun _ : Unit => (id : Circle × closedBall (0 : ℂ) 1 → _) :=
  ⟨fun _ => IsEmbedding.id, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩

/-- In the standard solid torus the longitude is not null-homotopic: it runs once along the core. -/
theorem not_nullhomotopic_longitude_id (u : Circle) :
    ¬ (longitude isDisjointFamily_id () u).Nullhomotopic :=
  Circle.not_nullhomotopic_of_comp_eq_id _
    (⟨fun x => (x : Circle × closedBall (0 : ℂ) 1).1, by fun_prop⟩ :
      C(coresComplement fun _ : Unit => (id : Circle × closedBall (0 : ℂ) 1 → _), Circle))
    fun _ => rfl

/-- The longitude is homotopic to the core, through parallel curves in the solid torus. -/
theorem homotopic_core {X ι : Type*} [TopologicalSpace X]
    {ν : ι → Circle × closedBall (0 : ℂ) 1 → X} (h : IsDisjointFamily ν) (i : ι) (u : Circle) :
    ∃ F : C(unitInterval × Circle, X), (∀ p, F p ∈ Set.range (ν i)) ∧
      (∀ z, F (0, z) = ν i (z, 0)) ∧ ∀ z, F (1, z) = longitude h i u z := by
  have hm (p : unitInterval × Circle) : ((p.1 : ℝ) : ℂ) * u ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2
  exact ⟨⟨fun p => ν i (p.2, ⟨_, hm p⟩), (h.isEmbedding i).continuous.comp (by fun_prop)⟩,
    fun p => ⟨_, rfl⟩, fun z => congrArg (fun w => ν i (z, w)) (Subtype.ext (by simp)),
    fun z => congrArg (fun w => ν i (z, w)) (Subtype.ext (by simp))⟩

/-- The longitude of a tube of a knot in the 3-sphere is the parallel, in the library's sense, which
does not wind around the knot. -/
theorem parallel_knotTube {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (T : KnotTube f)
    (h : IsDisjointFamily fun _ : Unit => T.toFun) (t : unitInterval) :
    (T.parallel (ContinuousMap.const Circle 1) rfl t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      longitude h () 1 (Circle.exp (2 * Real.pi * t)) := rfl

/-- The longitude and the meridian meet in the point where the two coordinates are `z` and `u`. -/
theorem longitude_eq_meridian {X ι : Type*} [TopologicalSpace X]
    {ν : ι → Circle × closedBall (0 : ℂ) 1 → X} (h : IsDisjointFamily ν) (i : ι) (z u : Circle) :
    longitude h i u z = meridian h i z u := rfl

/-- The longitude is the longitude `S¹ × {u}` of the boundary torus of `S¹ × D²`, carried over by
the parametrisation of the solid torus. -/
theorem longitude_eq_boundaryMap {X ι : Type*} [TopologicalSpace X]
    {ν : ι → Circle × closedBall (0 : ℂ) 1 → X} (h : IsDisjointFamily ν) (i : ι) (z u : Circle) :
    longitude h i u z = ν i (SolidTorus.boundaryMap (SolidTorus.longitude u z)) := rfl

end Published2.SolidTori.LongitudeSanity
