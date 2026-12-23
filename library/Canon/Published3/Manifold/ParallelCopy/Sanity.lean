/-
Tests of parallel copies of framed immersed spheres.
-/
import Canon.Lemmas.Links3.Manifold.RoundSphere
import Canon.Published3.Manifold.ParallelCopy

/-!
# Parallel copies of framed immersed spheres, tested

The core of a parallel copy is the pushoff, parallel copies of parallel copies are parallel copies
along the sum of the vectors, and the sphere itself is its copy along zero. The round sphere in the
half-space has parallel copies along all vectors, which miss it. The intersection number of a sphere
with a parallel copy is the one of the sphere with itself.
-/

namespace Published3.ParallelCopySanity

open Function Set Filter Manifold
open scoped Topology ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] (g : FramedImmersedSphere M) (v w : EuclideanSpace ℝ (Fin 2))

/-- The core of the parallel copy is the pushoff. -/
theorem core_parallelCopy (hv : HasTransverseDoublePointsOn (𝓡 2) (g.pushoff v) univ) :
    (parallelCopy g v hv).core = g.pushoff v := by
  ext x
  exact congrArg (fun u => g.toFun (x, u)) (add_zero v)

/-- The pushoffs of the parallel copy are those of the sphere along the sums of the vectors. -/
theorem pushoff_parallelCopy (hv : HasTransverseDoublePointsOn (𝓡 2) (g.pushoff v) univ) :
    (parallelCopy g v hv).pushoff w = g.pushoff (v + w) :=
  rfl

/-- A framed immersed sphere is determined by its immersion. -/
theorem framedImmersedSphere_ext {g h : FramedImmersedSphere M} (e : g.toFun = h.toFun) :
    g = h := by
  cases g
  cases h
  cases e
  rfl

/-- The parallel copy along zero is the sphere itself. -/
theorem parallelCopy_zero : parallelCopy g 0 g.doublePoints = g :=
  framedImmersedSphere_ext (funext fun p => congrArg (fun u => g.toFun (p.1, u)) (zero_add p.2))

/-- A parallel copy of a parallel copy is a parallel copy. -/
theorem parallelCopy_parallelCopy
    (hv : HasTransverseDoublePointsOn (𝓡 2) (g.pushoff v) univ)
    (hw : HasTransverseDoublePointsOn (𝓡 2) ((parallelCopy g v hv).pushoff w) univ) :
    parallelCopy (parallelCopy g v hv) w hw = parallelCopy g (v + w) hw :=
  framedImmersedSphere_ext
    (funext fun p => congrArg (fun u => g.toFun (p.1, u)) (add_assoc v w p.2).symm)

/-- The round sphere has a parallel copy along every vector, and the copies along nonzero vectors
miss it. -/
theorem exists_parallelCopy_roundSphere (hv : v ≠ 0) :
    ∃ h, ∀ x y, (parallelCopy roundSphere v h).core x ≠ roundSphere.core y := by
  refine ⟨hasTransverseDoublePointsOn_of_injective (injective_pushoff_roundSphere v),
    fun x y h => hv ?_⟩
  rw [core_parallelCopy] at h
  exact eq_of_pushoff_roundSphere h

/-- The intersection number of a sphere with itself is the number of its signed intersections with
the small parallel copies. -/
theorem intersectionNumber_parallelCopy {o : Orientation (𝓡∂ 4) M} {k : ℤ}
    (h : g.HasIntersectionNumber o (sphereOrientation 2) g.core k) :
    ∀ᶠ v in 𝓝[≠] 0, ∀ hv, intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o g.core
      (parallelCopy g v hv).core = k :=
  h.mono fun v hk hv => by rw [core_parallelCopy, hk.2]

end Published3.ParallelCopySanity
