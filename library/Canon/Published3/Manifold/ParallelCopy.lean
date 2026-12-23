/-
Parallel copies of a framed immersed sphere.
-/
import Canon.Manifold.ImmersedSurface
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Parallel copies of framed immersed spheres

A framed immersed sphere in a 4-manifold has a parallel copy along every vector of its framing whose
pushoff has only transverse double points.

## Main definition

* `Published3.parallelCopy g v hv`: the parallel copy of the framed immersed sphere `g` along `v`.
-/

open Function Set
open scoped Manifold ContDiff

namespace Published3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- Moving a framed immersed sphere by a vector in every fibre keeps it an immersion. -/
private theorem bijective_mfderiv_translate (g : Manifold.FramedImmersedSphere M)
    (v : EuclideanSpace ℝ (Fin 2))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) (fun q => g.toFun (q.1, v + q.2)) p) := by
  let Φ : Diffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∞ :=
    { toEquiv := (Equiv.refl _).prodCongr (Equiv.addLeft v)
      contMDiff_toFun := contMDiff_fst.prodMk ((contMDiff_const (c := v)).add contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk ((contMDiff_const (c := -v)).add contMDiff_snd) }
  have h : mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) (g.toFun ∘ Φ) p = _ :=
    mfderiv_comp p ((g.contMDiff (Φ p)).mdifferentiableAt (by simp))
      ((Φ.contMDiff p).mdifferentiableAt (by simp))
  change Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) (g.toFun ∘ Φ) p)
  rw [h]
  exact (g.bijective_mfderiv (Φ p)).comp (Φ.mfderivToContinuousLinearEquiv (by simp) p).bijective

/-- The **parallel copy** of a framed immersed sphere along a vector `v` of its framing: the sphere
is moved by `v` in every fibre of its immersed tubular neighbourhood and keeps the framing. Its core
is the pushoff along `v`, which must have only transverse double points.

See more: standard textbooks
Convention: the tubular neighbourhood is an immersion of the product of the sphere with the whole plane, so `v` may have any length. -/
def parallelCopy (g : Manifold.FramedImmersedSphere M) (v : EuclideanSpace ℝ (Fin 2))
    (hv : Manifold.HasTransverseDoublePointsOn (𝓡 2) (g.pushoff v) univ) :
    Manifold.FramedImmersedSphere M where
  toFun p := g.toFun (p.1, v + p.2)
  contMDiff := g.contMDiff.comp
    (contMDiff_fst.prodMk ((contMDiff_const (c := v)).add contMDiff_snd))
  bijective_mfderiv := bijective_mfderiv_translate g v
  mem_interior p := g.mem_interior _
  doublePoints := by
    simp only [add_zero]
    exact hv

end Published3
