/-
The maps of graded skein modules given by a solid torus around a fibre of `Σ × S¹`.
-/
import Canon.Lemmas.Skein.ModTwoGrading
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Manifold.Orientation.Euclidean
import Canon.Surface.Torus

/-!
# The solid torus around a fibre of `Σ × S¹`

An orientation-preserving embedding `φ` of the disc into a surface `Σ` gives the embedding
`φ × id` of the solid torus into `Σ × S¹`, whose image surrounds the fibre through `φ 0`.
Pushing links forward takes the degree `y ∈ ℤ/2` part of the skein module of the solid torus to
the degree `(0, y)` part of that of `Σ × S¹`; for `y = 0, 1` these are the maps `i₀`, `i₁` of
Gilmer and Masbaum.

## Main definitions

* `Skein.fibreLoop X p`: the class of the circle through `(p, 1)` in `X × S¹`.
* `Skein.solidTorusInclusion`: the maps `i₀` and `i₁`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The element of `π₁(X × S¹, (p, 1))` given by the fibre through `p`, run once anticlockwise. -/
def fibreLoop (X : Type*) [TopologicalSpace X] (p : X) :
    FundamentalGroup (X × Circle) (p, (1 : Circle)) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (FundamentalGroup.circleLoop ⟨fun θ : Circle => (p, θ), by fun_prop⟩))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [ConnectedSpace F]

/-- The map `i_y : K_y(D² × S¹) → K_(0,y)(Σ × S¹)`, for `y ∈ ℤ/2`, of an orientation-preserving
smooth embedding `φ` of the disc into the oriented surface `Σ`: framed links of the solid torus
are pushed forward along `φ × id`.  The degree `y` of the solid torus is `y` times the class of
its core, and the degree `(0, y)` is `y` times the class of the fibre through `φ 0`.  Both
products carry the product orientation, surface first.

See more: gilmer-masbaum-skein-surface-times-circle p.3
Convention: the disc is the open one, diffeomorphic to `ℝ²` with centre `0`, since links avoid the boundary; the circle is oriented anticlockwise; any connected oriented manifold `F` may stand for the surface (an embedding exists only in dimension two), any commutative ring and unit for `ℚ(A)`. -/
def solidTorusInclusion (oF : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (φ : EuclideanSpace ℝ (Fin 2) → F) (hφ : ContMDiff (𝓡 2) I ∞ φ)
    (hinj : Function.Injective φ) (hor : (Manifold.Orientation.euclidean 2).Preserves oF φ)
    (y : ZMod 2) :
    SkeinModule.gradedPart ((Manifold.Orientation.euclidean 2).prod Surface.circleOrientation) R A
        (0, 1) (ModTwoClass.of (fibreLoop (EuclideanSpace ℝ (Fin 2)) 0) ^ y.val) →ₗ[R]
      SkeinModule.gradedPart (oF.prod Surface.circleOrientation) R A
        (φ 0, 1) (ModTwoClass.of (fibreLoop F (φ 0)) ^ y.val) :=
  (SkeinModule.map ((Manifold.Orientation.euclidean 2).prod Surface.circleOrientation)
    (oF.prod Surface.circleOrientation) R A (Prod.map φ id)).restrict fun _ ha =>
      SkeinModule.map_mem_gradedPart _ R A _ _ ⟨Prod.map φ id, hφ.continuous.prodMap continuous_id⟩
        (hφ.prodMap contMDiff_id) (hinj.prodMap Function.injective_id)
        (hor.prodMap (Manifold.Orientation.Preserves.id _) (hφ.mdifferentiable (by simp))
          mdifferentiable_id) (fibreLoop _ 0) y.val ha

end Skein
