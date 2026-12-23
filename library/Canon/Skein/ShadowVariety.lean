/-
The variety of classical shadows of the skein algebra of a surface: the affine scheme over the
complex numbers with the centre as coordinate ring.
-/
import Canon.Skein.Algebra
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-!
# The variety of classical shadows

Frohman, Kania-Bartoszynska and Lê attach to the Kauffman bracket skein algebra `K_ζ(F)` of a
surface `F` of finite type at a root of unity `ζ` an affine variety `Y_ζ(F)`, the variety of
classical shadows.  Its coordinate ring is the centre `Z_ζ(F)` of the skein algebra and its
points are the maximal ideals of the centre.  An irreducible representation of the skein algebra
of finite dimension determines a point of this variety, its classical shadow.

## Main definitions

* `Skein.shadowVariety o ζ`: the affine scheme over `ℂ` whose coordinate ring is the centre of
  the skein algebra of the oriented surface at `ζ`.
-/

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The **variety of classical shadows** `Y_ζ(F)` of the Kauffman bracket skein algebra `K_ζ(F)`
of an oriented surface `F` at a complex number `ζ ≠ 0`: the affine algebraic variety over `ℂ`
whose coordinate ring is the centre `Z_ζ(F)` of `K_ζ(F)`.  It is built as an affine scheme over
`Spec ℂ`: the spectrum of the centre, with the structure map dual to the inclusion of the
scalars.  The points of the variety are the closed points of this scheme, the maximal ideals of
the centre; its ring of regular functions, the global sections, is the centre.

See more: fkl-unicity p.31
See more: fkl-unicity p.31
Convention: a variety is written as a scheme over the base field, so the non-closed points, the primes of the centre that are not maximal, are added to the set `MaxSpec` of the source. Wider than the source: defined for every oriented manifold `F` and every unit `ζ` of `ℂ`; finite type of the surface and `ζ` a root of unity, which make the centre a finitely generated domain, are not asked. -/
def shadowVariety [T2Space F] (o : Manifold.Orientation I F) (ζ : ℂˣ) :
    Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)))))

end Skein
