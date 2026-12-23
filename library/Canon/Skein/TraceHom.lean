/-
The trace homomorphism of a representation on the skein algebra of a surface at `A = -1`.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.Skein.TraceHom
import Canon.Skein.Algebra
import Canon.Skein.Cores
import Canon.Skein.Module
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The trace homomorphism of a representation

Let `F` be a connected oriented surface and `r` a representation of its fundamental group in
`SL₂(ℂ)`.  A closed curve of the thickened surface `F × ℝ` projects to a closed curve of `F`,
which determines a conjugacy class of `π₁(F, x)`, and the trace of `r` on this class is a number
attached to the curve.  Taken with the sign `-1` on framed knots, these numbers extend to a
homomorphism of algebras from the Kauffman bracket skein algebra of `F` at `A = -1` to `ℂ`.

## Main definition

* `Skein.SkeinAlgebra.traceHom hE o x r`: the trace homomorphism `Tr_r` of the representation
  `r`.
-/

open scoped Manifold ContDiff

namespace Skein

/-- The **trace homomorphism** `Tr_r` of a representation `r` of the fundamental group
`π₁(F, x)` of a connected oriented surface `F` in `SL₂(ℂ)`.  It is the homomorphism of algebras
from the Kauffman bracket skein algebra of `F` over `ℂ` at `A = -1`, the skein module of the
thickened surface `F × ℝ` with the stacking product, to `ℂ` which sends the class of every
framed knot `K` of `F × ℝ` to `-tr r(γ)`, where `γ` is any element of `π₁(F, x)` represented by
the projection to `F` of the core curve of `K`: the elements `γ` obtained from `K` are conjugate
to each other or to each other's inverses, and the trace of `r` does not tell them apart.  There
is exactly one homomorphism of algebras with these values on framed knots
(`Skein.SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace`), and `Tr_r` is this homomorphism.

See more: bonahon-wong-representations-I p.11
Convention: the surface is connected and Hausdorff and `x` is any base point; the thickened surface is the product with the whole real line, in place of an interval of heights, and the closed curve of a framed knot is its core curve, run in either direction.
-/
noncomputable def SkeinAlgebra.traceHom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
    [T2Space F] [ConnectedSpace F]
    (o : Manifold.Orientation J F) (x : F)
    (r : FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] ℂ :=
  Classical.choose
    (p := fun T : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] ℂ =>
      ∀ (K : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : C(Circle, F × ℝ))
        (γ : FundamentalGroup F x), K.HasCores (fun _ : Fin 1 => c) →
        FundamentalGroup.RepresentsLoop γ (ContinuousMap.fst.comp c) →
        T (SkeinModule.mk (thickenedOrientation o) ℂ (-1) K) =
          -Matrix.trace (r γ : Matrix (Fin 2) (Fin 2) ℂ))
    (SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace hE o x r).exists

end Skein
