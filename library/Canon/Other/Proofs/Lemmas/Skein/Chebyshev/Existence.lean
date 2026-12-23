import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.Parameters
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadedKauffman
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadingHom

/-!
# Chebyshev–Frobenius homomorphisms at roots of unity

At every root of unity `ζ`, with `N` the order of `ζ⁴`, threading `T_N` is a Chebyshev–Frobenius
homomorphism from the skein algebra at `ζ ^ (N²)`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- At a root of unity `ζ` a Chebyshev–Frobenius homomorphism of degree the order of `ζ⁴` exists
from the skein algebra at `ζ ^ (N²)`. -/
theorem exists_isChebyshevThreading (o : ManifoldOrientation I F) {ζ : ℂˣ} (hζ : IsOfFinOrder ζ) :
    ∃ Ch : SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) →ₐ[ℂ] SkeinAlgebra o ℂ ζ,
      IsChebyshevThreading (orderOf (ζ ^ 4)) Ch := by
  have hN : 0 < orderOf (ζ ^ 4) := (hζ.pow).orderOf_pos
  obtain ⟨Ch, hCh, -⟩ := exists_chebyshevFrobenius_isThreading (o := o) hN
    isPrimitiveRoot_pow_four_orderOf
    (SkeinModule.threaded_kauffmanTriple hN isPrimitiveRoot_pow_four_orderOf)
  exact ⟨Ch, hCh⟩

end Canon.SkeinAlgebra

end
