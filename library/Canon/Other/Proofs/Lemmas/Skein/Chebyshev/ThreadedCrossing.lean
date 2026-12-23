import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.TorusIdentity
import Canon.Other.Proofs.Lemmas.Skein.Threading.Spectator

/-!
# A threaded crossing of two components

When a crossing and its smoothings are the images of the stack of longitude and meridian of the
thickened punctured torus and of the two smoothings of their crossing, beside a link outside,
threading `T_N` satisfies the crossing relation with `A ^ (N²)` in place of `A`.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

open Skein Skein.Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {A : ℂˣ} {N : ℕ}

/-- A crossing seen in the punctured torus resolves after threading `T_N` with `A ^ (N²)` in place
of `A`. -/
theorem SkeinModule.threaded_crossing_of_torus (hN : 0 < N)
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) N) {Φ : punctured × openUnitInterval → M}
    (hΦ : ContMDiff torusModel I ∞ Φ) (hinj : Injective Φ)
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation) o Φ)
    (C : FramedLink I M) (hC : Disjoint C.image (closure (range Φ)))
    {L LA LB : FramedLink I M}
    (hdL : Disjoint ((x₁.flatLift.stack x₂.flatLift).map hΦ hinj
        ho.injective_mfderiv).image C.image)
    (hL : (((x₁.flatLift.stack x₂.flatLift).map hΦ hinj ho.injective_mfderiv).union C
        hdL).IsIsotopic
      L)
    (hdA : Disjoint (x₃.flatLift.map hΦ hinj ho.injective_mfderiv).image C.image)
    (hLA : ((x₃.flatLift.map hΦ hinj ho.injective_mfderiv).union C hdA).IsIsotopic LA)
    (hdB : Disjoint (otherResolution.flatLift.map hΦ hinj ho.injective_mfderiv).image C.image)
    (hLB : ((otherResolution.flatLift.map hΦ hinj ho.injective_mfderiv).union C hdB).IsIsotopic LB)
    {x xA xB : SkeinModule o ℂ A} (hx : IsThreading o A (Chebyshev.C ℂ (N : ℤ)) L x)
    (hxA : IsThreading o A (Chebyshev.C ℂ (N : ℤ)) LA xA)
    (hxB : IsThreading o A (Chebyshev.C ℂ (N : ℤ)) LB xB) :
    x = ((A ^ N ^ 2 : ℂˣ) : ℂ) • xA + (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) • xB := by
  exact threaded_relation_of_embedding hΦ hinj ho C hC hdL hL hdA hLA hdB hLB
    (SkeinAlgebra.isThreading_stack (SkeinAlgebra.isThreading_flatLift x₁)
      (SkeinAlgebra.isThreading_flatLift x₂))
    (SkeinAlgebra.isThreading_flatLift x₃) (SkeinAlgebra.isThreading_flatLift otherResolution)
    (aeval_chebyshev_x₁_mul_x₂ A hN hA) hx hxA hxB

end Canon

end
