import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CrossingSwitch
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.Parameters
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.EndCentral
import Canon.Other.Proofs.Lemmas.Skein.ThreadingDomain

/-!
# The known part of the centre at a root of unity

For a root of unity of order not divisible by four the image of a Chebyshev–Frobenius
homomorphism and the peripheral loops lie in the centre.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F}

/-- At a root of unity of order not divisible by four the image of a Chebyshev–Frobenius
homomorphism and the peripheral loops generate central elements. -/
theorem IsChebyshevThreading.adjoin_range_union_le_center (hE : finrank ℝ E = 2) {ζ ε : ℂˣ}
    (hζ : IsOfFinOrder ζ) (h4 : ¬4 ∣ orderOf ζ)
    {Ch : SkeinAlgebra o ℂ ε →ₐ[ℂ] SkeinAlgebra o ℂ ζ}
    (hCh : IsChebyshevThreading (orderOf (ζ ^ 4)) Ch) :
    Algebra.adjoin ℂ (Set.range Ch ∪ peripheralSkeins o ℂ ζ) ≤
      Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) := by
  refine Algebra.adjoin_le (Set.union_subset ?_
    (SkeinAlgebra.peripheralSkeins_subset_center hE o ℂ ζ))
  rintro _ ⟨x, rfl⟩
  refine hCh.mem_center hE (fun γ => ?_) x
  refine Skein.aeval_chebyshev_flatLift_mem_center o hE ?_ γ
  rw [← Units.val_pow_eq_pow_val, pow_two_mul_orderOf_pow_four hζ h4, Units.val_one]

end Canon
