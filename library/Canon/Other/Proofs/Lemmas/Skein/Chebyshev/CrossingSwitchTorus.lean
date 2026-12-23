import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.TorusIdentity
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.Skein.Threading.Spectator

/-!
# Switching a crossing with a threaded curve in the punctured torus

At `A ^ (4 N) = 1` the longitude above the meridian with `T_N` threaded along the meridian has
`A ^ (2 N)` times the skein of the meridian, so threaded, above the longitude.
-/

noncomputable section

open Polynomial
open scoped Manifold ContDiff

namespace Canon.Skein.Torus

variable {N : ℕ} (A : ℂˣ)

/-- At `A ^ (4 N) = 1` the threaded meridian commutes with the longitude up to `A ^ (2 N)`. -/
theorem x₁_mul_aeval_chebyshev_x₂ (hA : (A : ℂ) ^ (4 * N) = 1) :
    puncturedClass A x₁ * aeval (puncturedClass A x₂) (Chebyshev.C ℂ (N : ℤ)) =
      (A : ℂ) ^ (2 * N) •
        (aeval (puncturedClass A x₂) (Chebyshev.C ℂ (N : ℤ)) * puncturedClass A x₁) := by
  rw [(isSkewCommTriple_puncturedClass A).aeval_chebyshev_mul_comm' hA, smul_smul, ← pow_add,
    show 2 * N + 2 * N = 4 * N by omega, hA, one_smul]

/-- At `A ^ (4 N) = 1` switching the crossing of longitude and meridian multiplies the skein
with `X` on the longitude and `T_N` on the meridian by `A ^ (2 N)`. -/
theorem threadEach_stack_switch (hA : (A : ℂ) ^ (4 * N) = 1) :
    SkeinModule.threadEach (thickeningOrientation puncturedOrientation) A
        (x₁.flatLift.stack x₂.flatLift)
        (Fin.append (fun _ => X) fun _ => Chebyshev.C ℂ (N : ℤ)) =
      (A : ℂ) ^ (2 * N) • SkeinModule.threadEach (thickeningOrientation puncturedOrientation) A
        (x₂.flatLift.stack x₁.flatLift)
        (Fin.append (fun _ => Chebyshev.C ℂ (N : ℤ)) fun _ => X) := by
  have hflat : ∀ (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (P : ℂ[X]),
      (show SkeinAlgebra puncturedOrientation ℂ A from
        SkeinModule.threadEach (thickeningOrientation puncturedOrientation) A γ.flatLift
          fun _ => P) = aeval (puncturedClass A γ) P := fun γ P =>
    (SkeinModule.isThreading_iff_eq_threadEach.1 (SkeinAlgebra.isThreading_flatLift γ)).symm
  refine (SkeinModule.threadEach_union_map _ _ _ _ contMDiff_raise raise_injective
    (isOrientationPreserving_raise _) contMDiff_lower lower_injective
    (isOrientationPreserving_lower _) disjoint_range_raise_lower _).trans
    (Eq.trans ?_ (congrArg ((A : ℂ) ^ (2 * N) • ·)
      (SkeinModule.threadEach_union_map _ _ _ _ contMDiff_raise raise_injective
        (isOrientationPreserving_raise _) contMDiff_lower lower_injective
        (isOrientationPreserving_lower _) disjoint_range_raise_lower _).symm))
  exact ((congrArg₂ (· * ·) ((hflat x₁ X).trans (aeval_X _)) (hflat x₂ _)).trans
    (x₁_mul_aeval_chebyshev_x₂ A hA)).trans
      (congrArg ((A : ℂ) ^ (2 * N) • ·)
        (congrArg₂ (· * ·) (hflat x₂ _) ((hflat x₁ X).trans (aeval_X _))).symm)

end Canon.Skein.Torus

end
