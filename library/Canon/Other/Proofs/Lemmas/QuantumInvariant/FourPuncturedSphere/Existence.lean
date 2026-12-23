import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.PictureMeridian
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.PictureValues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.TwistAction

/-!
# The twist functional of the four-punctured sphere

At a parameter with `A ^ 4` of order at least four the picture functional is a twist functional in
every positive plane chart of a closed surface.

## Main results

* `Canon.FourPuncturedSphere.exists_isTwistFunctional`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.FourPuncturedSphere

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] {ψ : ℂ → M} {P : Finset M}
  {o : ManifoldOrientation (𝓡 2) M}

/-- **Twist functionals exist**: the picture functional is one. -/
theorem exists_isTwistFunctional {A : ℂˣ} {r : ℕ} (hA : IsPrimitiveRoot (A ^ 4) r) (hr : 4 ≤ r)
    (hψ : IsPlaneChart ψ P) (hor : IsOrientationPreserving Manifold.planeOrientation o ψ) :
    ∃ Φ, IsTwistFunctional hψ hor A Φ :=
  ⟨pictureFunctional A,
    { map_eq_zero := map_eq_zero_pictureFunctional hψ hor A
      isUnit_one := isUnit_pictureFunctional_one hA hr
      exists_ne_smul := exists_pictureFunctional_ne_smul hA hr
      twist := exists_pictureFunctional_twist hA hr }⟩

end Canon.FourPuncturedSphere

end
