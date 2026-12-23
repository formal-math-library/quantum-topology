/-
The holonomy of a positive structure on a knot complement, read in the Wirtinger group.
-/
import Canon.Knot.Complement
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Orientation.CuspShape

/-!
# The cusp of a positive structure in the Wirtinger group of a diagram

Let a smooth positive structure of finite volume live on the complement of a knot with a diagram.
Its holonomy is an isomorphism of the Wirtinger group with the group of the structure under which
the arc out of a crossing and the parallel from there go to the translations by `1` and `τ` in one
frame, with `Im τ < 0`.

## Main results

* `VolumeConjecture.Expansion.Orientation.exists_holonomy`
-/

noncomputable section

open scoped ContDiff Manifold MatrixGroups

namespace VolumeConjecture.Expansion.Orientation

open Canon
open Hyperbolic (CompleteStructure)

/-- **The holonomy at the cusp.** A smooth positive structure of finite volume on the complement
of a knot reads the meridian and the parallel of a diagram as translations by `1` and by a number
of negative imaginary part. -/
theorem exists_holonomy {D : LinkDiagram} {L : Link} (V : D.Visits L) (hL : L.IsKnot)
    {n : ℕ} {K : Knot.Link (𝓡 3) SphereThree n} (hK : K.carrier = L.sphereImage)
    {oU : Manifold.Orientation (𝓡 3) ↥K.complement}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (S : CompleteStructure ↥K.complement) (hpos : S.IsPositive oU)
    (hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S.proj (Hyperbolic.CoordinateModels.logChart x))
    (hvol : S.volume ≠ ⊤) (v₀ : Fin D.numCrossings × Bool) :
    ∃ (ρ : D.WirtingerGroup →* S.Γ) (a : SL(2, ℂ)) (t : ℂ), Function.Bijective ρ ∧
      (ρ (D.arcGen (v₀.1, D.outSlot v₀.1 v₀.2))).1 =
        Hyperbolic.moebius a * Hyperbolic.translation 1 * (Hyperbolic.moebius a)⁻¹ ∧
      (ρ (D.upperProduct D.arcGen v₀ (Function.minimalPeriod D.nextVisit v₀))).1 =
        Hyperbolic.moebius a * Hyperbolic.translation t * (Hyperbolic.moebius a)⁻¹ ∧
      t.im < 0 := by
  obtain ⟨G, τ, hτ, hG, hJ, hτG, hcore, e, hm, hl⟩ := exists_parallelTube V hL v₀
  have hUτ : (K.complement : Set SphereThree) = (tubeCore τ)ᶜ := by
    rw [hcore, ← hK]
    rfl
  obtain ⟨Φ, a, t, hΦm, hΦl, ht⟩ :=
    exists_translations_im_neg hτ hG hJ hτG hUτ oU hU S hpos hsm hvol
  refine ⟨(e.symm.trans Φ).toMonoidHom, a, t, (e.symm.trans Φ).bijective, ?_, ?_, ht⟩
  · rw [← hm]
    simpa using hΦm
  · rw [← hl]
    simpa using hΦl

end VolumeConjecture.Expansion.Orientation

end
