import Canon.Other.Proofs.Lemmas.Knot.Genus.Isotopic
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Surgery
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.SmoothKnot
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.TautCap.ThinKnot
import Canon.Other.Proofs.Lemmas.Manifold.ZeroSurgeryGenus.GenusBound
import Canon.Other.Proofs.Lemmas.Manifold.ZeroSurgeryGenus.Norm
import Canon.Other.Proofs.Knot.Genus
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Knot.Sphere.Unknot
import Canon.Other.Proofs.Manifold.CappedSurface
import Canon.Other.Proofs.Manifold.ThurstonNorm

/-!
# Proofs of the genus bound in zero surgery and of its Thurston norm

The statements of `Canon.Manifold.ZeroSurgeryGenus.Statements`, proved.

## Main results

* `Canon.exists_seifertGenus_le_of_nonseparating_surface_proved`
* `Canon.thurstonNorm_zeroSurgery_proved`
-/

noncomputable section

namespace Canon

open Sutured

variable {N : Type} [TopologicalSpace N]

/-- Non-separating surfaces in zero surgery bound the genus of a knot in space. -/
private theorem exists_seifertGenus_le_knot {K : Knot} (hN : IsZeroSurgery K.1.sphereImage N)
    {g : ℕ}
    {Q : Set N} (hQ : IsSurfaceOfType g 0 Q) (h2 : IsTwoSided Q) (hns : IsConnected Qᶜ) :
    ∃ k ≤ g, K.1.HasSeifertGenus k := by
  obtain ⟨K', hKK', ht⟩ := exists_areAmbientIsotopic_hasTautCap hN
  obtain ⟨k, hk, hgen⟩ := IsZeroSurgery.exists_seifertGenus_le_of_hasTautCap
    (IsRationalSurgery.of_areAmbientIsotopic hN hKK') ht g Q hQ h2 hns
  exact ⟨k, hk, Knot.hasSeifertGenus_of_areAmbientIsotopic (AreAmbientIsotopic.symm hKK') hgen⟩

/-- The genus bound from a non-separating surface in zero surgery, proved.

Route: Gabai takes from a sutured manifold hierarchy of the knot exterior, which thin position lets
survive the filling, a taut foliation of zero surgery with a capped off surface of least genus as a
leaf, and quotes Thurston's theorem that compact leaves minimise the norm. Departure: no foliations
are built; tautness, in the sense of Euler characteristics of slabs, is pulled back through the
hierarchy instead. A smooth representative of the knot is put in thin position
(`ThinPosition.exists_isThin`), which keeps stages of the hierarchy of its exterior cut along a
surface of least genus from ending polar
(`Sutured.IsSurfaceExterior.eventually_isPreconnected_of_isPolar`). The hierarchy ends, by a well
founded measure on frames of discs in place of Gabai's complexity (`Sutured.property_of_stages`),
and tautness of fillings goes up it along sheets and cancellations (`Sutured.claim_of_children`,
`Sutured.claim_of_cancellation`), so the knot has a taut cap (`Sutured.hasTautCap_of_isThin`).
A surface capped by a taut slab bounds the genus of non-separating surfaces from below, in place of
the quoted theorem of Thurston (`IsZeroSurgery.exists_seifertGenus_le_of_hasTautCap`). -/
theorem exists_seifertGenus_le_of_nonseparating_surface_proved (K : Set SphereThree)
    (hK : IsTameKnot K) (N : Type) [TopologicalSpace N] (hN : IsZeroSurgery K N) (g : ℕ)
    (Q : Set N) (hQ : IsSurfaceOfType g 0 Q) (htame : IsTwoSided Q) (hns : IsConnected Qᶜ) :
    (∃ L : Link, L.IsKnot ∧ AreAmbientIsotopic L.sphereImage K) ∧
      ∀ L : Link, L.IsKnot → AreAmbientIsotopic L.sphereImage K →
        ∃ k ≤ g, L.HasSeifertGenus k := by
  obtain ⟨L, h⟩ := hK.exists_knot_areAmbientIsotopic
  exact ⟨⟨L.1, L.2, AreAmbientIsotopic.symm h⟩, fun L' hL' hKL =>
    exists_seifertGenus_le_knot (K := ⟨L', hL'⟩)
      (IsRationalSurgery.of_areAmbientIsotopic hN (AreAmbientIsotopic.symm hKL)) hQ htame hns⟩

/-- The Thurston norm of zero surgery, proved.

Route: as in the source, the norm follows from the genus bound, here in the form
`exists_seifertGenus_le_knot` behind `exists_seifertGenus_le_of_nonseparating_surface_proved`.
`IsZeroSurgery.thurstonNorm_of_genusBound` does the deduction: homology by the filling, capping
off, and a non-separating component of lesser genus in any surface of lesser complexity in the
class. -/
theorem thurstonNorm_zeroSurgery_proved (L : Link) (hL : L.IsKnot) (g : ℕ)
    (hg : L.HasSeifertGenus g) (N : Type) [TopologicalSpace N]
    (hN : IsZeroSurgery L.sphereImage N) :
    Nonempty (singularHomology 2 N ≃+ ℤ) ∧
      (∀ α : singularHomology 2 N, AddSubgroup.zmultiples α = ⊤ →
        HasThurstonNorm α (max 0 (2 * (g : ℤ) - 2)) ∧
          (¬ IsUnknotInSphere L.sphereImage →
            1 ≤ g ∧ ∀ x : ℤ, HasThurstonNorm α x → (g : ℚ) = ((x : ℚ) + 2) / 2)) ∧
      ∀ F : SeifertSurface L, F.HasGenus g →
        (∃ (τ : SolidTorus → SphereThree) (Q : Set N),
            tubeCore τ = L.sphereImage ∧ IsCappedOffSurface τ (toSphereThree '' F.carrier) Q) ∧
          ∀ (τ : SolidTorus → SphereThree) (Q : Set N), tubeCore τ = L.sphereImage →
            IsCappedOffSurface τ (toSphereThree '' F.carrier) Q →
              IsSurfaceOfType g 0 Q ∧ ∃ α : singularHomology 2 N,
                AddSubgroup.zmultiples α = ⊤ ∧ IsThurstonNormMinimizing Q α :=
  IsZeroSurgery.thurstonNorm_of_genusBound L hL g hg hN fun _ _ hQ h2 hns =>
    exists_seifertGenus_le_knot (K := ⟨L, hL⟩) hN hQ h2 hns

end Canon

end
