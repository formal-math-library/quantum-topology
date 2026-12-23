/-
Isotopy extension for smooth families of links in Euclidean 3-space: proof.
-/
import Canon.Lemmas.IsotopyExtension.ClosedCurves
import Canon.Port.Knot.IsotopyExtension.Statements

/-!
# Isotopy extension for families of links: proof

The family is carried along by the smooth ambient isotopy of
`IsotopyExtension.exists_isAmbientIsotopyRel_of_closedCurves`, each stage of which is made into a
diffeomorphism by means of its smooth inverse.
-/

open scoped Manifold ContDiff
open Function Set

namespace Canon.Port

/-- A smooth family of links in `ℝ³` is induced by a smooth ambient isotopy; proved.

Route: isotopy extension, cited from Hirsch's Theorem 8.1.3, is
`IsotopyExtension.exists_isAmbientIsotopyRel_of_closedCurves`.  Departure: no flow of a vector
field is integrated; short motions `x ↦ x + g (s, x)` extending the displacement of the curves are
composed along the interval of parameters. -/
theorem smoothAmbientIsotopic_of_family_proved {n : ℕ}
    (H : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) (a b : ℝ)
    (hfam : ∀ u ∈ uIcc a b,
      ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (e : Equiv.Perm (Fin n)),
        ∀ i t, L (e i) t = H i u t) :
    Knot.SmoothAmbientIsotopic (𝓡 3) (fun p : Fin n × ℝ => H p.1 a p.2)
      (fun p : Fin n × ℝ => H p.1 b p.2) := by
  obtain ⟨ψ, hψ, h1⟩ := IsotopyExtension.exists_isAmbientIsotopyRel_of_closedCurves
    Real.two_pi_pos hH (a := a) (b := b)
    (fun u hu i t => by
      obtain ⟨L, e, he⟩ := hfam u hu
      rw [← he, ← he]
      exact L.periodic (e i) t)
    (fun u hu i t => by
      obtain ⟨L, e, he⟩ := hfam u hu
      rw [← funext (he i)]
      exact L.deriv_ne_zero (e i) t)
    (fun u hu i j s t h => by
      obtain ⟨L, e, he⟩ := hfam u hu
      rw [← he, ← he] at h
      exact (L.injective h).imp_left fun hij => e.injective hij)
  choose K hK hl hr using fun u => (hψ.2.2 u).1
  have hstage : ∀ u, ContDiff ℝ ∞ (ψ u) := fun u =>
    hψ.1.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨inferInstance, inferInstance, fun u =>
    ⟨⟨ψ u, K u, hl u, hr u⟩, (hstage u).contMDiff, (hK u).contMDiff⟩, ?_, ?_, ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 hψ.1
  · exact Diffeomorph.ext hψ.2.1
  · exact funext fun p => h1 p.1 p.2

end Canon.Port
