/-
The theorem of Casson and Gordon on weakly reducing collections: statement.
-/
import Canon.Manifold.Orientation
import Canon.StandardForms.CassonGordon

/-!
# The theorem of Casson and Gordon, in full

* `StandardForms.CassonGordon.reducible_or_exists_incompressible_reducedSurface`: a weakly
  reducible splitting is reducible, or some weakly reducing collection has a reduced compressed
  surface all of whose components are incompressible and none a sphere.
-/

open scoped Manifold ContDiff

namespace StandardForms.CassonGordon

/-- **Casson–Gordon.**  Let a closed connected orientable smooth 3-manifold `M` have a weakly
reducible Heegaard splitting `(H₁, H₂)` of genus `g`.  Then the splitting is reducible, or there
are a weakly reducing collection `Δ = Δ₁ ∪ Δ₂` and a compression along it for which the two forms
of `P̂(Δ)` coincide, it is not empty, and each of its components is not a 2-sphere and is an
incompressible closed orientable surface; in that case `M` contains a closed connected orientable
incompressible surface of genus at least `1`.

Catalogue: qt-thm-w-std-cassongordon-theorem-weak-reducibility-of-an-irr
See more: tsuyoshi-scharlemann-thompson-untelescoping p.6
Convention: the regular neighbourhoods defining `P(Δ)` are chosen along with `Δ`; the two forms of `P̂(Δ)`, by components lying in an original piece and by spheres bounding balls, are asserted to agree for the chosen `Δ`. -/
theorem reducible_or_exists_incompressible_reducedSurface
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hM : Manifold.IsOrientableB (𝓡 3) M) {g : ℕ} {H₁ H₂ : Set M}
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hw : Manifold3.IsWeaklyReducibleSplitting H₁ H₂) :
    Manifold3.IsReducibleSplitting H₁ H₂ ∨
      ((∃ (Δ₁ Δ₂ : Set (Set M)) (H₁' H₂' : Set M) (hc : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂'),
          IsWeaklyReducingCollection H₁ H₂ Δ₁ Δ₂ ∧
            sphereReducedSurface hc = reducedSurface hc ∧
            (sphereReducedSurface hc).Nonempty ∧
            ∀ x ∈ sphereReducedSurface hc,
              ¬ Nonempty (connectedComponentIn (sphereReducedSurface hc) x ≃ₜ
                  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
                Manifold3.IsClosedIncompressibleSurface
                  (connectedComponentIn (sphereReducedSurface hc) x)) ∧
        ∃ S : Set M, Manifold3.IsClosedIncompressibleSurface S) :=
  sorry

end StandardForms.CassonGordon
