/-
Gluing data give pseudo-Anosov representatives.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.ToFolding
import Canon.Lemmas.Surface.FatGraph.Gluing.Identify
import Canon.Lemmas.Surface.FatGraph.Gluing.StretchHomotopy
import Canon.Surface.NielsenThurstonTypes.Proofs.Gluing.Witness

/-!
# The pseudo-Anosov representative of gluing data

The folded rectangles of gluing data glue to the surface, punctures filled in, and the stretched
map becomes a homeomorphism in the class.

* `Surface.FatGraph.FatMap.GluingData.exists_stretched`: the stretched representative with the
  glued surface and the prongs at the punctures.
* `Surface.FatGraph.Represents.isPseudoAnosovClass_of_gluingData`: the class is pseudo-Anosov.
-/

noncomputable section

open Set
open scoped Manifold Topology

namespace Surface

namespace FatGraph

variable {G : FatGraph}

variable {S Sbar : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar] {o : Manifold.Orientation (𝓡 2) S}
  {ι : S → Sbar} {g₀ n : ℕ} {f : HomeoMod o (∅ : Set S)} {g : FatMap G G}

omit [IsManifold (𝓡 2) 1 S] in
/-- Around every point of a space homeomorphic to a surface there is a chart to the plane. -/
theorem exists_planeChart {X : Type*} [TopologicalSpace X] (θ : X ≃ₜ S) (z : X) :
    ∃ c : OpenPartialHomeomorph X ℂ, z ∈ c.source := by
  refine ⟨θ.toOpenPartialHomeomorph.trans ((chartAt (EuclideanSpace ℝ (Fin 2)) (θ z)).trans
    (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph)), ?_⟩
  simp

/-- A representative stretched by the growth, the glued surface which completes the surface, and
the prongs at the punctures. -/
theorem FatMap.GluingData.exists_stretched (hS : IsPuncturedSurface ι g₀ n)
    (hgn : 2 < 2 * g₀ + n) (θ : G.blowUp.Thickening ≃ₜ S) (φ : homeoGroup o (∅ : Set S))
    {gb : WalkMap G.blowUp G.blowUp} {F : C(G.blowUp.Space, G.blowUp.Space)}
    (hw : gb.word = g.blowUpWord) (hb : gb.base = g.blowUpBase) (hF : gb.IsSpaceMap F)
    (hφ : (((θ : C(_, _)).comp G.blowUp.toThickening).comp F).Homotopic
      (((φ.1 : C(S, S)).comp (θ : C(_, _))).comp G.blowUp.toThickening))
    (D : g.GluingData) :
    ∃ ψ : homeoGroup o (∅ : Set S),
      (QuotientGroup.mk ψ : HomeoMod o (∅ : Set S)) = QuotientGroup.mk φ ∧
      ∃ (Fol : TransverseMeasuredFoliations ι) (H : D.toFolding.panels.Space ≃ₜ Sbar),
        Fol.IsStretchedBy ψ.1 g.growth ∧ H '' D.toFolding.punctures = (range ι)ᶜ ∧
        (∀ s, ι (ψ.1 s) = H (D.toFolding.stretch (H.symm (ι s)))) ∧
        ∀ q ∉ range ι, ∀ d, TendsTo (fun p => ι (θ p)) d q →
          ∃ (p : ℕ) (h : OpenPartialHomeomorph Sbar ℂ), (D.IsMonogon d → p = 1) ∧
            (¬ D.IsMonogon d → 2 ≤ p) ∧ q ∈ h.source ∧ h q = 0 ∧
            ∀ e ∈ Fol.charts, ∀ x ∈ e.source, ι x ∈ h.source →
              ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p := by
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have : T2Space G.blowUp.Thickening := θ.symm.t2Space
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
  have : LocallyCompactSpace G.blowUp.Thickening := θ.isClosedEmbedding.locallyCompactSpace
  obtain ⟨Fr, tube, hT, Ψ, Φ, hΨ, hΦ, hom⟩ :=
    D.toFolding.exists_identification_homotopic (exists_planeChart θ) hw hb hF
  exact D.exists_stretched_witness hS hgn θ φ hφ hT Ψ hΨ hΦ hom

/-- **A class with gluing data is pseudo-Anosov.** -/
theorem Represents.isPseudoAnosovClass_of_gluingData (hS : IsPuncturedSurface ι g₀ n)
    (hgn : 2 < 2 * g₀ + n) (hg : Represents g f) (D : g.GluingData) :
    IsPseudoAnosovClass ι f := by
  obtain ⟨θ, φ, gb, F, rfl, hw, hb, hF, hh⟩ := hg
  obtain ⟨ψ, hψ, Fol, -, hFol, -⟩ := D.exists_stretched hS hgn θ φ hw hb hF hh
  exact ⟨⟨g₀, n, hS⟩, ψ, hψ, ⟨g₀, n, hS⟩, g.growth, Fol, D.one_lt_growth, hFol⟩

end FatGraph

end Surface

end
