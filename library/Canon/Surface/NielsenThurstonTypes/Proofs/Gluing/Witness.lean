/-
The prongs at the punctures of a stretched representative of gluing data.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Stretch
import Canon.Surface.NielsenThurstonTypes.Proofs.Gluing.Prongs
import Canon.Surface.NielsenThurstonTypes.Proofs.Gluing.Transfer

/-!
# The witness at the punctures

When the stretched map of the surface glued from gluing data acts on the thickening as the map of
the graph, the class has a representative stretched by the growth, and the puncture into which
the strips of a boundary cycle run has one prong when the cycle is a monogon and two or more
otherwise.

Route: the surface is completed by the glued panels over the given map of the thickening
(`Surface.FatGraph.exists_stretched_of_homotopic`), so the puncture of a cycle is the point of
its spot (`Surface.FatGraph.FatMap.GluingData.exists_spot_tendsTo`).

## Main results

* `Surface.FatGraph.FatMap.GluingData.exists_stretched_witness`: foliations with the prongs.
-/

open Set Filter Topology
open scoped Manifold

noncomputable section

namespace Surface

namespace FatGraph

namespace FatMap

namespace GluingData

variable {S Sbar : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar] {o : Manifold.Orientation (𝓡 2) S}
  {ι : S → Sbar} {g₀ n : ℕ} {G : FatGraph} {g : FatMap G G}
  [T2Space G.blowUp.Thickening] [LocallyCompactSpace G.blowUp.Thickening]

/-- A representative stretched by the growth, with the surface completed by the glued panels, on
which it is the stretched map, and the prongs at the punctures. -/
theorem exists_stretched_witness (hS : IsPuncturedSurface ι g₀ n) (hgn : 2 < 2 * g₀ + n)
    (θ : G.blowUp.Thickening ≃ₜ S) (φ : homeoGroup o (∅ : Set S))
    {F : C(G.blowUp.Space, G.blowUp.Space)}
    (hφ : (((θ : C(_, _)).comp G.blowUp.toThickening).comp F).Homotopic
      (((φ.1 : C(S, S)).comp (θ : C(_, _))).comp G.blowUp.toThickening))
    (D : g.GluingData) {Fr : D.toFolding.Frame}
    {tube : G.Dart → ℝ × ℝ → OnePoint G.blowUp.Thickening} (hT : Fr.IsStemTubes tube)
    (Ψ : ↥(D.toFolding.puncturesᶜ) ≃ₜ G.blowUp.Thickening)
    (hΨ : ∀ x : ↥(D.toFolding.puncturesᶜ),
      (Ψ x : OnePoint G.blowUp.Thickening) = Fr.foldMap tube x)
    {Φ : ↥(D.toFolding.puncturesᶜ) ≃ₜ ↥(D.toFolding.puncturesᶜ)}
    (hΦ : ∀ x, (Φ x : D.toFolding.panels.Space) = D.toFolding.stretch x)
    (hom : (((Ψ : C(_, _)).comp
      ((Φ : C(↥(D.toFolding.puncturesᶜ), ↥(D.toFolding.puncturesᶜ))).comp
        (Ψ.symm : C(_, _)))).comp G.blowUp.toThickening).Homotopic
      (G.blowUp.toThickening.comp F)) :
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
  obtain ⟨ψ, hψ, Fol, H, hFol, hH, hHQ, hψH, hprong⟩ := exists_stretched_of_homotopic hS hgn
    D.toFolding.finite_punctures (fun _ hu => Folding.two_le_prongs _ hu)
    (c := D.toFolding.r) (zero_lt_one.trans D.toFolding.one_lt) D.toFolding.affineAt_stretch
    θ φ hφ Ψ hΦ hom
  refine ⟨ψ, hψ, Fol, H, hFol, hHQ, hψH, fun q _ d hd => ?_⟩
  obtain ⟨u, hu, hmono⟩ := D.exists_spot_tendsTo hT Ψ hΨ d
  -- the strips have one limit
  have hq : q = H (D.toFolding.panels.pt (D.toFolding.shape.spotPoint u)) := by
    refine tendsto_nhds_unique (hd 0 0) (((H.continuous.tendsto _).comp (hu 0 0)).congr fun y => ?_)
    show H (Ψ.symm (Thickening.mk _ 0 y) : D.toFolding.panels.Space) = ι (θ _)
    rw [← hH, θ.symm_apply_apply]
  obtain ⟨h, hs, h0, hch⟩ := hprong u
  refine ⟨_, h, hmono.2, fun hnm => ?_, hq ▸ hs, by rw [hq]; exact h0, hch⟩
  have h1 := D.toFolding.panels.prongs_pos u
  have h2 : D.toFolding.panels.prongs u ≠ 1 := fun e => hnm (hmono.1 e)
  omega

end GluingData

end FatMap

end FatGraph

end Surface

end
