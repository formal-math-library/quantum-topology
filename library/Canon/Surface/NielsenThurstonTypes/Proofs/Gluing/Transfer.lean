/-
A stretched map of glued panels gives a pseudo-Anosov representative of a mapping class.
-/
import Canon.Lemmas.Surface.FatGraph.Represents
import Canon.Lemmas.Surface.FatGraph.SpaceHomotopy
import Canon.Lemmas.Surface.Panels.OpenMap
import Canon.Lemmas.Surface.PuncturedCompletion
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer
import Canon.Surface.PseudoAnosovClass

/-!
# From glued panels to the surface

Let the thickening of a blown up graph be a surface, and let a homeomorphism of glued panels
keep a finite set off which the panels are that thickening, stretch the coordinates and act on
the graph as a map which is homotopic to a representative of a mapping class.  Then the mapping
class has a stretched representative, and it is pseudo-Anosov.

Route: the glued panels are the completion of the surface
(`Surface.IsPuncturedSurface.exists_homeomorph_completion`), their coordinates give the
foliations (`Surface.Panels.exists_foliations`), and the map carried over is homotopic to a
representative of the class, so it is one
(`Surface.exists_mem_homeoGroup_mk_eq_of_homotopic`).

## Main results

* `Surface.FatGraph.exists_stretched_of_homotopic`: the stretched representative.
-/

open Set Function Topology Filter
open scoped Manifold

noncomputable section

namespace Surface

variable {D : Type} [TopologicalSpace D] [Finite D] [DiscreteTopology D]

namespace FatGraph

variable {S Sbar : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar] {o : Manifold.Orientation (𝓡 2) S}
  {ι : S → Sbar} {g₀ n : ℕ} {P : Panels D} {Q : Set P.Space} {c : ℝ} {G : FatGraph}
  {g : FatMap G G} {f : HomeoMod o (∅ : Set S)}

/-- A stretched homeomorphism of glued panels, acting off a finite set as a map of the graph which
is homotopic in the surface to a representative of a class, gives a representative of the class
which stretches a pair of foliations; the panels are the completed surface, over the given map of
the thickening, and their spots have their numbers of prongs. -/
theorem exists_stretched_of_homotopic (hS : IsPuncturedSurface ι g₀ n) (hgn : 2 < 2 * g₀ + n)
    (hQ : Q.Finite) (hne : ∀ u, P.pt (P.spotPoint u) ∉ Q → 2 ≤ P.prongs u) (hc : 0 < c)
    {Φ : P.Space ≃ₜ P.Space}
    (hA : ∀ (e : P.Space → ℂ) (x : P.Space), P.AffineAt e (Φ x) LinearMap.id →
      P.AffineAt (e ∘ Φ) x (Panels.stretchMap c))
    (θ : G.blowUp.Thickening ≃ₜ S) (φ : homeoGroup o (∅ : Set S))
    {F : C(G.blowUp.Space, G.blowUp.Space)}
    (hφ : (((θ : C(_, _)).comp G.blowUp.toThickening).comp F).Homotopic
      (((φ.1 : C(S, S)).comp (θ : C(_, _))).comp G.blowUp.toThickening))
    (Ψ : ↥Qᶜ ≃ₜ G.blowUp.Thickening) {Φ' : ↥Qᶜ ≃ₜ ↥Qᶜ}
    (hΦ' : ∀ x : ↥Qᶜ, (Φ' x : P.Space) = Φ x)
    (hom : (((Ψ : C(_, _)).comp ((Φ' : C(↥Qᶜ, ↥Qᶜ)).comp (Ψ.symm : C(_, _)))).comp
      G.blowUp.toThickening).Homotopic (G.blowUp.toThickening.comp F)) :
    ∃ ψ : homeoGroup o (∅ : Set S),
      (QuotientGroup.mk ψ : HomeoMod o (∅ : Set S)) = QuotientGroup.mk φ ∧
      ∃ (Fol : TransverseMeasuredFoliations ι) (H : P.Space ≃ₜ Sbar),
        Fol.IsStretchedBy ψ.1 c ∧ (∀ s, H (Ψ.symm (θ.symm s)) = ι s) ∧
          H '' Q = (range ι)ᶜ ∧ (∀ s, ι (ψ.1 s) = H (Φ (H.symm (ι s)))) ∧
          ∀ u, ∃ h : OpenPartialHomeomorph Sbar ℂ, H (P.pt (P.spotPoint u)) ∈ h.source ∧
            h (H (P.pt (P.spotPoint u))) = 0 ∧
              ∀ e ∈ Fol.charts, ∀ x ∈ e.source, ι x ∈ h.source →
                ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ P.prongs u := by
  have : Nonempty S := by
    have := hS.isOfType.connectedSpace
    exact ConnectedSpace.toNonempty
  -- the surface in the glued panels
  let j : S → P.Space := fun s => (Ψ.symm (θ.symm s) : P.Space)
  have hrange : range j = Qᶜ := by
    rw [show j = Subtype.val ∘ θ.symm.trans Ψ.symm from rfl, range_comp,
      (θ.symm.trans Ψ.symm).surjective.range_eq, image_univ, Subtype.range_coe]
  have hj : IsOpenEmbedding j :=
    hQ.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp
      (θ.symm.trans Ψ.symm).isOpenEmbedding
  have hfin : (range j)ᶜ.Finite := by rw [hrange, compl_compl]; exact hQ
  obtain ⟨H, hH⟩ := hS.exists_homeomorph_completion hj hfin
    fun x _ => P.exists_coord x
  obtain ⟨Fol, hprong, hFol⟩ := P.exists_foliations hj hfin
    (fun u hu => hne u (by rw [hrange] at hu; exact hu)) H
  subst hH
  -- the map carried over
  let χ : G.blowUp.Thickening ≃ₜ G.blowUp.Thickening := Ψ.symm.trans (Φ'.trans Ψ)
  let ψ : S ≃ₜ S := θ.symm.trans (χ.trans θ)
  have hjψ : ∀ s, j (ψ s) = Φ (j s) := fun s => by
    show (Ψ.symm (θ.symm (θ (Ψ (Φ' (Ψ.symm (θ.symm s)))))) : P.Space) = _
    rw [θ.symm_apply_apply, Ψ.symm_apply_apply, hΦ']
  -- it is homotopic to the representative of the class
  have h1 : ((θ : C(G.blowUp.Thickening, S)).comp
      ((χ : C(G.blowUp.Thickening, G.blowUp.Thickening)).comp G.blowUp.toThickening)).Homotopic
      (((φ.1 : C(S, S)).comp (θ : C(_, _))).comp G.blowUp.toThickening) :=
    ((ContinuousMap.Homotopic.refl (θ : C(G.blowUp.Thickening, S))).comp hom).trans hφ
  obtain ⟨r, -, hr⟩ := G.blowUp.exists_retraction
  let θc : C(G.blowUp.Thickening, S) := θ
  let χc : C(G.blowUp.Thickening, G.blowUp.Thickening) := χ
  have h2 : (θc.comp χc).Homotopic ((φ.1 : C(S, S)).comp θc) := by
    have ha := ((ContinuousMap.Homotopic.refl (θc.comp χc)).comp hr).symm
    have hb := (ContinuousMap.Homotopic.refl ((φ.1 : C(S, S)).comp θc)).comp hr
    have hm := h1.comp (ContinuousMap.Homotopic.refl r)
    simp only [ContinuousMap.comp_id] at ha hb
    exact ha.trans (ContinuousMap.Homotopic.trans hm hb)
  have h3 : ContinuousMap.Homotopic (ψ : C(S, S)) (φ.1 : C(S, S)) := by
    have h := h2.comp (ContinuousMap.Homotopic.refl (θ.symm : C(S, G.blowUp.Thickening)))
    rwa [ContinuousMap.comp_assoc (φ.1 : C(S, S)) θc,
      show θc.comp (θ.symm : C(S, G.blowUp.Thickening)) =
        ContinuousMap.id S from ContinuousMap.ext θ.apply_symm_apply,
      ContinuousMap.comp_id] at h
  obtain ⟨hψ, hmk⟩ := exists_mem_homeoGroup_mk_eq_of_homotopic hS hgn h3
  refine ⟨⟨ψ, hψ⟩, hmk, Fol, H, hFol ψ Φ c hc hjψ hA, fun _ => rfl, ?_, fun s => ?_, hprong⟩
  · rw [range_comp, ← image_compl_eq H.bijective, hrange, compl_compl]
  · show H (j (ψ s)) = H (Φ (H.symm (H (j s))))
    rw [H.symm_apply_apply, hjψ]

end FatGraph

end Surface

end
