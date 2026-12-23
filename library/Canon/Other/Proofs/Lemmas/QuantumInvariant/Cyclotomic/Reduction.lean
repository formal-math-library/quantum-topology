import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AlgebraicallySplit
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HomologySphereDet
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.SplitDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SlideInvariance

/-!
# Lawrence's integrality, reduced to slides

The presentation of an integral homology sphere has unimodular linking matrix. Blow-ups and
reversals keep the value `τ_ζ`; if slides that realise elementary transvections do so too, the
presentation has the values of an algebraically split link with framings `±1`, which lie in
`ℤ[ζ]`.

## Main results

* `Canon.SpatialFramedLink.exists_split_isWRTValue_iff`
* `Canon.ClosedOrientedManifold.wrtInvariant_mem_adjoin_of_slide`
-/

noncomputable section

open Matrix

namespace Canon

namespace SpatialFramedLink

/-- If slides realise the transvections and keep the values, a framed link with unimodular
linking matrix has the values of an algebraically split one with framings `±1`. -/
theorem exists_split_isWRTValue_iff
    (hslide : ∀ (L : SpatialFramedLink) (i j : Fin L.numComponents), i ≠ j →
      ∃ (L' : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L'.numComponents),
        L.HasSameWRTValues L' ∧ L'.linkingMatrix.submatrix e e =
          (transvection i j (1 : ℤ))ᵀ * L.linkingMatrix * transvection i j (1 : ℤ))
    {L : SpatialFramedLink} (hu : IsUnit L.linkingMatrix.det) :
    ∃ (L' : SpatialFramedLink) (g : Fin L'.numComponents → ℤ),
      L.HasSameWRTValues L' ∧ (∀ i, IsUnit (g i)) ∧ L'.linkingMatrix = diagonal g :=
  exists_related_diagonal (fun h h' r hr z hz x => (h r hr z hz x).trans (h' r hr z hz x))
    (fun h _ _ _ _ x => h.isWRTValue_iff x)
    (fun ⟨_, _, ha, hab, hb⟩ _ hr _ hz x =>
      ((ha.isWRTValue_iff x).trans (hab.isWRTValue_iff hr hz x)).trans (hb.isWRTValue_iff x))
    hslide L hu

end SpatialFramedLink

namespace ClosedOrientedManifold

/-- Lawrence's integrality for a homology sphere with a presentation, given slides that realise
the transvections and keep the values. -/
theorem wrtInvariant_mem_adjoin_of_slide
    (hslide : ∀ (L : SpatialFramedLink) (i j : Fin L.numComponents), i ≠ j →
      ∃ (L' : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L'.numComponents),
        L.HasSameWRTValues L' ∧ L'.linkingMatrix.submatrix e e =
          (transvection i j (1 : ℤ))ᵀ * L.linkingMatrix * transvection i j (1 : ℤ))
    (M : ClosedOrientedManifold 3) (hM : IsIntegralHomologySphere M.carrier)
    (hex : ∃ L, M.IsPresentedBy L) (r : ℕ) (hr : 0 < r) (z : ℂˣ)
    (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) :
    (∃ x : ℂ, M.IsWRTInvariant r z x) ∧
      ∀ x : ℂ, M.IsWRTInvariant r z x → x ∈ Algebra.adjoin ℤ ({(z : ℂ) ^ 4} : Set ℂ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨L, hL⟩ := hex
    by_cases h1 : r = 1
    · exact ⟨1, ⟨hr, hz⟩, L, hL, by rw [if_pos h1]⟩
    · obtain ⟨x, hx, -⟩ := (L.existsUnique_values r z).2.1
      exact ⟨x, ⟨hr, hz⟩, L, hL, by rw [if_neg h1]; exact hx⟩
  · rintro x ⟨-, F, hF, hx⟩
    split_ifs at hx
    · exact hx ▸ one_mem _
    · obtain ⟨L', g, hiff, hg, hm⟩ :=
        SpatialFramedLink.exists_split_isWRTValue_iff hslide (hF.isUnit_det hM)
      exact L'.mem_adjoin_of_isWRTValue_of_diagonal g hg hm hr hz ((hiff r hr z hz x).1 hx)

end ClosedOrientedManifold

end Canon

end
