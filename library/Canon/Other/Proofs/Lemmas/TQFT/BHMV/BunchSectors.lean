import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalNegligible
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceMonodromy

/-!
# The sectors of an operator that adds the loop round a bunch of legs

An operator that adds, beside every link over the window of the legs, the upright loop of the
window round a bunch of legs has the sectors of this bunch: on the vectors of petals followed by
what comes through a clasp of `c` strands in the bunch it is the eigenvalue of a loop round `c`
strands.

## Main results

* `Canon.BHMVPlanar.hasBunchSectors_of_vector_eq`
-/

noncomputable section

open Set Function CategoryTheory
open Canon.PlanarMatching (petalSize)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open SegmentSlide (uprightSupport)
open Skein.Encircling (loopEigen)

variable {g : ℕ} {K : Type*} [Field K] {A : Kˣ} {δ : K}

/-- An operator that adds the loop of the window round a bunch has the sectors of the bunch. -/
theorem hasBunchSectors_of_vector_eq (hg : 0 < g)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    {T : Module.End K (bhmvStateSpace K A [g])} {a : Fin g → ℕ} {k n : ℕ}
    (hT : ∀ N Z : ℝ → ℝ, ContDiff ℝ ∞ N → (∀ t, 0 < deriv N t) → ContDiff ℝ ∞ Z →
      (∀ t, 0 < deriv Z t) → N (-1) = 0 → N 1 = 1 → Z 0 = 1 / 2 →
      (∀ t ∈ Icc (-1 : ℝ) 1, Z t ∈ Ioo (0 : ℝ) 1) →
      ∀ (y₀ y₁ u₀ u₁ c₀ : ℝ) (L X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])),
        (inSpace L).image ⊆ legSpan a y₀ → -(26 / 25) < y₀ → y₁ ∈ Ioo y₀ (-(101 / 100)) →
        u₀ < u₁ → (u₀ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2) ∧ u₁ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2)) →
        (∀ r : Fin (petalSize a), ((r : ℕ) < k → petalRow a r < u₀) ∧ (k ≤ r → u₀ < petalRow a r) ∧
          ((r : ℕ) < k + n → petalRow a r < u₁) ∧ (k + n ≤ r → u₁ < petalRow a r)) →
        c₀ ≠ 0 →
        (inSpace X).support = uprightSupport N Z (u₀, y₁) (u₁, y₁) c₀ ∪ (inSpace L).support →
        T (bhmvStateSpace.vector K A L) = bhmvStateSpace.vector K A X) :
    HasBunchSectors δ T a k n := by
  intro c m h P hP y G e
  induction y using TL.hom_induction with
  | h0 => simp
  | hadd f f' hf hf' =>
    simp only [Preadditive.add_comp, map_add, hf, hf', smul_add]
  | hsingle D s =>
    rw [Linear.smul_comp, map_smul, map_smul, map_smul, smul_comm _ s]
    refine congrArg (s • ·) ?_
    obtain ⟨ξ, η, x, hξs, hξ', hηs, hη', hξ, hη, hx, hx1⟩ := exists_bandCharts hg a
    obtain ⟨L₀, hL₀⟩ := exists_link_petalNet a D
    have hrow := (exists_legRow hξs hξ' hηs hη' hξ hη hx hx1 hL₀).1
    obtain ⟨val, hval⟩ := hrow.exists_isRowValue (A := A) (by simp)
      (isIntervalBundleWithZeroSection_regionProj g) hδA hδ
    obtain ⟨u₀, u₁, c₀, N, Z, ℓ, ⟨hN, hN', hZ, hZ', hN0, hN1, hZ0, hZm⟩, hc₀, -, hclasp, hu,
      hu', hcut, hy₁, H⟩ := exists_legLoop hx hx1 hL₀ hδA hδ hval h
    let p : SkeinModule (standardHandlebodyOrientation [g]) K A →ₗ[K] bhmvStateSpace K A [g] :=
      Submodule.mkQ _
    simp only [← val_eq_petalVector_comp hg hx hx1 hL₀ hδA hδ hval]
    have hop := apply_mkQ_eq hδ T p val _ (fun M => by
      obtain ⟨d, L, X, hL, hX, eL, eX⟩ := H M
      refine ⟨d, ?_⟩
      rw [← map_smul p, ← map_smul p, ← eL, ← eX]
      exact hT N Z hN hN' hZ hZ' hN0 hN1 hZ0 hZm _ _ _ _ _ L X hL (hη 0).1 hy₁ hu hu' hcut hc₀ hX)
      (eqToHom (TL.of_congr h) ≫ TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ k))
        (G ≫ P.asHom ≫ e)) (𝟙 (TLCat.of δ m)) ≫ eqToHom (TL.of_congr h.symm))
    refine hop.trans ?_
    have hℓ := hclasp c P hP G e (PlanarMatching.id _)
    simp only [TL.diagram_id, Category.id_comp] at hℓ
    show p _ = loopEigen A c • p _
    rw [← map_smul p, ← hℓ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (TL.tensorHom δ _ _) (TL.tensorHom δ _ _), TL.tensorHom_comp,
      TL.tensorHom_comp]
    simp only [Category.assoc, Category.id_comp]

end Canon.BHMVPlanar

end
