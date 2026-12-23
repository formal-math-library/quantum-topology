import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Linking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.NormalForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.KirbyInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SlideExistence
import Canon.Other.Proofs.Lemmas.Skein.Slide.Staircase

/-!
# Band slides keep the values `τ_ζ`, `⟨·⟩'_r` and `θ_p`

A band slide is, up to isotopy, a band sum along a band in normal form. Its curves are isotopic to
those of a plumbing with the diagonal in the place of the meridian and its framing numbers are
those of a slide, so it is isotopic with its framings to the slid link, which has the values of
the link it comes from. With blow-ups this gives the invariance under Kirby moves.

## Main results

* `Canon.SpatialFramedLink.hasSameValues_of_plumbedSum`
* `Canon.SpatialFramedLink.IsBandSlide.hasSameWRTValues`
* `Canon.SpatialFramedLink.IsKirbyEquivalent.hasSameWRTValues`
* `Canon.SpatialFramedLink.IsKirbyEquivalent.hasSameSO3RTValues`
* `Canon.SpatialFramedLink.IsKirbyEquivalent.hasSameThetaValues`
-/

noncomputable section

open Set Function Matrix
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

open Skein Skein.FrameParity Skein.SpaceBracket Skein.Slide Skein.Torus

/-- The value `⟨·⟩'_r` does not depend on the isotopy class or on directions. -/
theorem IsIsotopicUnoriented.isSO3RTValue_iff {A B : SpatialFramedLink}
    (h : A.IsIsotopicUnoriented B) (r : ℕ) (a : ℂˣ) (x : ℂ) :
    A.IsSO3RTValue r a x ↔ B.IsSO3RTValue r a x := by
  obtain ⟨D, hD⟩ := A.exists_representsFramed
  obtain ⟨E, hE⟩ := B.exists_representsFramed
  rw [hD.isSO3RTValue_iff, hE.isSO3RTValue_iff, hD.so3RTValue_eq hE h]

/-- A link that comes from `L`, moved to the plumbing as `L₂`, by putting the diagonal in the place
of the meridian, with the framing numbers of a slide, has the values of `L`. -/
theorem hasSameValues_of_plumbedSum {Ψ : punctured × openUnitInterval → E3}
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ)
    (V : TopologicalSpace.Opens E3) (hV : Disjoint (range Ψ) V) {L L₂ M : SpatialFramedLink}
    {f : Fin L.numComponents ≃ Fin L₂.numComponents} (hiso : L.IsIsotopicVia L₂ f)
    (g : Fin L.numComponents ≃ Fin M.numComponents) {i j : Fin L.numComponents} (hij : i ≠ j)
    (hrest : ∀ k, k ≠ i → k ≠ j → range (L₂.curve (f k)) ⊆ V)
    (hi : L₂.toFramedLink.band (f i) = (plumbedPair hΨ hinj ho.injective_mfderiv x₂
      x₁).band (Fin.castAdd 1 (0 : Fin 1)))
    (hj : L₂.toFramedLink.band (f j) = (plumbedPair hΨ hinj ho.injective_mfderiv x₂
      x₁).band (Fin.natAdd 1 (0 : Fin 1)))
    (ψ : AmbientIsotopy) (h : Fin L.numComponents → CircleReparam)
    (hkeep : ∀ k, k ≠ i → ∀ t,
      ψ.toFun 1 (M.curve (g k) t) = L₂.curve (f k) ((h k).toFun t))
    (hsum : ∀ t, ψ.toFun 1 (M.curve (g i) t) = layer Ψ x₃ (3 / 4) ((h i).toFun t))
    (hn : ∀ k, k ≠ i → M.framingNumber (g k) = L.framingNumber k)
    (hni : M.framingNumber (g i) =
      L.framingNumber i + L.framingNumber j + 2 * L.linkingMatrix i j) :
    L.HasSameWRTValues M ∧ L.HasSameSO3RTValues M ∧ L.HasSameThetaValues M := by
  obtain ⟨L', e, hcur, hci, hmat, hsame, hsame', hsame''⟩ :=
    exists_slid_of_plumbed hΨ hinj ho V hV L₂
    (f.injective.ne hij) (fun k hki hkj => by
      obtain ⟨k, rfl⟩ := f.surjective k
      exact hrest k (fun h => hki (congrArg f h)) fun h => hkj (congrArg f h)) hi hj
  have hdiag : ∀ (F : SpatialFramedLink) k, F.linkingMatrix k k = F.framingNumber k :=
    fun F k => dif_pos rfl
  have hfk : ∀ k, L₂.framingNumber (f k) = L.framingNumber k := fun k => by
    rw [← hdiag, ← hdiag, hiso.linkingMatrix_eq]
  have hL' : ∀ k, L'.framingNumber (e (f k)) = M.framingNumber (g k) := fun k => by
    rw [← hdiag L']
    have := congrFun (congrFun hmat (f k)) (f k)
    rw [submatrix_apply] at this
    rw [this, show (transvection (f j) (f i) (1 : ℤ))ᵀ = transvection (f i) (f j) 1 by
      simp [transvection, transpose_single]]
    rcases eq_or_ne k i with rfl | hk
    · rw [mul_transvection_apply_same, transvection_mul_apply_same, transvection_mul_apply_same,
        L₂.isSymm_linkingMatrix.apply (f k) (f j)]
      simp only [hiso.linkingMatrix_eq, hdiag, hni]
      ring
    · rw [mul_transvection_apply_of_ne _ _ _ _ (f.injective.ne hk),
        transvection_mul_apply_of_ne _ _ _ _ (f.injective.ne hk), hdiag, hfk, hn k hk]
  have hiso' : M.IsIsotopicVia L' (g.symm.trans (f.trans e)) := by
    refine isIsotopicVia_of_framingNumber_eq _ ψ (fun k => h (g.symm k)) (fun k t => ?_) fun k => ?_
    · obtain ⟨k, rfl⟩ := g.surjective k
      simp only [Equiv.trans_apply, g.symm_apply_apply]
      rcases eq_or_ne k i with rfl | hk
      · rw [hci, hsum]
      · rw [(hcur (f k) (f.injective.ne hk)).1, hkeep k hk]
    · obtain ⟨k, rfl⟩ := g.surjective k
      simp only [Equiv.trans_apply, g.symm_apply_apply, hL']
  have h₁ := (IsIsotopicVia.isIsotopic hiso).isIsotopicUnoriented
  have h₂ := (IsIsotopicVia.isIsotopic hiso').isIsotopicUnoriented
  exact ⟨fun r hr z hz x => ((h₁.isWRTValue_iff x).trans (hsame r hr z hz x)).trans
      (h₂.isWRTValue_iff x).symm,
    fun r hr ho a ha x => ((h₁.isSO3RTValue_iff r a x).trans (hsame' r hr ho a ha x)).trans
      (h₂.isSO3RTValue_iff r a x).symm,
    fun p hp a ha x => ((h₁.isThetaValue_iff x).trans (hsame'' p hp a ha x)).trans
      (h₂.isThetaValue_iff x).symm⟩

/-- A band slide keeps the three values. -/
theorem IsBandSlide.hasSameValues {A B : SpatialFramedLink} (h : A.IsBandSlide B) :
    A.HasSameWRTValues B ∧ A.HasSameSO3RTValues B ∧ A.HasSameThetaValues B := by
  obtain ⟨e, i, j, ε, φ, h⟩ := h
  obtain ⟨L, i', j', D, c, d, M, g, hij, hc, hd, ha, hva, hb, hvb, hM, hA, hB⟩ := h.exists_sumLink
  obtain ⟨Ψ, hΨ, hinj, ho, V, L₂, f, ψ, hr, hV, hiso, hrest, hi, hj, hkeep, hsum⟩ :=
    D.exists_plumbedSum L (fun k hki hkj => subset_iUnion
      (fun k : {k // k ≠ i' ∧ k ≠ j'} => range (L.curve k.1)) ⟨k, hki, hkj⟩)
      ha hva hb hvb hc hd hM
  obtain ⟨hw, hso, hth⟩ := hasSameValues_of_plumbedSum hΨ hinj ho V hV hiso g hij hrest hi hj ψ hr
    hkeep hsum (fun k hk => SlideData.IsSumLink.framingNumber_eq_of_ne hM hb hvb hk)
    (SlideData.IsSumLink.framingNumber_eq hc hd hM ha hva hb hvb)
  exact ⟨fun r hr' z hz x => ((hA.isWRTValue_iff x).trans (hw r hr' z hz x)).trans
      (hB.isWRTValue_iff x).symm,
    fun r hr' hodd a hprim x => ((hA.isSO3RTValue_iff r a x).trans
      (hso r hr' hodd a hprim x)).trans (hB.isSO3RTValue_iff r a x).symm,
    fun p hp a hprim x => ((hA.isThetaValue_iff x).trans (hth p hp a hprim x)).trans
      (hB.isThetaValue_iff x).symm⟩

/-- A band slide keeps the values `τ_ζ`. -/
theorem IsBandSlide.hasSameWRTValues {A B : SpatialFramedLink} (h : A.IsBandSlide B) :
    A.HasSameWRTValues B :=
  h.hasSameValues.1

/-- A band slide keeps the values `⟨·⟩'_r`. -/
theorem IsBandSlide.hasSameSO3RTValues {A B : SpatialFramedLink} (h : A.IsBandSlide B) :
    A.HasSameSO3RTValues B :=
  h.hasSameValues.2.1

/-- A band slide keeps the values `θ_p`. -/
theorem IsBandSlide.hasSameThetaValues {A B : SpatialFramedLink} (h : A.IsBandSlide B) :
    A.HasSameThetaValues B :=
  h.hasSameValues.2.2

/-- **Kirby invariance**: Kirby equivalent framed links have the same values `τ_ζ`. -/
theorem IsKirbyEquivalent.hasSameWRTValues {A B : SpatialFramedLink}
    (h : A.IsKirbyEquivalent B) : A.HasSameWRTValues B := fun r hr z hz x =>
  h.isWRTValue_iff_of_slide hr hz (fun _ _ h' => h'.hasSameWRTValues r hr z hz) x

/-- Kirby equivalent framed links have the same values `⟨·⟩'_r`. -/
theorem IsKirbyEquivalent.hasSameSO3RTValues {A B : SpatialFramedLink}
    (h : A.IsKirbyEquivalent B) : A.HasSameSO3RTValues B := fun r hr hodd a ha x =>
  h.isSO3RTValue_iff_of_slide hr hodd ha (fun {A' B' D E} hAB hD hE =>
    ((hE.isSO3RTValue_iff _).1 (((hAB.hasSameSO3RTValues r hr hodd a ha) _).1
      ((hD.isSO3RTValue_iff _).2 rfl)))) x

/-- Kirby equivalent framed links have the same values `θ_p`. -/
theorem IsKirbyEquivalent.hasSameThetaValues {A B : SpatialFramedLink}
    (h : A.IsKirbyEquivalent B) : A.HasSameThetaValues B := fun p hp a ha x =>
  h.isThetaValue_iff_of_slide hp ha (fun _ _ h' => h'.hasSameThetaValues p hp a ha) x

end Canon.SpatialFramedLink

end
