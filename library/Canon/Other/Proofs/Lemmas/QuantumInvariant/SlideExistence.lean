import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.SlideInvariance
import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourReflection
import Canon.Other.Proofs.Lemmas.Skein.Slide.NormalForm
import Canon.Other.Proofs.Lemmas.Skein.Slide.PlumbedSides
import Canon.Other.Proofs.Lemmas.Skein.Slide.SlideBands
import Canon.Other.Proofs.Lemmas.Skein.Slide.SlidLink

/-!
# Slides that keep the values

Any two components of a framed link are moved to the longitude and the meridian of a plumbing.
Putting the diagonal there, turned once backwards, gives a link with the same values `τ_ζ`,
`⟨·⟩'_r` and `θ_p` whose linking matrix is carried by an elementary transvection.

## Main results

* `Canon.SpatialFramedLink.exists_slid_of_plumbed`
* `Canon.SpatialFramedLink.exists_slide`
-/

noncomputable section

open Set Function Matrix
open scoped Manifold ContDiff Polynomial

namespace Canon.SpatialFramedLink

open Skein Skein.FrameParity Skein.SpaceBracket Skein.Slide Skein.Torus

/-- Putting the diagonal in the place of the meridian in a plumbing keeps the values: some link
with these curves has the linking matrix carried by a transvection and the same values. -/
theorem exists_slid_of_plumbed {Ψ : punctured × openUnitInterval → E3}
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ)
    (V : TopologicalSpace.Opens E3) (hV : Disjoint (range Ψ) V) (L : SpatialFramedLink)
    {i j : Fin L.numComponents} (hij : i ≠ j)
    (hrest : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ V)
    (hi : L.toFramedLink.band i = (plumbedPair hΨ hinj ho.injective_mfderiv x₂
      x₁).band (Fin.castAdd 1 (0 : Fin 1)))
    (hj : L.toFramedLink.band j = (plumbedPair hΨ hinj ho.injective_mfderiv x₂
      x₁).band (Fin.natAdd 1 (0 : Fin 1))) :
    ∃ (L' : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L'.numComponents),
      (∀ k, k ≠ i → L'.curve (e k) = L.curve k ∧ L'.framing (e k) = L.framing k) ∧
      L'.curve (e i) = layer Ψ x₃ (3 / 4) ∧
      L'.linkingMatrix.submatrix e e =
        (transvection j i (1 : ℤ))ᵀ * L.linkingMatrix * transvection j i (1 : ℤ) ∧
      L.HasSameWRTValues L' ∧ L.HasSameSO3RTValues L' ∧ L.HasSameThetaValues L' := by
  obtain ⟨L₃, L', e₃, e, h₃, hkeep, h₃i, hci, hturn, hmat⟩ := exists_slidLink hΨ hinj ho L hij
    (fun k hki hkj => (hV.mono_right (hrest k hki hkj)).symm) hi hj
  refine ⟨L', e, fun k hk => ⟨funext fun t =>
      congrArg Bundle.TotalSpace.proj (congrFun (hkeep k hk) t), funext fun t =>
      congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (congrFun (hkeep k hk) t)⟩,
    hci, hmat, ?_⟩
  have hP : IsUnit (transvection j i (1 : ℤ)).det := by
    rw [det_transvection_of_ne _ _ hij.symm]; exact isUnit_one
  -- the Kirby colour of even colours
  have heven : ∀ {M : ℕ} {a : ℂˣ}, 1 ≤ M → IsPrimitiveRoot (a : ℂ) (2 * (2 * M + 1)) →
      threadValue a L'.toFramedLink (fun _ => ProductToSum.evenKirbyColour a M) =
        threadValue a L.toFramedLink fun _ => ProductToSum.evenKirbyColour a M := fun hM ha => by
    obtain ⟨hreg, h2, hA, hrr⟩ := evenSlide_hypotheses hM ha
    exact threadValue_slideBand_even_eq (R := ℂ) hΨ hinj ho V hV L.toFramedLink hij hi hj hrest
      (L₃ := L₃.toFramedLink) (L' := L'.toFramedLink) e₃ e h₃i h₃
      (fun P m => hturn ℂ _ P m) hreg h2 hA hrr
  -- the Kirby colour of all colours
  have hfull : ∀ {r : ℕ} {a : ℂˣ}, 2 ≤ r → IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) →
      threadValue a L'.toFramedLink (fun _ => kirbyPolynomial a r) =
        threadValue a L.toFramedLink fun _ => kirbyPolynomial a r := fun {r a} hr ha => by
    refine threadValue_slideBand_eq (R := ℂ) hΨ hinj ho V hV L.toFramedLink
      hij hi hj hrest (L₃ := L₃.toFramedLink)
      (L' := L'.toFramedLink) e₃ e h₃i h₃
      (fun P m => hturn ℂ a P m) (fun x hx => ?_) (show 1 ≤ r by omega) ?_ (fun x hx => ?_)
    · exact (mul_eq_zero.1 hx).resolve_left (by
        simpa [_root_.zpow_neg] using LinkDiagram.sq_sub_inv_sq_ne_zero ha (by omega))
    · exact Units.ext (by
        rw [Units.val_pow_eq_pow_val, show 4 * r = 2 * (2 * r) by ring, ha.pow_eq_one,
          Units.val_one])
    · exact (mul_eq_zero.1 hx).resolve_left (Nat.cast_ne_zero.2 (by omega))
  refine ⟨fun r hr z hz x => (isWRTValue_iff_of_threadValue_eq e hP hmat r z ?_ x).symm,
    fun r hr hodd a ha x => (isSO3RTValue_iff_of_threadValue_eq e hP hmat r a ?_ x).symm,
    fun p hp a ha x => (isThetaValue_iff_of_threadValue_eq e hP hmat p a ?_ x).symm⟩
  · rcases eq_or_lt_of_le hr with rfl | hr'
    · have h0 : kirbyPolynomial (-z) 1 = 0 := by simp [kirbyPolynomial]
      have hzero : ∀ (N : SpatialFramedLink) (c : Fin N.numComponents),
          threadValue (-z) N.toFramedLink (fun _ => (0 : ℂ[X])) = 0 := fun N c =>
        Finset.sum_eq_zero fun k hk => absurd (Fintype.mem_piFinset.1 hk c) (by simp)
      rw [h0, hzero L i, hzero L' (e i)]
    · exact hfull hr' (LinkDiagram.isPrimitiveRoot_neg hz hr)
  · obtain ⟨M, rfl⟩ := hodd
    rw [show (2 * M + 1 - 1) / 2 = M by omega]
    exact heven (by omega) ha
  · rcases Nat.even_or_odd p with ⟨r, rfl⟩ | ⟨M, rfl⟩
    · rw [show (r + r - 1) / 2 + 1 = r by omega]
      exact hfull (by omega) (by rwa [show 2 * (2 * r) = 2 * (r + r) by ring])
    · rw [show (2 * M + 1 - 1) / 2 = M by omega, threadValue_kirbyPolynomial_eq_even (by omega) ha,
        threadValue_kirbyPolynomial_eq_even (by omega) ha]
      exact heven (by omega) ha

/-- **Slides keep the values**: for any two components some link has the same values at every
root and the linking matrix carried by the elementary transvection. -/
theorem exists_slide (L : SpatialFramedLink) {i j : Fin L.numComponents} (hij : i ≠ j) :
    ∃ (L' : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L'.numComponents),
      L.HasSameWRTValues L' ∧ L'.linkingMatrix.submatrix e e =
        (transvection i j (1 : ℤ))ᵀ * L.linkingMatrix * transvection i j (1 : ℤ) := by
  obtain ⟨L₁, e₁, D, hiso₁, ha, hva, hb, hvb⟩ := exists_slideData L hij.symm
  obtain ⟨η, δ, hΨ, hinj, ho, V, L₂, e₂, -, -, -, -, -, hV, hiso₂, hrest, hi, hj⟩ :=
    D.exists_plumbedSides L₁ (e₁.injective.ne hij.symm)
      (fun k hki hkj => subset_iUnion (fun k : {k // k ≠ e₁ j ∧ k ≠ e₁ i} => range (L₁.curve k))
        ⟨k, hki, hkj⟩) ha hva hb hvb
  set f := e₁.trans e₂
  have hiso : L.IsIsotopicVia L₂ f := hiso₁.trans hiso₂
  have hoth : ∀ k, k ≠ f j → k ≠ f i → range (L₂.curve k) ⊆ V := fun k hkj hki => by
    obtain ⟨k, rfl⟩ := e₂.surjective k
    obtain ⟨h, hc, -⟩ := hrest k (fun e => hkj (congrArg e₂ e)) (fun e => hki (congrArg e₂ e))
    rwa [hc]
  obtain ⟨L', e', -, -, hmat, hsame, -⟩ := exists_slid_of_plumbed hΨ hinj ho V hV L₂
    (f.injective.ne hij.symm) hoth hi hj
  refine ⟨L', f.trans e', fun r hr z hz x => ((IsIsotopicVia.isIsotopic
    hiso).isIsotopicUnoriented.isWRTValue_iff x).trans (hsame r hr z hz x), ?_⟩
  ext a b
  have := congrFun (congrFun hmat (f a)) (f b)
  simp only [submatrix_apply] at this ⊢
  show L'.linkingMatrix (e' (f a)) (e' (f b)) = _
  rw [this]
  have hL : L₂.linkingMatrix.submatrix f f = L.linkingMatrix := by
    ext a b; exact hiso.linkingMatrix_eq a b
  have ht : (transvection (f i) (f j) (1 : ℤ)).submatrix f f = transvection i j 1 := by
    ext a b; simp [transvection, single, one_apply]
  rw [← hL, ← ht, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  rfl

end Canon.SpatialFramedLink

end
