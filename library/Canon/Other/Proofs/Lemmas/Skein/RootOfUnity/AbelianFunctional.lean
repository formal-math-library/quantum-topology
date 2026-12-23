import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.AbelianShadow
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.BesideTransport
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.UnrolledValue

/-!
# Non-zero functionals with abelian shadows

The renormalised value beside a link in space, coloured by typical modules, is a linear form on
the skein module of the complement of the link. On a line of parameters it is not identically
zero, and it has the abelian shadows of its parameters; so each abelian character whose values at
the meridians are not `1` or `-1` is the shadow of a non-zero form.

## Main result

* `Canon.Skein.exists_hasShadow_abelianCharacter`
-/

noncomputable section

open Filter Complex
open scoped Manifold ContDiff Real Topology

namespace Canon.Skein

open SpaceBracket FrameParity WritheForm UnrolledWeightModule

/-- The unit by which the root of the shadows differs from `q^(1/2)` has the square `-1`. -/
lemma sq_shadowRoot_div_halfQ {N : ℕ} (hN : Odd N) :
    ((shadowRoot N * (halfQ N)⁻¹ : ℂˣ) : ℂ) ^ 2 = -1 := by
  rw [coe_shadowRoot_div_halfQ, ← pow_mul, mul_comm, pow_mul, I_sq, hN.neg_one_pow]

/-- On some line of parameters to a common end the value beside a link is not zero. -/
theorem exists_linkValue_besideLink_ne_zero {r : ℕ} [r.AtLeastTwo] (P : SpatialFramedLink)
    (hP : IsOpen P.toLink.complement) (hpos : 0 < P.numComponents) {α : Fin P.numComponents → ℂ}
    (hα : ∀ i, ∀ n : ℤ, α i ≠ n) (η : ℂˣ) :
    ∃ L : FramedLink (𝓡 3)
        (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))),
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), UnrolledWeightModule.linkValue r (fun i => α i + s * (I - α i)) η
        (toSpatial (besideLink P.toFramedLink (disjoint_image_toFramedLink P _ subset_rfl) L))
        (besideColouring (Sum.inr ()) P.toFramedLink (fun i => Sum.inl i)
          (disjoint_image_toFramedLink P _ subset_rfl) L) ≠ 0 := by
  obtain ⟨F, χ, e, hinl, ⟨ψ, h, hψ⟩, hne⟩ :=
    exists_beside_linkValue_ne_zero (r := r) P.toLink hpos α hα η
  have hsub : P.toFramedLink.imageᶜ ⊆
      ((⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := fun x hx hx' => hx (by
    obtain ⟨i, u, rfl⟩ := Set.mem_iUnion.1 hx'
    exact FramedLink.mem_image.2 ⟨i, u, rfl⟩)
  have hχ₀ : ∀ j, j ∉ Set.range e → χ j = Sum.inr () := fun j hj => by
    rcases hc : χ j with i | u
    · exact absurd ⟨i, ((hinl j i).1 hc).symm⟩ hj
    · rfl
  obtain ⟨L, σ, φ, hφ, hvia, hcol, -⟩ := exists_besideLink_isIsotopicVia (k₀ := Sum.inr ())
    (P := P.toFramedLink) (f := fun i => (Sum.inl i : Fin P.numComponents ⊕ Unit))
    (disjoint_image_toFramedLink P _ subset_rfl) hsub
    (ι := e) (fun i j hij => Sum.inl.inj (((hinl _ i).2 rfl).symm.trans
      (((hinl _ j).2 hij).trans rfl)))
    (fun i => (hinl _ i).2 rfl) hχ₀ ψ h hψ
  refine ⟨L, hne.mono fun s hs => ?_⟩
  have h1 := (congrArg (UnrolledWeightModule.linkValue r (fun i => α i + s * (I - α i)) η F)
      (funext hcol)).symm.trans (linkValue_of_isIsotopicVia hvia _)
  have h2 := h1.trans (linkValue_of_framing (M := (toSpatial (besideLink P.toFramedLink
      (disjoint_image_toFramedLink P _ subset_rfl) L)).toLink)
    (φ := (toSpatial (besideLink P.toFramedLink
      (disjoint_image_toFramedLink P _ subset_rfl) L)).framing)
    (hφ := (toSpatial _).isFraming) _)
  exact fun h0 => hs (h2.trans (mul_eq_zero.2 (Or.inl h0)))

/-- **Non-zero functionals with abelian shadows.** Each abelian character of the complement of a
link whose values at the meridians are not `1` or `-1` is the shadow of a non-zero form on the
skein module of the complement. -/
theorem exists_hasShadow_abelianCharacter {N : ℕ} (hN : Odd N) (h3 : 3 ≤ N) [N.AtLeastTwo]
    (P : SpatialFramedLink) (hP : IsOpen P.toLink.complement) (hpos : 0 < P.numComponents)
    (x : (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))
    (t : Fin P.numComponents → ℂˣ) (ht : ∀ i, t i ≠ 1 ∧ t i ≠ -1) :
    ∃ φ : SkeinModule ((standardOrientation 3).restrict
        (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))
        ℂ (shadowRoot N) →ₗ[ℂ] ℂ,
      φ ≠ 0 ∧ HasShadow N (x₀ := x) (P.toLink.abelianCharacter t x) φ := by
  choose α hα hαt using fun i => exists_meridianValue_eq (ht i)
  obtain ⟨L, hL⟩ := exists_linkValue_besideLink_ne_zero (r := N) P hP hpos hα
    (shadowRoot N * (halfQ N)⁻¹)
  have hV := fun γ : Fin P.numComponents → ℂ =>
    isDiagrammaticValue_abelian (r := N) (α := γ) h3 (sq_shadowRoot_div_halfQ hN)
  rw [inv_mul_cancel_right] at hV
  have hU : Disjoint P.toFramedLink.image
      ((⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := disjoint_image_toFramedLink P _ subset_rfl
  obtain ⟨ψ, hψ, hs⟩ := exists_hasShadow_of_line P hP hpos x (β := fun _ => I) hα
    (φ := fun γ => (hV γ).besideFunctional (fun i => Sum.inl i) hU)
    (fun γ L' => IsDiagrammaticValue.besideFunctional_mk _ hU (hV γ) L')
    ⟨SkeinModule.mk _ ℂ _ L, hL.mono fun s hs h0 =>
      hs ((IsDiagrammaticValue.besideFunctional_mk _ hU (hV _) L).symm.trans h0)⟩
    fun γ hγ => hasShadow_abelianCharacter_linkValue hN P hP hpos x γ _
      (fun L' => IsDiagrammaticValue.besideFunctional_mk _ hU (hV γ) L') hγ
  refine ⟨ψ, hψ, ?_⟩
  simp only [hαt] at hs
  exact hs

end Canon.Skein

end
