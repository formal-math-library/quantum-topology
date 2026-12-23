import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BraidForm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BraidedSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.SlideValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Hennings.KirbyInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HenningsClosureValue

/-!
# Band slides keep the Hennings evaluation

Up to isotopy without directions every band slide is a slide at a positive crossing of a closed
braid with blackboard framings. The slid link is drawn by a block cable with one letter left out
and one curl, and by the slide identity it has the Hennings value of the closed braid.

## Main results

* `Canon.IsRibbonElement.isInvariantIntegral`
* `Canon.exists_isHenningsLinkValue_slide`
* `Canon.SpatialFramedLink.IsBandSlide.adInvariantEvaluation_eq`
-/

noncomputable section

open scoped TensorProduct

namespace Canon

open SlicedTangle BeadCalculus

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  {hv : IsRibbonElement R v} {χ : H →ₗ[k] k}

/-- Over a ribbon Hopf algebra an ad-invariant left integral is an invariant integral. -/
theorem IsRibbonElement.isInvariantIntegral (hv : IsRibbonElement R v) (had : IsAdInvariant χ)
    (hχ : IsLeftIntegral χ) : IsInvariantIntegral χ := by
  refine ⟨hχ, fun x y => ?_⟩
  have hG := isPivotalElement_balancedElement hv
  set G := balancedElement hv
  set μ := χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k G)
  have hμ : ∀ a, χ a = μ (G * a) := fun a => by
    simp [μ, ← mul_assoc, hG.isGroupLikeElem.antipode_mul_cancel]
  rw [hμ, hμ, ← mul_assoc, circleFunctional_cyclic hv had, hG.mul_eq,
    circleFunctional_cyclic hv had G, mul_assoc]

variable [FiniteDimensional k H]

/-- Links isotopic without directions have the same Hennings values. -/
theorem IsHenningsLinkValue.of_isIsotopicUnoriented {A B : SpatialFramedLink} {z : k}
    (h : IsHenningsLinkValue hv χ A z) (hAB : A.IsIsotopicUnoriented B) :
    IsHenningsLinkValue hv χ B z :=
  let ⟨hχ, d, hd, hz⟩ := h
  ⟨hχ, d, hd.of_isIsotopicUnoriented hAB, hz⟩

open BraidGroup BraidWord CableFormula BraidBeads in
/-- A closed braid and the block cable that draws a slide at one of its positive crossings, with
one positive curl on the joined component, have one Hennings value. -/
theorem exists_isHenningsLinkValue_slide (hχ : IsInvariantIntegral χ)
    {M B C : SpatialFramedLink} {i j : Fin M.numComponents} (hij : i ≠ j)
    {n : ℕ} {u w : BraidWord (n + 1)} {e : Fin (n + 1 - 1)}
    {f : Fin (n + 1) → Fin M.numComponents}
    (hf : IsLabelledClosure (ofWord (u ++ (e, true) :: w : BraidWord (n + 1))) M f)
    (hlow : f (toPerm (ofWord u) (left e)) = j)
    (hup : f (toPerm (ofWord u) (right e)) = i)
    {s : Fin (n + 1) → ℕ} (hs : ∀ p, s p = if f p = j then 2 else 1)
    {N d : ℕ} (hN : ∑ p, s p = N + 1) (hd : d = 0 ∨ d = 1)
    {W : BraidWord (N + 1)} (hW : W = toWord (N + 1) (blockLetters u s ++
      ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
        blockLetters w (s ∘ toPerm (ofWord u) ∘
          Equiv.swap (left e) (right e)))))
    {g : Fin (N + 1) → Fin C.numComponents} (hg : IsLabelledClosure (ofWord W) C g)
    {φ : Fin C.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ k, IsFraming (C.curve k) (φ k)}
    (hfr : ∀ k, (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber k = C.framingNumber k +
      if g (topName (blockStart s (toPerm (ofWord u) (right e)))) = k then 1 else 0)
    (hB : (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).IsIsotopicUnoriented B) :
    ∃ z, IsHenningsLinkValue hv χ M z ∧ IsHenningsLinkValue hv χ B z := by
  refine ⟨_, hf.isHenningsLinkValue_closedWordValue hv hχ, ?_⟩
  have h := hg.isHenningsLinkValue_of_framingNumber hv hχ (φ := φ) (hφ := hφ)
    (T := [(topName (blockStart s (toPerm (ofWord u) (right e))), true)])
    fun k => by simpa using hfr k
  have hsame : ∀ p, (toPerm (ofWord (u ++ (e, true) :: w : BraidWord (n + 1)))).SameCycle
      (toPerm (ofWord u) (left e)) p ↔ f p = j := fun p => by
    rw [← hlow, eq_comm]
    exact (hf.apply_eq_iff _ _).symm
  subst hW
  rw [cycleTrace_blockSlide_of_isLeftIntegral hv hχ.isLeftIntegral
    (isAdInvariant_of_mul_comm hχ.mul_comm) u w e s
    (fun p => by rw [hs]; exact if_congr (hsame p).symm rfl rfl)
    (fun hc => hij (hup.symm.trans ((hsame _).1 hc))) hN hd] at h
  exact h.of_isIsotopicUnoriented hB

/-- **A band slide keeps the Hennings evaluation**: diagrams of the two links have one evaluation
by any ad-invariant left integral. -/
theorem SpatialFramedLink.IsBandSlide.adInvariantEvaluation_eq {A B : SpatialFramedLink}
    (h : A.IsBandSlide B) (hχ : IsLeftIntegral χ) (had : IsAdInvariant χ)
    {d d' : SlicedTangle Unit (NoCoupon Unit) [] []}
    (hd : d.linkDiagram.toUnorientedDiagram.RepresentsFramed A)
    (hd' : d'.linkDiagram.toUnorientedDiagram.RepresentsFramed B) :
    adInvariantEvaluation hv χ had d = adInvariantEvaluation hv χ had d' := by
  obtain ⟨M, i, j, p, ρ, hAM, hb, hg, hbb, ⟨hM⟩, hB⟩ := h.exists_braided_site
  obtain ⟨n, u, w, e, f, s, N, l, C, g, φ, hφ, hf, hlow, hup, hs, hN, hl, hC, hfr, hiso⟩ :=
    hM.exists_word_of_isSlideAt hb hg hbb hB
  obtain ⟨z, ⟨_, a, ha, rfl⟩, ⟨_, b, hb', hzb⟩⟩ := exists_isHenningsLinkValue_slide (hv := hv)
    (hv.isInvariantIntegral had hχ) hM.ne hf hlow hup hs hN hl rfl hC hfr hiso
  rw [adInvariantEvaluation_eq_of_toUnorientedDiagram hχ had
      (hd.of_isIsotopicUnoriented hAM) ha, ← hzb,
    adInvariantEvaluation_eq_of_toUnorientedDiagram hχ had hb' hd']

end Canon

end
