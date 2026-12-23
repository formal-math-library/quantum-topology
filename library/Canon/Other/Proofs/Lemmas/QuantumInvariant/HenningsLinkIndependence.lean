import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedEquivalence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AdInvariant.Evaluation
import Canon.Other.Proofs.QuantumInvariant.Hennings.LinkValue

/-!
# The Hennings invariant of a framed link does not depend on the diagram

Two oriented sliced diagrams of one unoriented framed link, their strands numbered by the
components and then reversed where the orientations differ, are isotopic diagrams, so an invariant
integral gives them the same evaluation.

## Main result

* `Canon.IsHenningsLinkValue.unique`
-/

noncomputable section

namespace Canon

open SlicedTangle

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {R : TensorProduct k H H} {v : H} {χ : H →ₗ[k] k}

/-- An ad-invariant `χ` with `χ (S x) = χ (x G⁻²)`, such as an invariant integral, gives equal
evaluations to two oriented diagrams of one framed link. -/
theorem adInvariantEvaluation_eq_of_representsFramed (hv : IsRibbonElement R v)
    (had : IsAdInvariant χ) (hS : ∀ x, χ (HopfAlgebra.antipode k x) =
      χ (x * (HopfAlgebra.antipode k (balancedElement hv) *
        HopfAlgebra.antipode k (balancedElement hv)))) {F : SpatialFramedLink}
    {d d' : SlicedTangle Unit (NoCoupon Unit) [] []} {r r' : Fin F.numComponents → Bool}
    (hd : d.linkDiagram.RepresentsFramed (F.reverseComponents r))
    (hd' : d'.linkDiagram.RepresentsFramed (F.reverseComponents r')) :
    adInvariantEvaluation hv χ had d = adInvariantEvaluation hv χ had d' := by
  obtain ⟨d₁, hd₁, hf₁⟩ := exists_isNumberedDiagram hd
  obtain ⟨d₂, hd₂, hf₂⟩ := exists_isNumberedDiagram hd'
  have hF : (F.reverseComponents r).reverseComponents (fun i => r i ^^ r' i) =
      F.reverseComponents r' :=
    (F.reverseComponents_reverseComponents r _).trans
      (congrArg F.reverseComponents (funext fun i => by cases r i <;> cases r' i <;> rfl))
  have hflip : SlicedTangle.IsNumberedDiagram (F := F.reverseComponents r')
      (d₁.redirect _root_.id fun i => r i ^^ r' i) := by
    obtain ⟨L, hL, strand, e, hP, hiso, hlab, hocc⟩ := hd₁.redirect fun i => r i ^^ r' i
    have hvia : ∀ {G G' : SpatialFramedLink} (_ : G = G')
        (hn : G.numComponents = G'.numComponents), G.IsIsotopicVia G' (finCongr hn) := by
      rintro G _ rfl _
      exact G.isIsotopicVia_refl
    exact ⟨L, hL, strand, e.trans (finCongr rfl), hP, hiso.trans (hvia hF rfl), hlab, hocc⟩
  have hequiv := hflip.equivalent hd₂
  rw [colourStrands_eq_redirect] at hf₁ hf₂
  subst hf₁ hf₂
  have hforget := fun (κ : Type) (κ' : Type) (g : κ → κ') (s : κ → Bool)
      (x : SlicedTangle κ (NoCoupon κ) [] []) =>
    BeadCalculus.adInvariantEvaluation_eq_of_forgetDirections hv had
      (circleFunctional_antipode_of hv had hS) x (x.redirect g s)
      (forgetDirections_redirect g s x)
  exact ((hforget _ _ _ _ d₁).trans
    ((hforget _ _ _root_.id (fun i => r i ^^ r' i) d₁).symm.trans
      (adInvariantEvaluation_eq_of_equivalent hv _ hequiv))).trans (hforget _ _ _ _ d₂).symm

/-- At most one number is the Hennings invariant of a framed link. -/
theorem IsHenningsLinkValue.unique {hv : IsRibbonElement R v} {L : SpatialFramedLink} {z z' : k}
    (h : IsHenningsLinkValue hv χ L z) (h' : IsHenningsLinkValue hv χ L z') : z = z' := by
  obtain ⟨hχ, d, hd, rfl⟩ := h
  obtain ⟨-, d', hd', rfl⟩ := h'
  obtain ⟨r, hr⟩ := exists_representsFramed_reverseComponents hd
  obtain ⟨r', hr'⟩ := exists_representsFramed_reverseComponents hd'
  exact adInvariantEvaluation_eq_of_representsFramed hv (isAdInvariant_of_mul_comm hχ.mul_comm)
    (hv.apply_antipode hχ.isLeftIntegral (isAdInvariant_of_mul_comm hχ.mul_comm)) hr hr'

end Canon
