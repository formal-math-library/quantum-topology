import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.LinkingRelation
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SurgeryWeight

/-!
# The shift of weights under surgery inside a filling

The weights of the two closed composites of a test with a filling and with a surgery on it differ
by an amount free of the test plus a difference of signatures: that of any matrix that allows the
values on the tubes in the composite less that of its block of the presenting link.

## Main results

* `Canon.WeightedBordism.exists_weight_shift`
-/

noncomputable section

open Set Function Topology LinearMap
open scoped Manifold ContDiff

namespace Canon.WeightedBordism

variable {S : ExtendedSurface} (x x' : WeightedBordism ExtendedSurface.empty S) {n : ℕ}
  {τ : Fin n → Circle × ℂ → x.bordism.carrier} {σ : Fin n → Circle × ℂ → x'.bordism.carrier}
  {ψ : x.bordism.carrier → x'.bordism.carrier}

/-- Surgery along tubes in a filling shifts the weights of closed composites by an integer free of
the test plus the difference of signatures of a matrix allowing the values on the tubes in an open
piece of the composite that holds them. -/
theorem exists_weight_shift (h : x.bordism.IsSurgeryAlong x'.bordism τ σ ψ) :
    ∃ s : ℤ, ∀ (y : WeightedBordism S ExtendedSurface.empty) {Z : Type} [TopologicalSpace Z]
      (f : Z → (x.bordism.comp y.bordism).carrier) (_ : Continuous f) (_ : Injective f)
      (θ : Fin n → Circle × ℂ → Z) (hθ : IsEmbeddedTubeFamily θ)
      (_ : ∀ i p, f (θ i p) = x.bordism.compTubes y.bordism τ i p) {k : ℕ}
      (A : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℤ) (_ : A.IsSymm)
      (_ : ∀ u, hθ.values u ∈ linkingRelation A),
      (x'.comp y).weight = (x.comp y).weight + s +
        (IntegralForm.signature A - IntegralForm.signature A.toBlocks₁₁) := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  refine ⟨x'.weight - x.weight - maslovIndex (tubesForm (Fin n)) (ker (fst ℝ _ _))
    (ker (snd ℝ _ _)) (relationPreimage (x.bordism.exteriorRelation
      h.gluing.link.isEmbeddedTubeFamily h.range_subset) S.lagrangian),
    fun y Z _ f hf hfi θ hθ hfθ k A hA hval => ?_⟩
  have hlink := Bordism.isFramedLinkTubes_compTubes y.bordism h.gluing.link h.range_subset
  have hint := x.bordism.range_compTubes_subset h.range_subset y.bordism
  have hlag : IsLagrangian (tubesForm (Fin n)) (relationPreimage
      ((x.bordism.comp y.bordism).exteriorRelation hlink.isEmbeddedTubeFamily hint)
        ExtendedSurface.empty.lagrangian) :=
    IsLagrangian.relationPreimage tubesForm_isAlt ExtendedSurface.empty.surface.cupForm_isAlt
      tubesForm_nondegenerate ExtendedSurface.empty.surface.cupForm_nondegenerate
      ((x.bordism.comp y.bordism).isLagrangian_exteriorRelation hlink hint)
      ExtendedSurface.empty.isLagrangian
  let g : C(coresExterior θ, coresExterior (x.bordism.compTubes y.bordism τ)) :=
    ⟨fun z => ⟨f z, fun hm => z.2 (by
      obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨i, c, hfi ((hfθ i (c, 0)).trans hc)⟩)⟩,
      (hf.comp continuous_subtype_val).subtype_mk _⟩
  have hle : relationPreimage
      ((x.bordism.comp y.bordism).exteriorRelation hlink.isEmbeddedTubeFamily hint)
        ExtendedSurface.empty.lagrangian ≤ linkingRelation A := by
    intro v hv
    obtain ⟨w, -, hmem⟩ := mem_relationPreimage.1 hv
    obtain ⟨u, rfl, -⟩ := (Bordism.mem_exteriorRelation _ _ _).1 hmem
    rw [← hθ.values_map hlink.isEmbeddedTubeFamily g fun i p => Subtype.ext (hfθ i _)]
    exact hval _
  rw [x.weight_comp_of_isSurgeryAlong x' h y, eq_linkingRelation_of_le hA hlag hle,
    maslovIndex_linkingRelation hA]

end Canon.WeightedBordism

end
