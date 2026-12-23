import Canon.RepresentationTheory.Categorification.KLR.GradedInd.Defs

noncomputable section

open CategoryTheory QuiverHecke TensorProduct

namespace KLR.GradedInd.Defs.Sanity

open SimpleGraph SimpleGraph.KlrParabolicInclusion

attribute [local instance] indModuleK

/-- KILLER ROW (grading by `e + f + 1`) on the bare `indGrading`: `[a ⊗ n]`, `a ∈ R(μ)_e`,
`n ∈ N_f`, lies in degree `e + f`. -/
theorem mk_mem_indGrading_row : ∀ {I : Type} {G : SimpleGraph I} {k : Type} [CommRing k]
    {ν ν' μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)
    (N : G.GradedKlrPairModule.{0} k ν ν') (e f : ℤ) (a : G.KlrHull k μ.degree) (n : N.carrier),
    a ∈ G.klrGradedPart k μ.degree e → n ∈ N.grading f →
    Submodule.Quotient.mk (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier)
      (a ⊗ₜ[ℤ] n) ∈ ι.indGrading N (e + f) :=
  fun _ _ e f a n ha hn => Submodule.subset_span ⟨e, f, a, n, rfl, ha, hn, rfl⟩

end KLR.GradedInd.Defs.Sanity
