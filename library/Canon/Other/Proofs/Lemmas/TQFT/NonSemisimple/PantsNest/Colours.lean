import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Bands

/-!
# The colours of the strands of nested pants

A graph whose picture in space is that of a nesting has strands coloured by nonzero modules and
coupons where the nesting has them.

## Main results

* `Canon.RoundPants.nontrivial_strandColour`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.RoundPants

open Skein (RibbonPicture SpacePicture)
open DecoratedSurface (gradingColour)

variable (σ : Bool) (k l p : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- The colour of a band is a nonzero module. -/
theorem nontrivial_bandColour (q : NestBand) : Nontrivial (bandColour σ k l p r q).obj := by
  have h1 : Nontrivial (UnrolledWeightModule.highestWeightModule r 0).obj :=
    inferInstanceAs (Nontrivial (Fin r → ℂ))
  have h2 : ∀ j : ℤ, Nontrivial ((UnrolledWeightModule.periodicity r).obj ⟨j⟩).obj :=
    fun _ ↦ inferInstanceAs (Nontrivial ℂ)
  have hc : ∀ K L i, Nontrivial (colour K L r i).obj := fun K L i ↦ by
    fin_cases i
    exacts [h1, h1, h1, h2 _, h2 _, h2 _]
  rcases q with ⟨_ | _, j⟩ | m
  · exact hc _ _ _
  · exact hc _ _ _
  · show Nontrivial (gradingColour r (shellDegree σ k p) m).obj
    fin_cases m
    exacts [h1, h2 _, h1]

variable {σ k l p r}

/-- The strands of a graph with the picture of a nesting are coloured by nonzero modules. -/
theorem nontrivial_strandColour {M : Type*} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M}
    {ι : M → EuclideanSpace ℝ (Fin 3)}
    (h : ((RibbonPicture.ofGraph G).map ι : SpacePicture _ _) = nestPicture σ k l p r)
    (e : G.Strand) : Nontrivial (G.strandColour e).obj := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ G.domain e := by
    rcases e with i | i
    exacts [⟨0, mem_univ _⟩, ⟨0, left_mem_Icc.2 zero_le_one⟩]
  obtain ⟨q, -, u, -, a, -, hq⟩ := (mem_ribbons_nestPicture σ k l p r).1
    ((congrArg RibbonPicture.ribbons h).subset ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, rfl⟩)
  rw [show G.strandColour e = bandColour σ k l p r q from (Prod.ext_iff.1 (Prod.ext_iff.1 hq).2).2]
  exact nontrivial_bandColour σ k l p r q

end Canon.RoundPants

end
