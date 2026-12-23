/-
The coproduct of the completed algebra of chord diagrams on strands.
-/
import Canon.Lemmas.StatementNotions.CompleteHopf.GradedSquare
import Canon.StrandChord.Coproduct

/-!
# The coproduct of the completed algebra of chord diagrams

The coproduct of the algebra `A` of chord diagrams on strands divides the chords of a diagram
between two diagrams, whose numbers of chords add up to that of the diagram. So it respects degrees,
and can be applied to each term of a formal infinite sum of diagrams. The value is a formal sum with
terms in the spaces `⨁ A_i ⊗ A_j`, where `i + j = d` in degree `d`; such sums form the completed
tensor square `Â ⊗̂ Â`.

## Main definitions

* `Published.ChordDiagram.completedComul R ι`: the coproduct `Â → Â ⊗̂ Â` of the completed algebra of
  chord diagrams on the strands `ι`.
-/

noncomputable section

namespace Published.ChordDiagram

open StatementNotions StrandChord ChordAlgebra Diagram

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

variable {R ι} in
/-- The coproduct of the algebra of chord diagrams respects degrees. -/
theorem comul_mem_tensorFiltration {d : ℕ} {x : ChordAlgebra R ι} (hx : x ∈ degreePart R ι d) :
    comul R ι x ∈ tensorFiltration (degreePart R ι) (degreePart R ι) d := by
  have h : degreePart R ι d ≤
      (tensorFiltration (degreePart R ι) (degreePart R ι) d).comap (comul R ι) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, rfl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, comul, liftLinear_of]
    refine Submodule.sum_mem _ fun C hC => ?_
    have hC' := Finset.mem_powerset.1 hC
    refine tmul_mem_tensorFiltration (i := (ofRaw C).degree) (j := (ofRaw (D.chords \ C)).degree) ?_
      (of_mem_degreePart R ι _) (of_mem_degreePart R ι _)
    rw [degree_ofRaw (D.isValid_chords.subset hC'),
      degree_ofRaw (D.isValid_chords.subset Finset.sdiff_subset), add_comm]
    exact Finset.card_sdiff_add_card_eq_card hC'
  exact h hx

/-- The **coproduct of the completed algebra of chord diagrams** on the strands `ι`, a linear map
`Â → Â ⊗̂ Â`. The coproduct `δ` of the algebra `A` of chord diagrams, which sends a diagram to the sum
over all ways of dividing its chords between two diagrams of the tensor product of the two, is
applied to each term: a formal sum `x₀ + x₁ + x₂ + ⋯`, with `x_d` a combination of diagrams with `d`
chords, goes to `δ x₀ + δ x₁ + δ x₂ + ⋯`. Here `δ x_d` lies in `⨁ A_i ⊗ A_j`, the sum over
`i + j = d`, and the formal sums of such elements form the completed tensor square `Â ⊗̂ Â`.

See more: chmutov-duzhin-kontsevich-integral p.3
See more: le-murakami-ohtsuki p.5
See more: le-murakami-ohtsuki p.6
See more: cdm-vassiliev-book p.478
Convention: diagrams on intervals `ι` without trivalent vertices, so that the components of their dashed graphs are the chords; any commutative ring of coefficients; the tensor square is completed for the total degree. -/
def completedComul : CompletedChordAlgebra R ι →ₗ[R]
    GradedCompletion (tensorFiltration (degreePart R ι) (degreePart R ι)) :=
  GradedCompletion.mapL (comul R ι) fun _ _ hx => comul_mem_tensorFiltration hx

end Published.ChordDiagram
