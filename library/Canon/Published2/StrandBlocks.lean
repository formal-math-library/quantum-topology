import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.StrandChord.Cabling
import Canon.Published2.HorizontalStrandMap

/-!
# R-matrices and associators on blocks of strands

When the strands of a horizontal chord diagram are replaced by blocks of parallel strands, the
diagram goes to the sum of its liftings to the new strands. This operation is
`Published2.HorizontalStrandMap.strandMap`, and `strandMapSeries` for series of diagrams. Here it is
applied to the R-matrix, a series of diagrams on two strands, and to the value of a series in two
variables, such as an associator, on three strands.

## Main definitions

* `Published2.StrandBlocks.blockBraiding k f`: the image of the R-matrix `exp(u / 2)` when its two
  strands are replaced by two blocks of strands.
* `Published2.StrandBlocks.blockAssociator Φ f`: the image of `Φ(u₁₂, u₂₃)` when its three strands
  are replaced by three blocks of strands.
-/

namespace Published2.StrandBlocks

open ChordDiagram GradedCompletion HorizontalStrandMap

variable {n : ℕ}

section

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- Half of the chord between two strands, as an element of the completed algebra of horizontal
chord diagrams. -/
noncomputable def halfChord : GradedCompletion (HorizontalAlgebra.gradedPart k 2) :=
  algebraMap ℚ k 2⁻¹ • ofHomogeneous _ 1
    ⟨HorizontalAlgebra.chord k 0 1 (by decide), HorizontalAlgebra.chord_mem_gradedPart_one _ _ _⟩

/-- Half of the chord has no term of degree `0`. -/
theorem component_zero_halfChord :
    component (HorizontalAlgebra.gradedPart k 2) 0 (halfChord k) = 0 := by
  rw [halfChord, map_smul, component_ofHomogeneous, if_neg (by decide), smul_zero]

/-- The R-matrix `R = exp(u / 2)` for the chord `u` between two strands, as an invertible element of
the completed algebra of horizontal chord diagrams: its inverse is `exp(-u / 2)`. -/
noncomputable def rMatrix : (GradedCompletion (HorizontalAlgebra.gradedPart k 2))ˣ where
  val := exp (halfChord k)
  inv := exp (-halfChord k)
  val_inv := exp_mul_exp_neg (component_zero_halfChord k)
  inv_val := by
    have h := exp_mul_exp_neg (x := -halfChord k)
      (by rw [map_neg, component_zero_halfChord, neg_zero])
    rwa [neg_neg] at h

/-- The **R-matrix of two blocks of strands**: the image of the R-matrix `R = exp(u / 2)`, for the
chord `u` between two strands, when the first strand is replaced by the strands that `f` sends to
`0` and the second one by those that `f` sends to `1`. It is the exponential of half the sum of the
chords between the two blocks, an invertible element of the completed algebra of horizontal chord
diagrams on `n` strands: the series of chord diagrams of a positive crossing of the two blocks as a
whole, without the permutation of the strands.

See more: cdm-vassiliev-book p.311
Convention: the source has two single strands; here any two disjoint blocks of strands, and any commutative ring that contains the rational numbers. -/
noncomputable def blockBraiding (f : Fin n → Option (Fin 2)) :
    (GradedCompletion (HorizontalAlgebra.gradedPart k n))ˣ :=
  Units.map (strandMapSeries k f).toMonoidHom (rMatrix k)

end

/-- The **associator of three blocks of strands** `Φ_{P₀, P₁, P₂}`, for a formal series `Φ` in two
noncommuting variables: the image of the element `Φ(u₁₂, u₂₃)` of the completed algebra of
horizontal chord diagrams on three strands, in which `u₁₂` and `u₂₃` are the chords between
neighbouring strands, under the homomorphism that replaces the strands by three disjoint sets of
strands.  The first strand is replaced by the set `P₀` of the strands that `f` sends to `0`, the
second one by the set `P₁` of those that `f` sends to `1` and the third one by the set `P₂` of those
that `f` sends to `2`.

See more: etingof-kazhdan-quantization-lie-bialgebras p.5
See more: etingof-kazhdan-quantization-lie-bialgebras p.6
See more: cdm-vassiliev-book p.300
Convention: the last source has the associator of Knizhnik and Zamolodchikov and blocks of neighbouring strands that make up all strands; the formula is used for every series `Φ`, over any commutative ring, and for blocks that may leave strands out. -/
noncomputable def blockAssociator {k : Type*} [CommRing k]
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (f : Fin n → Option (Fin 3)) :
    GradedCompletion (HorizontalAlgebra.gradedPart k n) :=
  strandMapSeries k f <| GradedCompletion.map
    (FreeAlgebra.lift k ![HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide),
      HorizontalAlgebra.chord k 1 2 (by decide)])
    (FreeAlgebra.lift_mem_of_mem_gradedPart fun i => by
      fin_cases i <;> exact HorizontalAlgebra.chord_mem_gradedPart_one _ _ _) Φ

end Published2.StrandBlocks
