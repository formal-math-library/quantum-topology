import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Saddle
import Canon.Other.Proofs.LinkHomology.BarNatan.TautologicalFunctor
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The formal Khovanov bracket

The cube of resolutions of a link diagram, read as a complex over formal direct sums of smoothings:
in degree `r` stand the states with `r + n₋` crossings smoothed to `1`, and the differential is
the matrix of the signed saddles.
-/

namespace Canon.BarNatan

open CategoryTheory

universe u

variable (k : Type u) [CommRing k] (D : LinkDiagram)

/-- The formal direct sum of the smoothings of the states in height `r`, the number of
`1`-smoothed crossings less the number of negative crossings.

-/
noncomputable def bracketObj (r : ℤ) : Mat_ (DottedCob k 0) where
  ι := {B : Finset (Fin D.numCrossings) // (B.card : ℤ) - D.numNegative = r}
  X B := ⟨D.stateSmoothing B.1⟩

/-- The differential of the formal bracket: the matrix of the signed saddles. -/
noncomputable def bracketHom (r : ℤ) : bracketObj k D r ⟶ bracketObj k D (r + 1) :=
  fun B B' => D.formalDifferentialEntry B.1 B'.1 k

/-- The differential of the formal bracket of a planar diagram squares to zero. -/
lemma bracketHom_comp (hD : D.IsPlanar) (r : ℤ) :
    bracketHom k D r ≫ bracketHom k D (r + 1) = 0 := by
  refine Mat_.hom_ext _ _ fun i j => ?_
  refine (Mat_.comp_apply _ _ i j).trans ?_
  refine Eq.trans ?_ (hD.sum_formalDifferentialEntry_comp (j := i.1.card + 1) i.1 j.1 rfl)
  have hi := i.2
  refine Finset.sum_bij (fun B' _ => B'.1) ?_ ?_ ?_ ?_
  · intro B' _
    have := B'.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro B' hB'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB'
    exact ⟨⟨B', by omega⟩, Finset.mem_univ _, rfl⟩
  · exact fun _ _ => rfl

/-- The formal Khovanov bracket of a planar link diagram: the complex of formal direct sums of
smoothings in `Cob³•/l` whose differential is the signed sum of saddles.



-/
noncomputable def formalBracket (hD : D.IsPlanar) : CochainComplex (Mat_ (DottedCob k 0)) ℤ :=
  CochainComplex.of (bracketObj k D) (bracketHom k D) (bracketHom_comp k D hD)

end Canon.BarNatan
