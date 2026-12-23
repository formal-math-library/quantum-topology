import Canon.MatrixFactorization.Complex
import Canon.Published2.FactorizationSum.Projection

/-!
# Tests for the projections of a direct sum

The projections and the inclusions make the direct sum a biproduct.
-/

namespace Published2.FactorizationSum

open CategoryTheory MatrixFactorization GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {J : Type} (F : J → GradedFactorization ι n w)

/-- The projection reads off one entry. -/
theorem projection_apply (j : J) (x : Π₀ j, (F j).carrier) : (projection F j).1 x = x j :=
  rfl

/-- Including a summand and projecting onto it changes nothing. -/
theorem directSumι_projection [DecidableEq J] (j : J) :
    directSumι F j ≫ projection F j = 𝟙 (F j) :=
  Subtype.ext (LinearMap.ext fun _ => DFinsupp.single_eq_same)

/-- A summand projects to zero in every other summand. -/
theorem directSumι_projection_of_ne [DecidableEq J] {i j : J} (h : i ≠ j) :
    directSumι F i ≫ projection F j = 0 :=
  Subtype.ext (LinearMap.ext fun _ => DFinsupp.single_eq_of_ne h.symm)

/-- A homomorphism into a direct sum is determined by its components. -/
theorem hom_ext_projection {M : GradedFactorization ι n w} {f g : M ⟶ directSum F}
    (h : ∀ j, f ≫ projection F j = g ≫ projection F j) : f = g :=
  Subtype.ext (LinearMap.ext fun x => DFinsupp.ext fun j =>
    LinearMap.congr_fun (congrArg Subtype.val (h j)) x)

/-- The projections split a finite direct sum. -/
theorem sum_projection_directSumι [DecidableEq J] [Fintype J] :
    ∑ j, projection F j ≫ directSumι F j = 𝟙 (directSum F) := by
  refine hom_ext_projection F fun i => ?_
  rw [Preadditive.sum_comp, Finset.sum_eq_single i, Category.assoc, directSumι_projection,
    Category.comp_id, Category.id_comp]
  · intro j _ hj
    rw [Category.assoc, directSumι_projection_of_ne F hj, Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

end Published2.FactorizationSum
