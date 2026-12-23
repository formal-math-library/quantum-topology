/-
The parity shift on the homotopy category of complexes of factorizations of any rank.
-/
import Canon.MatrixFactorization.Functors
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# The shift `⟨1⟩` of complexes of factorizations

The shift of graded factorizations passes to their homotopy category, and term by term to the
homotopy category of complexes over it, where the complexes of tangle diagrams live.

## Main definitions

* `StandardForms.KhovanovRozansky.parityShift`: the functor `⟨1⟩` on `K(hmfAll)`.
-/

open CategoryTheory MatrixFactorization

namespace StandardForms.KhovanovRozansky

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- Shifting the parities of homotopic homomorphisms gives homotopic homomorphisms. -/
theorem homotopic_shiftFunctor_map {M N : GradedFactorization ι n w} {f g : M ⟶ N}
    (h : GradedFactorization.Homotopic f g) :
    GradedFactorization.Homotopic ((MatrixFactorization.shiftFunctor ι n w).map f)
      ((MatrixFactorization.shiftFunctor ι n w).map g) := by
  obtain ⟨h, hh, e⟩ := h
  refine ⟨-h, hh.neg.parity_add_one, ?_⟩
  show f.1 - g.1 = (-h) ∘ₗ (-M.d) + (-N.d) ∘ₗ (-h)
  rw [e]
  simp

/-- The shift `⟨1⟩` on the homotopy category of all graded factorizations. -/
noncomputable def hmfAllShift (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) :
    hmfAll ι n w ⥤ hmfAll ι n w :=
  CategoryTheory.Quotient.lift _ (MatrixFactorization.shiftFunctor ι n w ⋙ toHmfAll ι n w)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_shiftFunctor_map h)

instance : (hmfAllShift ι n w).Additive where
  map_add {M N f g} := by
    obtain ⟨f, rfl⟩ := (toHmfAll ι n w).map_surjective f
    obtain ⟨g, rfl⟩ := (toHmfAll ι n w).map_surjective g
    exact ((MatrixFactorization.shiftFunctor ι n w ⋙ toHmfAll ι n w).map_add :)

/-- The shift functor `⟨1⟩` of the homotopy category of complexes over the homotopy category of
graded factorizations of `w`: it applies the shift `M ↦ M⟨1⟩`, which exchanges the two parities
and negates the differential, to every term, differential and chain map.

See more: khovanov-rozansky-matrix-factorizations-i p.81
See more: khovanov-rozansky-matrix-factorizations-i p.45
Convention: as for `MatrixFactorization.hmfAll`, the factorizations have any rank and cohomology and the complexes need not be bounded; on the category `K_w` of bounded complexes with finite-dimensional cohomology it is `MatrixFactorization.complexCategory.parityShift`. -/
noncomputable def parityShift (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) :
    _root_.HomotopyCategory (hmfAll ι n w) (ComplexShape.up ℤ) ⥤
      _root_.HomotopyCategory (hmfAll ι n w) (ComplexShape.up ℤ) :=
  (hmfAllShift ι n w).mapHomotopyCategory (ComplexShape.up ℤ)

end StandardForms.KhovanovRozansky
