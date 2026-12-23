/-
The non-degeneracy criterion for equivariantizations.
-/
import Canon.TensorCat.Gauging.EquivariantBraiding
import Canon.TensorCat.Gauging.TrivialComponent
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Subcategory
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# When an equivariantization is non-degenerate

For a braided `G`-crossed fusion category over an algebraically closed field of characteristic
zero, the equivariantization is non-degenerate exactly when the grading is faithful and the
trivial component is non-degenerate, non-degenerate meaning that the transparent objects are
the multiples of the unit object.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v u

/-- **Non-degeneracy of an equivariantization.** Let `k` be algebraically closed of
characteristic zero, `G` finite and `S` a braided `G`-crossed structure on a fusion category `C`
over `k`. The component of degree `1` is a fusion subcategory, `C^G` is a fusion category with a
braiding induced by `S`, and, for the induced braiding, `C^G` has trivial Müger centre if and
only if every component of the grading is non-zero and the component of degree `1`, with its
braiding, has trivial Müger centre.

Catalogue: qt-thm-w-non-degeneracy-criterion-for-the-equivariantizat
First proved or stated (we believe): Drinfeld, Gelaki, Nikshych, Ostrik (2010), On braided fusion categories I. -/
theorem equivariantization_hasTrivialMugerCenter_iff (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (G : Type w') [Group G] [Finite G] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] (S : BraidedGCrossed k G C) :
    IsFusionSubcategory k (S.grading.component 1) ∧
    IsFusion k (Equivariant S.action) ∧
    (∃ b : BraidedCategory (Equivariant S.action), S.IsEquivariantBraiding b) ∧
    ∀ b : BraidedCategory (Equivariant S.action), S.IsEquivariantBraiding b →
      ((letI := b; HasTrivialMugerCenter (Equivariant S.action)) ↔
        S.grading.IsFaithful ∧
          (letI := S.trivialComponentBraided
           HasTrivialMugerCenter (S.grading.component 1).FullSubcategory)) :=
  sorry

end TensorCat
