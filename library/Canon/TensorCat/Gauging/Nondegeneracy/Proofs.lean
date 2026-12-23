/-
Proof of the non-degeneracy criterion for equivariantizations.
-/
import Canon.TensorCat.Gauging.Nondegeneracy.Statements
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.Criterion
import Canon.Lemmas.TensorCat.Gauging.EquivariantBraiding
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.SubcategoryGrading

/-!
# When an equivariantization is non-degenerate: proof
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v u

/-- The non-degeneracy criterion for the equivariantization of a braided `G`-crossed fusion
category.

Route: the proof of Proposition 4.56 of Drinfeld–Gelaki–Nikshych–Ostrik. Part (i), the centralizer
of `Rep(G)` lies in the part of degree `1`:
`TensorCat.BraidedGCrossed.component_one_of_centralize_isUnitSum`, with `Rep(G)` taken as the
equivariant sums of unit objects; departure: the other inclusion, the first clause of (i) and
Proposition 4.30 are not used. Part (iv): `TensorCat.BraidedGCrossed.centralize_cosetObject`;
departure: only the functions on the cosets of the subgroup of occurring degrees are shown
transparent. For Corollary 3.11: `TensorCat.centralizer_centralizer_of_hasTrivialMugerCenter`, the
double centralizer theorem in a category with trivial Müger centre; departure: part (iii) is
replaced by its non-degenerate case, read on the induced objects of the transparent objects of the
trivial component (`TensorCat.BraidedGCrossed.isUnitSum_of_hasTrivialMugerCenter`), and the
converse is direct (`TensorCat.BraidedGCrossed.hasTrivialMugerCenter_of_isFaithful`). That `C^G` is
fusion: `TensorCat.Equivariant.isFusion`; the induced braiding:
`TensorCat.BraidedGCrossed.equivariantBraidedCategory`. -/
theorem equivariantization_hasTrivialMugerCenter_iff_proved (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (G : Type w') [Group G] [Finite G] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] (S : BraidedGCrossed k G C) :
    IsFusionSubcategory k (S.grading.component 1) ∧
    IsFusion k (Equivariant S.action) ∧
    (∃ b : BraidedCategory (Equivariant S.action), S.IsEquivariantBraiding b) ∧
    ∀ b : BraidedCategory (Equivariant S.action), S.IsEquivariantBraiding b →
      ((letI := b; HasTrivialMugerCenter (Equivariant S.action)) ↔
        S.grading.IsFaithful ∧
          (letI := S.trivialComponentBraided
           HasTrivialMugerCenter (S.grading.component 1).FullSubcategory)) := by
  refine ⟨IsThickMonoidal.isFusionSubcategory k _, Equivariant.isFusion k S.action,
    ⟨S.equivariantBraidedCategory, fun X Y g W hW j =>
      S.whiskerRight_comp_equivariantBraiding X Y hW j⟩, fun b hb => ?_⟩
  let := b
  let := S.trivialComponentBraided
  exact S.hasTrivialMugerCenter_equivariant_iff hb fun _ _ => rfl

end TensorCat
