/-
The classification of braided G-crossed extensions: the proof.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyingClass
import Canon.TensorCat.Picard.CrossedExtension.Statements

/-!
# Classification of braided G-crossed extensions: proof

* `TensorCat.braidedGCrossedExtensions_classified_proved`: braided `G`-crossed extensions of a
  braided fusion category correspond to based homotopy classes of based maps from `BG` to the
  classifying space of the Picard 2-group, whose homotopy groups are as stated.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Published5

open scoped Topology

universe w

/-- **The classification of braided `G`-crossed extensions.**

Route: the argument of the literature. The components of an extension are invertible module
categories (`TensorCat.GradedExtension.CentralStructure.isInvertible_componentModule`), and the
tensor product makes them products over `C`
(`TensorCat.GradedExtension.CentralStructure.isRelativeDeligneProduct_balanced`); with the
associator they form a map of simplicial sets from the nerve of `G` to that of the Picard 2-group.
Conversely, the data of such a map are glued to an extension
(`TensorCat.ModuleGluingData.nonempty_model`), and extensions up to equivalence are based simplicial
maps up to based homotopy (`TensorCat.exists_classes_equiv_quot_based`). The nerve of the Picard
2-group is a Kan complex (`Published5.kanComplex_picardNerve`), so these are the based maps of
realisations up to homotopy (`SSet.exists_quot_equiv_pointedHomotopyClasses`); a homotopy along an
edge that carries `C` does not change the extension, and two based maps built from one extension
are homotopic (`TensorCat.exists_equiv_isCrossedClassifyingClass`). The homotopy groups are read
from the spheres of the nerve (`Published5.nonempty_pi_one_picardNerve_mulEquiv`,
`Published5.nonempty_pi_two_picardNerve_mulEquiv`,
`Published5.nonempty_pi_three_picardNerve_mulEquiv`,
`Published5.subsingleton_pi_picardNerve_of_four_le`). Departure: the action of `G` and the crossed
braiding are not read off from the multiplications by the components but rebuilt from the
half-braidings with the trivial component by uniqueness of crossings
(`TensorCat.GradedExtension.CentralStructure.crossed`). -/
theorem braidedGCrossedExtensions_classified_proved {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] (G : Type (w + 2)) [Group G] [Finite G] (C : FinTensorCat.{w, w, w + 1} k)
    [BraidedCategory C.carrier] [IsFusion k C.carrier] :
    (PathConnectedSpace (SSet.toTop.obj (picardNerve C)) ∧
      (letI := PicardClasses.group (k := k) (C := C)
      Nonempty (π_ 1 (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)) ≃*
        PicardClasses k C)) ∧
      Nonempty (π_ 2 (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)) ≃*
        InvertibleClasses C.carrier) ∧
      Nonempty (π_ 3 (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)) ≃*
        kˣ) ∧
      ∀ n, 4 ≤ n →
        Subsingleton
          (π_ n (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)))) ∧
    ∃ e : Quot (BraidedGCrossedExtension.IsEquivalent (k := k) (G := G) (C := C.carrier)) ≃
        AlgebraicTopology.PointedHomotopyClasses (AlgebraicTopology.nerveClassifyingSpace G)
          (SSet.pointedRealization (picardPoint C)),
      ∀ X c, e (Quot.mk _ X) = c ↔ IsCrossedClassifyingClass X c :=
  ⟨⟨pathConnectedSpace_picardNerve C, nonempty_pi_one_picardNerve_mulEquiv C,
      nonempty_pi_two_picardNerve_mulEquiv C, nonempty_pi_three_picardNerve_mulEquiv C,
      fun _ => subsingleton_pi_picardNerve_of_four_le C⟩,
    exists_equiv_isCrossedClassifyingClass⟩

end TensorCat

end
