/-
The classification of graded extensions by maps of classifying spaces: proof.
-/
import Canon.Lemmas.FurtherNotions.GradedExtension.IsClassifyingClass
import Canon.Lemmas.TensorCat.Picard.Nerve.Homotopy
import Canon.Lemmas.TensorCat.Picard.Nerve.Kan
import Canon.TensorCat.GradedExtension.Proofs

/-!
# Classification of graded extensions: proof

The nerve of the Brauer–Picard 2-group is a Kan complex, so the homotopy groups of its realisation
are read off its spheres and based maps into the realisation are based simplicial maps up to
based simplicial homotopy; these are the extensions up to equivalence.  The class that classifies an
extension contains the realisation of a based simplicial map built from its components.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory IsCategoricalGroup Simplicial

universe w

/-- **Classification of graded extensions by maps of classifying spaces.**

Route: that of Etingof, Nikshych and Ostrik (2010).  The components of an extension are invertible
(`TensorCat.GradedExtension.isInvertible_component`), and their relative tensor products are
components (`TensorCat.GradedExtension.isRelativeDeligneProduct_tensorBalanced`); conversely the
data of a map glue to an extension (`TensorCat.exists_extension_chart`).  So extensions are based
simplicial maps up to homotopy (`TensorCat.GradedExtension.exists_quot_equiv_basedMaps`) to a Kan
complex (`TensorCat.kanComplex_brauerPicardSSet`), hence based maps of the realisations
(`SSet.exists_quot_equiv_pointedHomotopyClasses`).  Its spheres give the homotopy groups
(`TensorCat.BimodClass.exists_pi_one_equiv` and its companions in degrees two, three and above); the
automorphisms of the bimodule `C` are the invertible objects of the centre
(`TensorCat.BrauerPicardPresentation.exists_isCentreIdentification`).  A homotopy along an edge that
carries `C` comes from a simplicial one (`FurtherNotions.exists_simplicial_homotopy`), which carries the
components along (`FurtherNotions.GradedExtension.IsCharted.of_homotopy`).  Departure: the classical
obstruction theory is not used.
-/
theorem gradedExtension_classification_proved {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (C : FinTensorCat.{w, w, w + 1} k) (hC : IsFusion k C.carrier)
    (G : Type (w + 2)) [Group G] [Finite G] :
    (∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P)
        (_ : IsCategoricalGroup P), Nonempty (BrauerPicardPresentation k C P)) ∧
      (∀ (P : Type (w + 2)) [Category.{w + 2} P] [MonoidalCategory P] [IsCategoricalGroup P]
        (_ : BrauerPicardPresentation k C P),
        Nonempty (HomotopyGroup.Pi 1 (brauerPicardSpace C).right (brauerPicardSpace C).pt ≃*
          Skeleton P)) ∧
      PathConnectedSpace (brauerPicardSpace C).right ∧
      Nonempty (HomotopyGroup.Pi 2 (brauerPicardSpace C).right (brauerPicardSpace C).pt ≃*
          InvertibleClasses (DrinfeldCenter C.carrier)) ∧
      Nonempty (HomotopyGroup.Pi 3 (brauerPicardSpace C).right (brauerPicardSpace C).pt ≃* kˣ) ∧
      (∀ n : ℕ, 4 ≤ n →
        Subsingleton (HomotopyGroup.Pi n (brauerPicardSpace C).right (brauerPicardSpace C).pt)) ∧
      ∃ e : Quot (GradedExtension.IsEquivalent (C := C) (G := G)) ≃
          AlgebraicTopology.PointedHomotopyClasses (AlgebraicTopology.nerveClassifyingSpace G)
            (brauerPicardSpace C),
        ∀ E c, e (Quot.mk _ E) = c ↔ FurtherTheorems.IsClassifyingClass E c := by
  have : Simple (𝟙_ C.carrier) := hC.simple_unit
  have := kanComplex_brauerPicardSSet C
  obtain ⟨P, i, j, h, ⟨S⟩⟩ := exists_brauerPicardPresentation_isCategoricalGroup C
  have : SSet.KanComplex (brauerPicardClass k C).sSet := kanComplex_brauerPicardSSet C
  refine ⟨⟨P, i, j, h, ⟨S⟩⟩, fun Q _ _ _ T => ?_,
    SSet.pathConnectedSpace_toTop (v := brauerPicardVertex C)
      fun x => BimodClass.exists_δ_eq S _ x, ?_,
    BimodClass.nonempty_pi_three_mulEquiv (brauerPicardVertex C),
    fun _ hn => BimodClass.subsingleton_pi_of_four_le (brauerPicardVertex C) hn,
    FurtherNotions.GradedExtension.exists_equiv_isClassifyingClass hC⟩
  · obtain ⟨φ, hφ⟩ := BimodClass.exists_pi_one_equiv (brauerPicardVertex C) T
    exact ⟨(⟨φ, hφ⟩ : Skeleton Q ≃* _).symm⟩
  · obtain ⟨θ, -⟩ := S.exists_isCentreIdentification
    exact (BimodClass.nonempty_pi_two_mulEquiv (brauerPicardVertex C) S).map
      fun e => e.trans θ.symm

end TensorCat

end
