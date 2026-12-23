import Canon.RelativeModular.UnrolledSl2.Statements
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.QuantumGroup.UnrolledPairing
import Canon.Lemmas.QuantumGroup.UnrolledDecomposition
import Canon.Lemmas.QuantumGroup.UnrolledRepresentatives
import Canon.Lemmas.RelativeModular.UnrolledTrace

/-!
# Proof that the weight modules of the unrolled quantum group of `sl(2)` are relative modular

The thirteen conditions of relative modularity are checked one by one for the category of weight
modules of `U_q^H sl(2)` at `q = exp (π i / r)`, graded by `ℂ / 2ℤ`, with the modules `σ ^ k`.
Each condition is a lemma of the files imported here.  The last one is
`QuantumGroup.UnrolledSl2.WeightModuleB.exists_trace_typicalModule`: the trace is the trace on the
projective modules that the ambidextrous module `V_0` generates, with value `d(α)` on the typical
module `V_α`; the representatives of the simple modules of a non-integral degree `g` are the
modules `V_(α + 2 i)` for `i < r'`, with `α` a fixed parameter of degree `g`; and the two Kirby
colour identities hold with `ζ = r² r'`.
-/

namespace QuantumGroup

namespace UnrolledSl2

open CategoryTheory MonoidalCategory

open WeightModuleB

/-- The weight modules of the unrolled quantum group of `sl(2)` at `q = exp (π i / r)`, for
`r ≥ 2` not divisible by `4`, form a relative modular category with respect to the grading by
`ℂ / 2ℤ`, the classes of the integers and the modules `σ ^ k`.

Route: the verification of Costantino, Geer and Patureau-Mirand, Subsection 6.3 of their paper on
surgery invariants from non-semisimple categories, condition by condition. The classes of modules
with weights in a class `g` form a grading (`WeightModuleB.isGrading_hasDegree`, and
`WeightModuleB.exists_decomposition` for the sum of homogeneous parts), and the image of `ℤ` is
symmetric and not covered by finitely many translates
(`WeightModuleB.isSmallSymmetric_range_intCast`). The source cites Geer, Patureau-Mirand and Turaev
for the ambidextrous pair of the typical modules with the function `d`: here
`WeightModuleB.isAmbidextrous_typicalModule` with
`ModifiedTrace.exists_isRightTrace_rightIdealOf` gives the trace, and
`WeightModuleB.exists_isRightTrace_isProjective` its ideal, the projective modules
(`WeightModuleB.projective_typicalModule`), and its values `d(α)`, which are not zero
(`CGP.ModifiedDim.ne_zero`). The source's Lemma 7.1, semisimplicity in non-integral degree, is
`WeightModuleB.generic_semisimple`. The one-dimensional modules form a free realisation of `ℤ`:
their tensor products (`WeightModuleB.nonempty_monoidal_sigmaModule`), their degree
(`WeightModuleB.hasDegree_sigmaModule`) and the source's Equation (36) in the forms
`WeightModuleB.sigmaModule_free` and `WeightModuleB.representatives`, which also gives the finite
set of representatives of the simple modules of a non-integral degree. This set is not empty, as the
typical module with the parameter of the degree lies in it
(`WeightModuleB.hasDegree_typicalModule_degreeParameter` and
`WeightModuleB.isSimple_typicalModule`). The source's Equation (37) for the braiding with these
modules is `WeightModuleB.exists_pairing`. Departures: the twist is shown to be a ribbon structure
(`WeightModuleB.isRibbon_of_ribbonSum`) and the unit to have scalar endomorphisms
(`WeightModuleB.isSimple_tensorUnit`), which the source takes from the ribbon category of its
Section 6.1; the free realisation is by the modules of the statement, on which `H` acts by `2 k r'`
and not by `2 r k`: their twist is trivial because `4` does not divide `r`
(`WeightModuleB.hom_app_sigmaModule_of_ribbonSum`), and the simple modules of a non-integral degree
have the `r'` representatives `V_(α + 2 i)`, `i < r'`; the source's Conditions (7) and (8), that the
scalars of a Kirby colour around a strand and the open Hopf links do not vanish, are replaced, as in
the statement, by the identities with the constant `ζ`, proved with `ζ = r² r'` by computing a
circle coloured by a typical module around a weight vector
(`WeightModuleB.sum_modifiedDim_smul_encircle` and
`WeightModuleB.sum_modifiedDim_smul_encircle_eq_zero`, assembled in
`WeightModuleB.exists_trace_typicalModule`). -/
theorem isRelativeModular_weightModule_proved (r : ℕ) [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    RelativeModular.IsDeRenziRelativeModular ℂ (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (sigmaModule r) where
  small := isSmallSymmetric_range_intCast
  grading := isGrading_hasDegree
  ribbon := isRibbon_of_ribbonSum _ fun V v => (ribbonOperatorEquiv V).apply_symm_apply v
  unit_simple := isSimple_tensorUnit
  exists_decomposition := fun V => exists_decomposition V
  monoidal := nonempty_monoidal_sigmaModule
  sigma_mem := hasDegree_sigmaModule
  sigma_twist := hom_app_sigmaModule_of_ribbonSum (twist r)
    (fun V v => (ribbonOperatorEquiv V).apply_symm_apply v) h4
  sigma_free := fun _ ht V hV => sigmaModule_free ht V hV
  exists_pairing := exists_pairing
  generic_semisimple := fun _ hg => generic_semisimple hg
  exists_generic_isSimple := by
    obtain ⟨g, hg⟩ : ∃ g, g ∉ Set.range
        fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
      by_contra! h
      exact isSmallSymmetric_range_intCast.2 {0} (by simp [Set.eq_univ_of_forall h])
    exact ⟨g, hg, _, hasDegree_typicalModule_degreeParameter g 0, isSimple_typicalModule _⟩
  exists_trace := exists_trace_typicalModule hr

end UnrolledSl2

end QuantumGroup
