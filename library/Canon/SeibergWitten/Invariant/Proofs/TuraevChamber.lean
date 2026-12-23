/-
Proofs: the Seiberg-Witten invariants in a chamber are coefficients of expansions of the torsion.
-/
import Canon.SeibergWitten.Invariant.Statements
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.TuraevInstance

/-!
# Turaev's theorem for first Betti number one

Filling equations with classes of either sign at the generator give both chambers, so the
invariant in a chamber is the coefficient of an expansion of the torsion.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology

namespace SeibergWitten

/-- **Turaev, (12.1.b).**

Route: the cited proof rests on Turaev's earlier papers, read in the form given in Appendix 3.  For the
identification of vector fields with Euler structures,
`SmoothEulerStructure.exists_torsor_halfSpace`; for the torsions in the subring of expansions
(Turaev, Torsion invariants, Section 4.2),
`SmoothEulerStructure.exists_expansionSubalgebra_eq_maximalAbelianTorsion`; for the independence of
the count in a chamber of the metric and the perturbation (Meng and Taubes),
`TorsionSide.isChamberInvariant_iff_eq_of_count`; for the comparison of the invariant with the
torsion, `MengTaubes.turaev_of_data`: the manifold is surgery on a link with a surgery formula for
the torsion, `TorsionSide.exists_surgery_data`, the series of a link exterior is its Conway
function, `TorsionSide.BraidExteriors.exists_parallelSeries_conway`, and the excision formula of
Appendix 3 is the filling equation over the structures, `MengTaubes.exists_surgery_fillings`,
for the counts of `MengTaubes.exists_braidSystem`.  The two chambers have the filling equations of
classes of either sign at `t`, with one translate and one sign.
Departures: axioms for torsion functions are not used.  The monopoles are counted on pieces with
torus ends, `TorsionSide.Comparison.monopoleCounts`.  The second equality is not drawn from the
duality of the torsion of Appendix 3 but from the symmetry of the chamber invariants under charge
conjugation, `IsChamberInvariant.conjugate`. -/
theorem isChamberInvariant_iff_eq_tExpansion_maximalAbelianTorsion_proved
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hb : bettiNumber 1 M = 1)
    (w : HomologyOrientation M)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ht : AddSubgroup.zmultiples (QuotientAddGroup.mk t :
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) = ⊤) :
    ∃ ε : ℤˣ, ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ (a b : GroupRing.expansionSubalgebra (Multiplicative
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) (n : ℤ),
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔ q = a) ∧
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e.conj w q ↔ q = b) ∧
        (∀ m : ℤ, IsChamberInvariant o e t m ↔ m = n) ∧
        GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 = (ε : ℤ) * n ∧
        GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 =
          GroupRing.tExpansion (Multiplicative.ofAdd t) b 1 := by
  obtain ⟨ε, hε⟩ := (MengTaubes.turaev_of_data M o hb.ge w).2 hb
  exact ⟨ε, hε t ht⟩

end SeibergWitten
