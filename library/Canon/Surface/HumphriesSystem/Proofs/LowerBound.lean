/-
Proof of Humphries' lower bound on the number of Dehn twists.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Lemmas.Surface.TwistTransvection.Generation
import Canon.Surface.HumphriesSystem.Statements

/-!
# Humphries' bound: proof

On a closed surface of genus `g ≥ 2` twists act on the first cohomology modulo two by
transvections, and a Humphries system with twists exists; so twists about fewer than `2 g + 1`
curves do not generate the mapping class group.
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- **Humphries' bound**, proved.

Route: as in Humphries' proof twists act modulo two as transvections, trivial ones if the curve
separates, `Surface.IsDehnTwist.exists_transvection`, and
`Surface.two_mul_add_one_le_of_isHumphriesSystem` reduces the bound to counting transvections, given
the system of `Surface.ClosedOriented.exists_humphriesSystem`.
Departures: cohomology modulo two replaces homology.  That the classes act as the whole symplectic
group modulo two, which the published proof cites, is not used: the transvections of that one system
are enough.  The count, `LinearMap.BilinForm.finrank_lt_card_of_transvections`, uses an invariant
quadratic refinement in place of Humphries' invariant of the graph of the vectors. -/
theorem two_mul_add_one_le_of_closure_dehnTwists_eq_top_proved (Sg : ClosedOriented S g)
    (hg : 2 ≤ g) {k : ℕ} (c : Fin k → Set S) (T : Fin k → Mod Sg.orientation (∅ : Set S))
    (_hc : ∀ i, IsSimpleClosedCurve (c i) ∧ ¬ IsContractibleCurve (c i))
    (hT : ∀ i, IsDehnTwist Sg.orientation ∅ (c i) (T i))
    (h : Subgroup.closure (Set.range T) = ⊤) : 2 * g + 1 ≤ k := by
  obtain ⟨a, ha, hatw⟩ := Sg.exists_humphriesSystem (by omega)
  exact two_mul_add_one_le_of_isHumphriesSystem Sg hg ha hatw c T hT h

end Surface
