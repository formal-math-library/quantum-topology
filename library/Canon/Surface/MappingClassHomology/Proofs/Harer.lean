/-
Harer's theorem on the second homology of the mapping class group: proof.
-/
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Surface.MappingClassHomology.Statements
import Canon.Surface.Wajnryb.Proofs.Relations.HomologyRealAction
import Canon.Surface.Wajnryb.Proofs.UniversalTwists

/-!
# Harer's theorem

The second homology of the mapping class group of a closed surface of genus at least four is
infinite cyclic.
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

open Wajnryb in
/-- **Harer's theorem.**

Route: the argument of Korkmaz and Stipsicz, in central extensions instead of Hopf's formula.
Wajnryb's presentation is `Surface.ClosedOriented.twists_universal`.  In every central extension
the lifts of the generators with exact braid and lantern relations commute where the generators do,
Pitsch's step with the lantern (`Surface.Wajnryb.IsNormalLift.pairClass_eq_one`), and satisfy the
hyperelliptic relation (`Surface.Wajnryb.IsNormalLift.commute_hyper`), so the classes of cycles are
the multiples of the chain value (`Surface.Wajnryb.Relations.cycle_mem_zmultiples`).
Departure: for an element of infinite order the source cites a surface bundle with non-zero
signature and the universal coefficient theorem.  Here Meyer's signature cocycle of the action on
the first homology has chain value four (`Surface.Wajnryb.Relations.chainValue_meyer`,
`Surface.Wajnryb.exists_cocycle_chainValue`) and is evaluated on the cycles themselves
(`Surface.Wajnryb.Relations.nonempty_H2_addEquiv_int`).  Diffeomorphisms are compared with
homeomorphisms by `Surface.ClosedOriented.bijective_toHomeoMod`. -/
theorem groupHomology_two_equiv_int_proved (Sg : ClosedOriented S g) (hg : 4 ≤ g) :
    Nonempty (Mod Sg.orientation (∅ : Set S) ≃* HomeoMod Sg.orientation (∅ : Set S)) ∧
    Nonempty (groupHomology (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ) 2 ≃+ ℤ) := by
  have := Sg.isOfType.compactSpace
  refine ⟨⟨MulEquiv.ofBijective _ (Sg.bijective_toHomeoMod (by omega : 1 ≤ g))⟩, ?_⟩
  obtain ⟨c, d, N, T, hc, hN, hT⟩ := Sg.exists_twistConfiguration (by omega : 3 ≤ g)
  have R := (Sg.twists_universal (by omega : 3 ≤ g) hc hN hT).1
  obtain ⟨τ, hτ⟩ := exists_cocycle_chainValue Sg (by omega) hc hN hT R
  exact Sg.nonempty_H2_addEquiv_int_of_chainValue hc hN hT R (RingEquiv.refl ℤ) hg τ
    (by rw [hτ]; decide)

end Surface
