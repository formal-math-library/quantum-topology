/-
The limit of the normalised traces of a banded link in `Σ × S¹`: the proof.
-/
import Canon.SU2Rep.SymplecticVolume.Statements
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.HasRegionIntegrals
import Canon.SU2Rep.SymplecticVolume.Proofs.SurfaceCircle.Assembly
import Canon.SU2Rep.SymplecticVolume.Proofs.SurfaceCircle.Existence

/-!
# The limit of the normalised traces of a banded link in `Σ × S¹`

* `WRT.tendsto_eval_linkTrace_surface_prod_circle_proved`: the proof of the statement.
-/

open scoped Manifold ContDiff
open ConjectureProofs.SymplecticVolume

namespace WRT

/-- The conjecture of Witten for banded links in `Σ × S¹`.

Route: Marché–Santharoubane, Theorems 3.5 and 1.11 at `σ = 1`, put together in
`tendsto_linkTrace_of_regionIntegral`.  The reduction to lifts of multicurves by the Kauffman
relations (Propositions 2.1 and 2.7) is `exists_lift_combination_mk`; the linear form at `A = -1`
given by the representations and its two sheets is `sheetIntegral_prod_neg_trace`; the values of the
lifts as state sums are `exists_liftValues`.  Departures: in place of the skein algebra of the torus
(Frohman, Gelca and Sallenave, Proposition 2.2), its action on the state space of the torus (Lemmas
3.1 and 3.2) and the gluing formula of the TQFT, coloured fibres are put into the regions
(`Canon.exists_colourRule`); in place of pants decompositions, their bases of colourings (Blanchet,
Habegger, Masbaum and Vogel) and counts of lattice points (Proposition 3.3, Lemma 3.4), the state
sums are coloured sums over the graph of the regions of any curve system, with limit by dominated
convergence (`tendsto_graphSum_div`); in place of the action variables of Jeffrey and Weitsman, the
integral of the traces of the curves is the limit of averages near the relations of the regions,
evaluated by characters (`hasRegionIntegrals`), as in Witten's volume formula; the traces are shown
to exist at every level (`exists_isColouredLinkTrace_of_two_le`), and the volume to be positive and
finite (`liouvilleMeasure_univ_pos_and_lt_top`). -/
theorem tendsto_eval_linkTrace_surface_prod_circle_proved
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (φ : M → S × Circle) (hφ : o.IsProduct oS Surface.circleOrientation φ)
    {k : ℕ} {K : Knot.Link (𝓡 3) M k} (TK : Knot.Tube K)
    (s₀ : S)
    [MeasurableSpace (SU2Rep.RepSpace (FundamentalGroup S s₀))]
    [BorelSpace (SU2Rep.RepSpace (FundamentalGroup S s₀))]
    (ι : C(S, M)) (hι : ∀ s, φ (ι s) = (s, 1))
    (γ : Fin k → FundamentalGroup M (ι s₀))
    (hγ : ∀ i, ∃ c : C(Circle, M), (∀ t : ℝ, c (Circle.exp t) = K i t) ∧
      FundamentalGroup.RepresentsLoop (γ i) c) :
    (∀ r : ℕ, 2 ≤ r → ∀ A : (AdjoinRoot (Polynomial.cyclotomic (2 * (2 * r)) ℚ))ˣ,
      (A : AdjoinRoot (Polynomial.cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
      ∃ t, IsLinkTrace A r o TK t) ∧
    (0 < SU2Rep.liouvilleMeasure g (FundamentalGroup S s₀) Set.univ ∧
      SU2Rep.liouvilleMeasure g (FundamentalGroup S s₀) Set.univ < ⊤) ∧
    ∀ tr : (p : ℕ) → AdjoinRoot (Polynomial.cyclotomic (2 * p) ℚ),
      (∀ r : ℕ, 2 ≤ r → ∀ A : (AdjoinRoot (Polynomial.cyclotomic (2 * (2 * r)) ℚ))ˣ,
        (A : AdjoinRoot (Polynomial.cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
        IsLinkTrace A r o TK (tr (2 * r))) →
      ∀ z : ℕ → ℂ,
        (∀ r : ℕ, 2 ≤ r →
          ∀ ev : AdjoinRoot (Polynomial.cyclotomic (2 * (2 * r)) ℚ) →+* ℂ,
            ev (AdjoinRoot.root _) = -Complex.exp (Complex.I * Real.pi / (2 * r)) →
            z r = ev (tr (2 * r))) →
        Filter.Tendsto z Filter.atTop
          (nhds ((1 /
              (2 * (SU2Rep.liouvilleMeasure g (FundamentalGroup S s₀) Set.univ).toReal) *
            SU2Rep.RepSpace.sheetIntegral g (FundamentalGroup.map ι s₀)
              fun y => ∏ i, -SU2Rep.RepSpace.trace (γ i) y : ℝ) : ℂ)) := by
  have := hS.compactSpace
  have : T2Space S := by
    obtain ⟨_, _, -, -, -, -, ⟨h⟩⟩ := hS
    exact h.symm.t2Space
  obtain ⟨a, b, hab⟩ := hS.exists_isStandardGenerators s₀
  refine ⟨fun r hr A hA => exists_isColouredLinkTrace_of_two_le ⟨oS, hS⟩ hφ TK (fun _ => 2) hr A hA,
    (liouvilleMeasure_univ_pos_and_lt_top hab hg).1, fun tr htr z hz => ?_⟩
  exact tendsto_linkTrace_of_regionIntegral hg (hasRegionIntegrals hg)
    ⟨oS, hS⟩ hφ TK s₀ ι hι γ hγ tr htr z hz

end WRT
