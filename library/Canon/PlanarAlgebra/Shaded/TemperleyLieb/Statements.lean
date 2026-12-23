/-
Statement on the Temperley–Lieb planar algebras of index at least four.
-/
import Canon.PlanarAlgebra.Shaded.TemperleyLieb
import Canon.PlanarAlgebra.Shaded.Dual
import Canon.PlanarAlgebra.Shaded.PrincipalGraph
import Canon.PlanarAlgebra.Shaded.TraceForm
import Canon.PrincipalGraph.Dynkin
import Canon.TemperleyLieb.JonesWenzl
import Canon.TemperleyLieb.MarkovTrace

/-!
# Statement: the Temperley–Lieb–Jones standard invariants
-/

namespace ShadedPlanar

open TemperleyLiebB

/-- **The Temperley–Lieb–Jones standard invariant at every index `μ ≥ 4`.** Put `δ = √μ`. The
form `(x, y) ↦ tr (y* x)` of the Temperley–Lieb planar algebra `TL(δ)` is positive definite on
the space of every colour, `TL(δ)` and its dual are subfactor planar algebras with loop parameter
`δ`, so of index `δ ^ 2 = μ`, and the principal graph of each, pointed at the class of the empty
diagram, is the one-sided infinite path pointed at its end: the principal graph and the dual
principal graph are both `A∞`. Moreover every Jones–Wenzl idempotent of the Temperley–Lieb
algebra on `n ≥ 1` strands at `δ` is non-zero and has positive trace.

Catalogue: qt-thm-w-temperleyliebjones-standard-invariant-of-type-a
First proved or stated (we believe): Jones (1983), Index for subfactors [trace and positivity]; Wenzl (1987), On sequences of projections [recursion for the projections]; Popa (1993), Markov traces on universal Jones algebras and subfactors of finite index [subfactor realisation, outside this statement]. -/
theorem temperleyLieb_isSubfactor_principalGraph_AInfty (μ : ℝ) (hμ : 4 ≤ μ) :
    Real.sqrt μ ^ 2 = μ ∧
    (∀ (s : Bool) (n : ℕ) (x : Diagram 0 (2 * n) →₀ ℂ), x ≠ 0 →
      ∃ r : ℝ, 0 < r ∧
        (temperleyLieb (Real.sqrt μ)).traceForm (s := s) (n := n) x x = (r : ℂ)) ∧
    (∃ h : IsSubfactor (temperleyLieb (Real.sqrt μ)) (Real.sqrt μ),
      PointedGraph.Isomorphic
        ⟨(Operations.principalGraph h).1.adj, (Operations.principalGraph h).1.adj_comm,
          (Operations.principalGraph h).2⟩ PointedGraph.dynkinAInfty) ∧
    (∃ h : IsSubfactor (temperleyLieb (Real.sqrt μ)).dual (Real.sqrt μ),
      PointedGraph.Isomorphic
        ⟨(Operations.principalGraph h).1.adj, (Operations.principalGraph h).1.adj_comm,
          (Operations.principalGraph h).2⟩ PointedGraph.dynkinAInfty) ∧
    ∀ n : ℕ, 1 ≤ n →
      jonesWenzl ℂ (Real.sqrt μ : ℂ) n ≠ 0 ∧
        ∃ r : ℝ, 0 < r ∧
          markovTrace ℂ (Real.sqrt μ : ℂ) n (jonesWenzl ℂ (Real.sqrt μ : ℂ) n) = (r : ℂ) :=
  sorry

end ShadedPlanar
