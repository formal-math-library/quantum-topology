/-
Statements on the SO(3) Reshetikhin–Turaev invariant at odd levels.
-/
import Canon.WRT.SO3
import Canon.Kirby.Surgery
import Canon.Diagram.Presents
import Canon.LinkPoly.ColoredJonesRatio

/-!
# The surgery formula for the SO(3) Reshetikhin–Turaev invariant of a surgery on a knot
-/

open scoped Manifold ContDiff

open Complex

namespace WRT

/-- **Surgery formula for the Reshetikhin–Turaev invariant** (Chen–Yang, formula (4.1)).  Let the
oriented manifold `(M, oM)` be the result of surgery on a knot `K` in the 3-sphere with the
integer framing `p`, and let `r ≥ 3` be odd.  Then the SO(3) Reshetikhin–Turaev invariant of `M`
at `q = exp(2π i / r)` has the value
`(2/r) exp(-sign(p) (-3/r - (r+1)/4) π i) ∑_{n=0}^{r-2} sin²(2(n+1)π/r) (-exp(π i/r))^(p(n²+2n))
J_{n+1}(K; exp(4π i/r))`, where `J_{n+1}` is the coloured Jones polynomial of `K` that is `1` on
the unknot.  This polynomial is read off any diagram `(P, op)` of `K`, as a rational function of
the variable `A` of the Kauffman bracket.

Catalogue: qt-thm-surgery-formula-for-the-reshetikhin-turaev-invariant
Convention: the variable `t` of `J_{n+1}` is `A⁴`, as in Remark 4.1 of the source, so the value at `t = exp(4π i/r)` is the value at `A = exp(π i/r)`; `sign(0) = 0`; `M` is any oriented manifold that is the result of the surgery in the sense of `Kirby.IsSurgery`.
First proved or stated (we believe): Reshetikhin, Turaev (1991), Invariants of 3-manifolds via link polynomials and quantum groups [original construction]; Kirby, Melvin (1991), The 3-manifold invariants of Witten and Reshetikhin-Turaev for sl(2, C) [SO(3) version]; Blanchet, Habegger, Masbaum, Vogel (1992), Three-manifold invariants derived from the Kauffman bracket [extension to odd r]. -/
theorem isSO3Value_surgery_knot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (p : ℤ)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M]
    (oM : Manifold.Orientation IM M) (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM)
    (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (P : Diagram.PD) (op : P.Orientation) (hP : P.IsDiagramOfSphere op K) :
    IsSO3Value r M oM
      (2 / r * cexp (-(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * Real.pi * I) *
        ∑ n ∈ Finset.range (r - 1), (Real.sin (2 * (n + 1) * Real.pi / r) : ℂ) ^ 2 *
          (-cexp (Real.pi * I / r)) ^ (p * ((n : ℤ) ^ 2 + 2 * n)) *
          RatFunc.eval (algebraMap ℚ ℂ) (cexp (Real.pi * I / r))
            (LinkPoly.coloredJonesRatio P op (n + 1))) := sorry

end WRT
