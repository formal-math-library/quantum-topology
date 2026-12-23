/-
Statements of the growth theorems of Detcherry and Kalfagianni for the Turaev–Viro invariants.
-/
import Canon.Hyperbolic.IdealTetrahedron
import Canon.Knot.BorromeanLink
import Canon.Knot.CompactComplement
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.DehnFilling
import Canon.Manifold3.ToroidalBoundary
import Canon.TopManifold.OrientationPreserving
import Canon.TopManifold.SimplicialVolume
import Canon.TuraevViro.GrowthRate
import Canon.TuraevViro.InvariantSO3

/-!
# Turaev–Viro invariants and the Gromov norm: statements

The invariant `TV_r(M)` at `q = e^{2πi/r}`, `r` odd, is the state sum
`TuraevViro.GluedTetrahedra.invariantOdd` on an ordinary, ideal or partially ideal triangulation
of `M`; the statements hold for every triangulation, and so include its invariance.  The theorem
on Dehn filling is also stated for the state sum `TuraevViro.GluedTetrahedra.invariantSO3`, which
lacks a power of `2`.

* `TuraevViro.exists_upperGrowthRate_le_mul_simplicialVolume`: the upper growth rate is bounded
  by a universal multiple of the Gromov norm.
* `TuraevViro.norm_invariantOdd_le_of_isDehnFilling`: Dehn filling does not increase `|TV_r|`.
* `TuraevViro.two_mul_v3_le_lowerGrowthRate`: exponential growth for the link exteriors inside
  the exteriors of the figure-eight knot and of the Borromean rings.
-/

open scoped Manifold
open Filter

namespace TuraevViro

/-- **The Gromov norm bounds the growth of the Turaev–Viro invariants.**  There is a constant
`C > 0` such that for every compact oriented 3-manifold `M` whose boundary is empty or a disjoint
union of tori, `LTV(M) ≤ C ‖M‖`.  Here `LTV(M)` is the upper limit over the odd `r` of
`(2π/r) log |TV_r(M)|`, an extended real number with `log 0 = -∞`, and `‖M‖` is the simplicial
volume, relative to the boundary when that is not empty.

Catalogue: qt-thm-w-gromov-norm-bounds-the-growth-of-turaevviro-inva
Convention: M is a topological manifold with boundary, with k ≥ 0 boundary tori and an orientation of its interior; LTV is read on an arbitrary triangulation of M.
First proved or stated (we believe): Detcherry, Kalfagianni (2020), Gromov norm and Turaev-Viro invariants of 3-manifolds. -/
theorem exists_upperGrowthRate_le_mul_simplicialVolume :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanHalfSpace 3) M] (k : ℕ) (_ : Manifold3.BoundaryTori M k)
        (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
        (T : GluedTetrahedra M),
        T.upperGrowthRate ≤ ((C * TopManifold.simplicialVolume μ : ℝ) : EReal) := sorry

/-- **The Turaev–Viro invariants do not increase under Dehn filling.**  Let `M'` be a compact
oriented 3-manifold whose boundary is a non-empty disjoint union of tori and let `M` be obtained
from `M'` by Dehn filling some of these tori.  Then `|TV_r(M)| ≤ |TV_r(M')|` for every odd
`r ≥ 3`, at `q = e^{2πi/r}`; both numbers are non-negative reals.

The first part takes for `TV_r` the SO(3) state sum `invariantSO3` at `q = A²`, the squared norm of
the Reshetikhin–Turaev vector.  The second part takes the source's displayed formula
`invariantOdd`, which is this state sum times `2^(b₂ - b₀)`.

Catalogue: qt-thm-w-turaevviro-invariants-do-not-increase-under-dehn
Convention: the source's displayed formula has a factor 2^(b₂ - b₀) that the squared norm lacks, and the claim is made for both numbers; M' is a topological manifold with boundary and an orientation of its interior; any finite family of its boundary tori may be filled, along any slopes; the invariants are read on arbitrary triangulations.
First proved or stated (we believe): Detcherry, Kalfagianni (2020), Gromov norm and Turaev-Viro invariants of 3-manifolds. -/
theorem norm_invariantOdd_le_of_isDehnFilling (M' : TopManifold.OrientedManifold.{0} 3)
    [CompactSpace M'.carrier] (hne : (TopManifold.boundary 3 M'.carrier).Nonempty)
    (htori : Manifold3.HasToroidalBoundary M'.carrier) {ι : Type} [Finite ι]
    (tori : ι → Set M'.carrier) (slope : ι → Circle → M'.carrier) {M : Type} [TopologicalSpace M]
    (hM : Manifold3.IsDehnFilling M'.carrier tori slope M) (T' : GluedTetrahedra M'.carrier)
    (T : GluedTetrahedra M) (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    (∀ A : ℂˣ, (A : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / r) →
      ((T.invariantSO3 r A).im = 0 ∧ 0 ≤ (T.invariantSO3 r A).re) ∧
        ((T'.invariantSO3 r A).im = 0 ∧ 0 ≤ (T'.invariantSO3 r A).re) ∧
          ‖T.invariantSO3 r A‖ ≤ ‖T'.invariantSO3 r A‖) ∧
    ((T.invariantOdd r).im = 0 ∧ 0 ≤ (T.invariantOdd r).re) ∧
      ((T'.invariantOdd r).im = 0 ∧ 0 ≤ (T'.invariantOdd r).re) ∧
        ‖T.invariantOdd r‖ ≤ ‖T'.invariantOdd r‖ := sorry

/-- **Exponential growth for link exteriors in the exteriors of the figure-eight knot and of the
Borromean rings.**  Let a link `J` of the 3-sphere contain the figure-eight knot or the Borromean
rings as a sublink: `J` is that knot or those rings together with any link `L`, possibly empty,
in their exterior.  Then every exterior `X = M ∖ L` of `J` has `lTV(X) ≥ 2 v₃`, so its invariants
grow exponentially in the odd `r`.  In particular infinitely many such exteriors, no two
homeomorphic, have positive lower and upper growth rate, both for the knot and for the rings.

Catalogue: qt-thm-w-exponential-growth-of-turaevviro-invariants-for
Convention: links are smooth links in S³, the unit sphere of ℝ⁴; the knot and the rings are taken up to isotopy, relabelling and reversal of components; M ∖ L is a compact complement of J, the sphere without an open tube around J; lTV is read on an arbitrary triangulation.
First proved or stated (we believe): Detcherry, Kalfagianni (2020), Gromov norm and Turaev-Viro invariants of 3-manifolds. -/
theorem two_mul_v3_le_lowerGrowthRate :
    (∀ (n : ℕ) (J : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ((∃ f : Fin 1 ↪ Fin n, (J.sublink f).UnorientedEquivalent Knot.figureEight.toSphere) ∨
        ∃ f : Fin 3 ↪ Fin n, (J.sublink f).IsBorromeanRings) →
      ∀ X, J.IsCompactComplement X → ∀ T : GluedTetrahedra ↥X,
        ((2 * Hyperbolic.v3 : ℝ) : EReal) ≤ T.lowerGrowthRate ∧
          ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
            Real.exp (B * r) ≤ ‖T.invariantOdd r‖) ∧
    (∃ (n : ℕ → ℕ)
      (J : ∀ i, Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n i))
      (X : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (∀ i, (J i).IsCompactComplement (X i) ∧
        (∃ f : Fin 1 ↪ Fin (n i),
          ((J i).sublink f).UnorientedEquivalent Knot.figureEight.toSphere) ∧
        ∃ T : GluedTetrahedra ↥(X i), 0 < T.lowerGrowthRate ∧ 0 < T.upperGrowthRate) ∧
      Pairwise fun i j => IsEmpty (↥(X i) ≃ₜ ↥(X j))) ∧
    (∃ (n : ℕ → ℕ)
      (J : ∀ i, Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n i))
      (X : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (∀ i, (J i).IsCompactComplement (X i) ∧
        (∃ f : Fin 3 ↪ Fin (n i), ((J i).sublink f).IsBorromeanRings) ∧
        ∃ T : GluedTetrahedra ↥(X i), 0 < T.lowerGrowthRate ∧ 0 < T.upperGrowthRate) ∧
      Pairwise fun i j => IsEmpty (↥(X i) ≃ₜ ↥(X j))) := sorry

end TuraevViro
