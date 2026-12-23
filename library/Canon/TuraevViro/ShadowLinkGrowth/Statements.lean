/-
Statement of the Turaev–Viro volume conjecture for fundamental shadow link complements.
-/
import Canon.Hyperbolic.Volume
import Canon.Manifold3.Exterior
import Canon.Manifold3.ToroidalBoundary
import Canon.TopManifold.Boundary
import Canon.TopManifold.Orientation
import Canon.Topology.Knot.FundamentalShadowLink
import Canon.TuraevViro.Invariant
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Turaev–Viro volume conjecture for fundamental shadow links: statement

A fundamental shadow link `L` with `c` vertices lies in the closed manifold
`FundamentalShadowLink.Space`, a connected sum of `c + 1` copies of `S¹ × S²`.  Its exterior is a
compact 3-manifold with boundary, the space less open tubes around `L`, and the Turaev–Viro
invariant of the exterior at `q = exp (2πi/r)` is the state sum
`TuraevViro.GluedTetrahedra.invariant T r A` over all the colours at `A = exp (πi/r)`.

* `TuraevViro.tendsto_log_invariant_fundamentalShadowLink`: the complement is hyperbolic and
  `(2π/r) log |TV_r|` tends to its volume as `r` runs through the odd numbers.
-/

open scoped Real Topology

open Filter

namespace TuraevViro

/-- **Turaev–Viro volume conjecture for fundamental shadow link complements.** Let `D` be a
fundamental shadow link with `c` vertices, of which there is at least one
(`FundamentalShadowLink.pos`).  The complement of the link has a complete hyperbolic structure of
finite volume, and the link has an exterior, a compact orientable 3-manifold with nonempty toroidal
boundary, which has a partially ideal triangulation.  For every exterior `M` of the link and every
triangulation `T` of it the invariants `TV_r(M, exp (2πi/r))` are not `0` for large odd `r` and
`(2π/r) log |TV_r(M, exp (2πi/r))|` tends to the volume as `r` tends to infinity through the odd
numbers.

Catalogue: qt-thm-w-turaevviro-volume-conjecture-for-fundamental-sha
Convention: an exterior is, up to homeomorphism, what remains of D.Space, the sphere-and-block model of the connected sum of c + 1 copies of S¹ × S², when open tubes around the link are removed; the state sum is in Kauffman–Lins form over all colours at A = exp(πi/r), A² = q.
First proved or stated (we believe): Belletti, Detcherry, Kalfagianni, Yang (2018), Growth of quantum 6j-symbols and applications to the Volume Conjecture (growth); Costantino, Thurston (2008), 3-manifolds efficiently bound 4-manifolds (hyperbolicity and volume). -/
theorem tendsto_log_invariant_fundamentalShadowLink {c : ℕ} (D : FundamentalShadowLink c) :
    Hyperbolic.volume ↥D.linkᶜ < ⊤ ∧
      (∃ (M : Type) (_ : TopologicalSpace M),
        Manifold3.IsExterior D.link M ∧ CompactSpace M ∧ Nonempty (TopManifold.Orientation 3 M) ∧
          Manifold3.HasToroidalBoundary M ∧ (TopManifold.boundary 3 M).Nonempty ∧
          Nonempty (GluedTetrahedra M)) ∧
      ∀ (M : Type) [TopologicalSpace M],
        Manifold3.IsExterior D.link M → ∀ T : GluedTetrahedra M,
          (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
              T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r))
                (Complex.exp_ne_zero _)) ≠ 0) ∧
            Tendsto
              (fun r : ℕ => 2 * π / r * Real.log ‖T.invariant r
                (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))‖)
              (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 (Hyperbolic.volume ↥D.linkᶜ).toReal) := sorry

end TuraevViro
