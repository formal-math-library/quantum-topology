/-
The semiclassical limits of classical and quantum 6j-symbols.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic
import Canon.Geometry.Tetrahedron
import Canon.TuraevViro.HalfIntegerAdmissible
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The semiclassical limits of 6j-symbols

* The Ponzano–Regge formula for the classical symbols, proved by Roberts.
* The formula of Taylor and Woodward for the quantum symbols.
-/

noncomputable section

open Filter Real Tetrahedron
open scoped Topology Asymptotics

namespace QuantumGroup

/-- **Ponzano–Regge formula** (Roberts).  For an admissible 6-tuple `a` of positive half-integers
and a Euclidean tetrahedron `p` of positive volume `V` with these edge lengths, every multiple
`k a`, `k ≥ 1`, is admissible, the tetrahedron `k p` has edge lengths `k a`, volume `k³ V` and the
same exterior angles `θ`, and the Wigner symbol of `k a` is
`(12 π k³ V)^{-1/2} cos (∑ (k aᵢ + 1/2) θᵢ + π/4) + o(k^{-3/2})`.

First proved or stated (we believe): Roberts (1999), Classical 6j-symbols and the tetrahedron.
See more: roberts-classical-6j-symbols p.2
Catalogue: qt-thm-w-ponzanoregge-asymptotic-formula-for-classical-su -/
theorem wignerSixJ_ponzanoRegge {a : Fin 6 → ℚ} (ha : IsAdmissibleSpinTuple a)
    (hpos : ∀ i, 0 < a i) {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hlen : ∀ e, dist (p (edgeEnds e).1) (p (edgeEnds e).2) = (a e : ℝ))
    (hvol : 0 < euclideanVolume p) :
    (∀ k : ℕ, 0 < k → IsAdmissibleSpinTuple (fun i => k * a i) ∧
      (∀ e, dist ((k : ℝ) • p (edgeEnds e).1) ((k : ℝ) • p (edgeEnds e).2) = k * (a e : ℝ)) ∧
      euclideanVolume (fun i => (k : ℝ) • p i) = (k : ℝ) ^ 3 * euclideanVolume p ∧
      ∀ e, euclideanExteriorAngle (fun i => (k : ℝ) • p i) e = euclideanExteriorAngle p e) ∧
    (fun k : ℕ => wignerSixJ (fun i => k * a i) -
        cos (∑ i, ((k : ℝ) * (a i : ℝ) + 1 / 2) * euclideanExteriorAngle p i + π / 4) /
          √(12 * π * (k : ℝ) ^ 3 * euclideanVolume p))
      =o[atTop] fun k : ℕ => (k : ℝ) ^ (-3 / 2 : ℝ) := by
  sorry

/-- **Taylor–Woodward formula**.  Edge lengths in `(0, π)` are those of a non-degenerate
spherical tetrahedron, unique up to an isometry of `S³`, exactly when their Gram matrix `G` is
positive definite.  For `a ∈ (0, 1/2)⁶` with `G(2πa)` positive definite and `r`-admissible
6-tuples `j⁽ʳ⁾` with `j⁽ʳ⁾ / r → a`, the matrix `G(l⁽ʳ⁾)`, `l⁽ʳ⁾ = 2π (j⁽ʳ⁾ + 1/2) / r`, is
positive definite for large `r`, and for the tetrahedra with the edge lengths `l⁽ʳ⁾`
`r^{3/2} |{j⁽ʳ⁾}_r - 2π r^{-3/2} (det G)^{-1/4} cos Φ_r| → 0`, with
`Φ_r = ∑ (j⁽ʳ⁾ᵢ + 1/2) θᵢ + (r/π) V + π/4`.

First proved or stated (we believe): Taylor, Woodward (2005), 6j symbols for U_q(sl_2) and non-Euclidean tetrahedra.
See more: costantino-6j-hyperbolic-volume p.8
Catalogue: qt-thm-w-taylorwoodward-asymptotics-of-quantum-6j-symbols -/
theorem unitarySixJ_taylorWoodward :
    (∀ l : Fin 6 → ℝ, (∀ i, l i ∈ Set.Ioo 0 π) →
      ((∃ p, IsSphericalWith p l) ↔ (edgeGram l).PosDef) ∧
      ∀ p p', IsSphericalWith p l → IsSphericalWith p' l →
        ∃ Φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
          ∀ i, Φ (p i) = p' i) ∧
    ∀ (a : Fin 6 → ℝ) (j : ℕ → Fin 6 → ℚ), (∀ i, a i ∈ Set.Ioo 0 (1 / 2)) →
      (edgeGram fun i => 2 * π * a i).PosDef →
      (∀ r, 3 ≤ r → TuraevViro.HalfInteger.IsAdmissibleSixTuple r
        (j r 0) (j r 1) (j r 2) (j r 3) (j r 4) (j r 5)) →
      (∀ i, Tendsto (fun r : ℕ => (j r i : ℝ) / r) atTop (𝓝 (a i))) →
      (∀ᶠ r : ℕ in atTop, (edgeGram fun i => 2 * π * ((j r i : ℝ) + 1 / 2) / r).PosDef) ∧
      ∀ p : ℕ → Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (∀ᶠ r : ℕ in atTop,
          IsSphericalWith (p r) (fun i => 2 * π * ((j r i : ℝ) + 1 / 2) / r)) →
        Tendsto (fun r : ℕ => (r : ℝ) ^ (3 / 2 : ℝ) * |unitarySixJ r (j r) -
            2 * π * (r : ℝ) ^ (-3 / 2 : ℝ) *
              (edgeGram fun i => 2 * π * ((j r i : ℝ) + 1 / 2) / r).det ^ (-1 / 4 : ℝ) *
              cos (∑ i, ((j r i : ℝ) + 1 / 2) * sphericalExteriorAngle (p r) i +
                (r : ℝ) / π * sphericalVolume (p r) + π / 4)|)
          atTop (𝓝 0) := by
  sorry

end QuantumGroup
