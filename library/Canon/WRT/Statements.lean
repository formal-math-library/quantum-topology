/-
The invariant of Witten, Reshetikhin and Turaev does not change under Kirby moves: statement.
-/
import Canon.WRT.Invariant
import Canon.WRT.LinkSum
import Canon.Kirby.Moves
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Manifold3.HomologySphere
import Canon.Bordism.Basic

/-!
# Kirby moves and the invariant of Witten, Reshetikhin and Turaev

* The sum `I_ζ(L)` of a framed link `L` in the 3-sphere is not zero on the unknots with framing
  `±1`; the number `τ_ζ(L)` does not change under isotopies and Kirby moves, so that it gives an
  invariant `τ_ζ(M)` of closed connected oriented 3-manifolds; on integral homology spheres the
  invariant does not depend on the chosen fourth root of `ζ`.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

/-- Invariance of the invariant of Reshetikhin and Turaev under Kirby moves.

Let `ζ = 1`, which is the case `r = 1`, or let `r ≥ 2` and let `a` be a primitive `4r`-th root of
unity, the chosen fourth root of `ζ = a⁴`.  The relations `WRT.IsLinkSum`, `WRT.IsLinkValue` and
`WRT.IsValue` are written with the variable `A` of the Kauffman bracket, and `a` corresponds to
`A = -a`.

* For `r ≥ 2`, every framed link `L` in the 3-sphere has exactly one sum `I_ζ(L)`, and it lies in
  the ring `ℤ[a, a⁻¹]`.
* For `r ≥ 2`, the sum `I_ζ(U)` of an unknot `U` with framing `1` or `-1` (a framed link obtained
  from the framed link without components by inserting one unknotted component with framing `±1`)
  is not zero.
* Every framed link `L` in the 3-sphere has exactly one value `τ_ζ(L)`, and it lies in the field
  `ℚ(a)`.
* If the framed links `L` and `L'` are joined by a finite sequence of isotopies of framed links
  and Kirby moves (the insertion or the removal of an unknotted component with framing `±1`
  separated from the rest, and the slide of one component over another), then
  `τ_ζ(L) = τ_ζ(L')`.
* Every closed connected oriented 3-manifold `(M, o)` has exactly one value `τ_ζ(M)`; by the
  definition of `WRT.IsValue` its values are the numbers `τ_ζ(L)` of the framed links `L` on which
  surgery gives `(M, o)`, so all these links give the same number.  Two such manifolds that are
  related by an orientation-preserving diffeomorphism have the same value.
* If `M` is an integral homology sphere, then `τ_ζ(M)` depends only on `ζ` and not on its fourth
  root: every primitive `4r`-th root of unity `a'` with `a'⁴ = a⁴` gives the same value as `a`.

Catalogue: qt-prop-kirby-move-invariance-of-the-reshetikhin-turaev-invariant
Convention: manifolds are smooth and orientation-preserving homeomorphism is read as orientation-preserving diffeomorphism; the source's fourth root of `ζ` is `a`, and the notions take the Kauffman bracket variable `A = -a`.
First proved or stated (we believe): Reshetikhin–Turaev (1991), Invariants of 3-manifolds via link polynomials and quantum groups. -/
theorem isLinkValue_eq_of_kirbyEquivalent (r : ℕ) (a : ℂˣ)
    (hr : r = 1 ∨ (2 ≤ r ∧ IsPrimitiveRoot (a : ℂ) (4 * r))) :
    (2 ≤ r →
      (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        (∃! s : ℂ, IsLinkSum r (-a) L s) ∧
          ∀ s : ℂ, IsLinkSum r (-a) L s → s ∈ Subring.closure {(a : ℂ), ((a⁻¹ : ℂˣ) : ℂ)}) ∧
      ∀ (L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
        (U : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        Kirby.IsStabilization L₀ U → ∀ s : ℂ, IsLinkSum r (-a) U s → s ≠ 0) ∧
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        (∃! t : ℂ, IsLinkValue r (-a) L t) ∧
          ∀ t : ℂ, IsLinkValue r (-a) L t → t ∈ Subfield.closure {(a : ℂ)}) ∧
    (∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        Kirby.Equivalent L L' →
          ∀ t t' : ℂ, IsLinkValue r (-a) L t → IsLinkValue r (-a) L' t' → t = t') ∧
    (∀ (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier],
        (∃! t : ℂ, IsValue r (-a) M.carrier M.orientation t) ∧
        (∀ (M' : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M'.carrier],
          M.orientation.Diffeomorphic M'.orientation →
            ∀ t t' : ℂ, IsValue r (-a) M.carrier M.orientation t →
              IsValue r (-a) M'.carrier M'.orientation t' → t = t') ∧
        (Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier →
          ∀ a' : ℂˣ, IsPrimitiveRoot (a' : ℂ) (4 * r) → a' ^ 4 = a ^ 4 →
            ∀ t t' : ℂ, IsValue r (-a) M.carrier M.orientation t →
              IsValue r (-a') M.carrier M.orientation t' → t = t')) :=
  sorry

end WRT
