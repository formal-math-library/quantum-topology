/-
The invariant of Witten, Reshetikhin and Turaev does not change under Kirby moves: proof.
-/
import Canon.Bridge.Proofs.Kirby.HandleSlide
import Canon.Bridge.Proofs.WRT.KirbyInvariance
import Canon.WRT.Statements

/-!
# Kirby moves and the invariant of Witten, Reshetikhin and Turaev: proof
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

/-- Invariance of the invariant of Reshetikhin and Turaev under Kirby moves.

Route: the source quotes each step as known.

* A diagram of a framed link of the sphere gives the sum and the value of the corresponding framed
  link of period one at the fourth root `a = -A`, so both exist and are unique
  (`WRT.existsUnique_isLinkSum`, `WRT.existsUnique_isLinkValue`); `ℤ[a, a⁻¹]` and `ℚ(a)` contain
  them by `WRT.IsLinkSum.mem_closure` and `WRT.IsLinkValue.mem_closure`, and the framed unknots
  have sums other than zero by `WRT.IsLinkSum.ne_zero_of_isStabilization`.
* Invariance under Kirby moves: a move in the sphere is a chain of moves of framed links of
  period one (`Kirby.IsMove.isKirbyEquivalent`, `Kirby.Equivalent.isKirbyEquivalent_of_bridge`),
  and these keep the value by `Canon.SpatialFramedLink.IsKirbyEquivalent.hasSameWRTValues`, where
  `Canon.SpatialFramedLink.IsBandSlide.hasSameWRTValues` is the handle slide over the Kirby
  colour.
* The invariant of manifolds: presentations exist by the theorem of Lickorish and Wallace
  (`Canon.lickorish_wallace_proved`), and any two have one value by Kirby's theorem
  (`Canon.ClosedOrientedManifold.IsWRTInvariant.unique`), so `WRT.existsUnique_isValue` and
  `WRT.IsValue.eq_of_areOrientedHomeomorphic`.
* Departure: that on integral homology spheres only `a⁴` matters is derived from the cyclotomic
  expansion of the unified invariant
  (`Canon.ClosedOrientedManifold.exists_cyclotomicExpansion_of_singleValued`), in
  `WRT.IsValue.eq_of_pow_four_eq`. -/
theorem isLinkValue_eq_of_kirbyEquivalent_proved (r : ℕ) (a : ℂˣ)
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
  isLinkValue_eq_of_kirbyEquivalent_of_bridge (fun _ _ h hF hG => h.isKirbyEquivalent hF hG) r a hr

end WRT
