/-
Deformations of a complete hyperbolic structure that induce hyperbolic structures on the spaces
obtained by generalized Dehn surgery.
-/
import Canon.Hyperbolic.Cusp
import Canon.Manifold3.BoundaryTori
import Canon.Published2.HyperbolicDeformation.Deformation
import Canon.Published2.HyperbolicDeformation.PeripheralPair

/-!
# Hyperbolic structures on generalized Dehn surgeries by deformation

Let `N` be a 3-manifold whose boundary consists of tori, and let its interior have a complete
hyperbolic structure with a cusp at each torus. A deformation makes this structure incomplete. Its
completion is then a hyperbolic structure for the space `N_d` of generalized Dehn surgery, where the
coefficients `d` are those that the deformed structure has at the tori.

## Main definition

* `Published2.HyperbolicDeformation.InducesStructure S T ι m l φ d`: the deformation `φ` of the
  complete structure `S` induces a hyperbolic structure on the space with the generalized Dehn
  surgery coefficients `d`.
-/

open Hyperbolic
open scoped Manifold Topology

namespace Published2.HyperbolicDeformation

/-- Let `S` be a complete hyperbolic structure on `X`, the interior of a 3-manifold `N` whose
boundary consists of the tori `T`, with a cusp at each torus. The deformation `φ` of `S` **induces a
hyperbolic structure** on the space `N_d` with the generalized Dehn surgery coefficients `d` if the
structure at the end of the deformation has the coefficient `d i` at the `i`-th torus, for the
meridian `m i` and the longitude `l i` of this torus. Its metric completion is then said to be a
hyperbolic structure for `N_d`.

The coefficients alone decide this, and `N_d` need not be a manifold. Suppose that `N` is compact
and that every coefficient is `∞` or a pair of coprime integers, so that `N_d` is a Dehn filling of
`N`. Then the completion is `N_d` with a complete hyperbolic structure; this is a theorem and no
part of the definition.

See more: thurston-gt3m-notes p.114 ; thurston-gt3m-notes p.68 ; purcell-hyperbolic-knot-theory p.121
Convention: `N` is the source's compact manifold with boundary, but compactness is not assumed, and at ends of `X` other than the tori nothing is required; `ι` identifies `X` with the interior of `N`; the deformation need not be small; tori with the coefficient `∞` are removed. -/
structure InducesStructure {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] {k : ℕ}
    (T : Manifold3.BoundaryTori N k) (ι : X ≃ₜ (𝓡∂ 3).interior N) (m l : Fin k → S.Γ)
    (φ : unitInterval → DevelopingPair S.universalCovering.homeomorph)
    (d : Fin k → OnePoint (ℝ × ℝ)) : Prop where
  /-- The end of `X` at the `i`-th torus is a cusp: together with a neighbourhood of this cusp the
  torus makes up a neighbourhood of the torus in `N`. -/
  exists_isCuspNeighbourhood (i : Fin k) : ∃ C, S.IsCuspNeighbourhood C ∧
    Set.range (T.torus i) ∪ (fun x => (ι x : N)) '' C ∈ 𝓝ˢ (Set.range (T.torus i))
  /-- The covering transformations `m i` and `l i` are the meridian and the longitude of the `i`-th
  torus. -/
  isPeripheralPair (i : Fin k) :
    IsPeripheralPair S.universalCovering (fun x => (ι x : N)) (T.torus i) (m i) (l i)
  /-- The family `φ` of hyperbolic structures is a deformation of the complete structure. -/
  isDeformation : IsDeformation S.developingPair φ
  /-- The structure at the end of the deformation has the coefficient `d i` at the `i`-th torus. -/
  hasDehnSurgeryCoefficient (i : Fin k) : (φ 1).HasDehnSurgeryCoefficient (m i) (l i) (d i)

end Published2.HyperbolicDeformation
