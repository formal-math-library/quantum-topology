import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.TQFT.NonSemisimple.ClosedValue
import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory

/-!
# Data along which a closed triple splits

A regular level of a function on the manifold of a triple, parametrised by a decorated surface and
crossed by the graph at its points with their colours, signs and framings, cuts the triple into a
state of the surface on the sublevel and a test on the superlevel.

## Main definitions

* `Canon.ColouredTriple.IsSplit`: the hypotheses on the function and the parametrisation;
* `Canon.ColouredTriple.IsSplitState`, `Canon.ColouredTriple.IsSplitTest`: the two halves.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] (X : ColouredTriple r) (S : DecoratedSurface r)
  (f : X.manifold.carrier → ℝ) (e : S.surface.carrier → X.manifold.carrier)

/-- The zero level of `f`, parametrised by `e` as the outgoing boundary of the sublevel, splits
the triple at the decorated surface `S`. -/
structure IsSplit : Prop where
  contMDiff_fun : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f
  contMDiff_param : ContMDiff (𝓡 2) (𝓡 3) ∞ e
  injective_param : Function.Injective e
  injective_differential : ∀ y, Function.Injective (differential (𝓡 2) (𝓡 3) e y)
  range_param : range e = f ⁻¹' {0}
  differential_ne_zero : ∀ y, differential (𝓡 3) 𝓘(ℝ, ℝ) f (e y) ≠ 0
  outward : ∀ y v, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f (e y) v →
    PreservesOrientation
      ((differential (𝓡 2) (𝓡 3) e y).coprod (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
      (prodOrientation (S.surface.orientation.orient y) realOrientation)
      (X.manifold.orientation.orient (e y))
  image_inter : X.graph.image ∩ f ⁻¹' {0} = e '' S.points
  coupon_ne_zero : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, f (X.graph.coupon k q) ≠ 0
  crossing : ∀ i s, ∀ t ∈ X.graph.domain s, X.graph.curve s t = e (S.point i).proj →
    X.graph.strandColour s = S.colour i ∧
      0 < (if S.sign i then (-1 : ℝ) else 1) *
        differential (𝓡 3) 𝓘(ℝ, ℝ) f (e (S.point i).proj) (X.graph.velocity s t) ∧
      ∃ a : ℝ, 0 < a ∧ ((X.graph.band s t).2 : EuclideanSpace ℝ (Fin 3)) =
        a • differential (𝓡 2) (𝓡 3) e (S.point i).proj
          ((if S.sign i then (1 : ℝ) else -1) • (S.point i).2)
  isCompatible : X.IsCompatible
  omega_param : ∀ j : C(S.Punctured, ↥X.graph.imageᶜ),
    (∀ y, (j y : X.manifold.carrier) = e y) → ∀ z, X.omega (singularHomologyMap 1 j z) =
      RelativeCohomologyOne.toHomologyHom S.omega z
  admissible : ∀ x, f x ≤ 0 →
    (∃ s, Projective (X.graph.strandColour s) ∧ ∃ t ∈ X.graph.domain s,
      X.graph.curve s t ∈ connectedComponentIn {p | f p ≤ 0} x) ∨
    ∃ γ : C(Circle, ↥X.graph.imageᶜ),
      (∀ w, (γ w : X.manifold.carrier) ∈ connectedComponentIn {p | f p ≤ 0} x) ∧
        ∀ m : ℤ, X.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)

/-- The classes of the complement of the graph relative to the base points on the level. -/
abbrev LevelClass : Type :=
  RelativeCohomologyOne ↥X.graph.imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' (e '' range S.basePoint))

variable (c : X.LevelClass S e)

/-- The cobordism `W`, read in the manifold by `j`, is the part of the triple in the sublevel of
`f`, as a state of `S` of weight zero with class the restriction of `c`. -/
structure IsSplitState (W : DecoratedCobordism (DecoratedSurface.empty r) S)
    (j : W.Carrier → X.manifold.carrier) : Prop where
  weight_eq : W.weight = 0
  contMDiff : ContMDiff (collarModel 2) (𝓡 3) ∞ j
  injective : Function.Injective j
  isOrientationPreserving :
    IsOrientationPreserving W.bordism.orientation X.manifold.orientation j
  range_eq : range j = {p | f p ≤ 0}
  apply_outFace : ∀ y, j (W.bordism.outFace y) = e y
  image_graph : j '' W.graph.image = X.graph.image ∩ {p | f p ≤ 0}
  couponsAlong_eq :
    W.graph.couponsAlong j = {q ∈ X.graph.couponsAlong id | range q.2 ⊆ {p | f p ≤ 0}}
  strandsAlong_eq :
    W.graph.strandsAlong (𝓡 3) j univ = X.graph.strandsAlong (𝓡 3) id {p | f p ≤ 0}
  map_class : ∀ (k : C(W.Complement, ↥X.graph.imageᶜ))
    (h : MapsTo k (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
    (∀ p, (k p : X.manifold.carrier) = j p.1) → RelativeCohomologyOne.map k h c = W.omega

/-- The cobordism `N`, read in the manifold by `j`, is the part of the triple in the superlevel
of `f`, as a test of `S` of weight zero with class the restriction of `c`. -/
structure IsSplitTest (N : DecoratedCobordism S (DecoratedSurface.empty r))
    (j : N.Carrier → X.manifold.carrier) : Prop where
  weight_eq : N.weight = 0
  contMDiff : ContMDiff (collarModel 2) (𝓡 3) ∞ j
  injective : Function.Injective j
  isOrientationPreserving :
    IsOrientationPreserving N.bordism.orientation X.manifold.orientation j
  range_eq : range j = {p | 0 ≤ f p}
  apply_inFace : ∀ y, j (N.bordism.inFace y) = e y
  image_graph : j '' N.graph.image = X.graph.image ∩ {p | 0 ≤ f p}
  couponsAlong_eq :
    N.graph.couponsAlong j = {q ∈ X.graph.couponsAlong id | range q.2 ⊆ {p | 0 ≤ f p}}
  strandsAlong_eq :
    N.graph.strandsAlong (𝓡 3) j univ = X.graph.strandsAlong (𝓡 3) id {p | 0 ≤ f p}
  map_class : ∀ (k : C(N.Complement, ↥X.graph.imageᶜ))
    (h : MapsTo k (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
    (∀ p, (k p : X.manifold.carrier) = j p.1) → RelativeCohomologyOne.map k h c = N.omega

end Canon.ColouredTriple

end
