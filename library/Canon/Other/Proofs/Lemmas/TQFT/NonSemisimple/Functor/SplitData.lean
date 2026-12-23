import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory

/-!
# Data along which a decorated cobordism splits

A regular level of a function on a decorated cobordism that separates its incoming from its
outgoing surface, parametrised by a decorated surface and crossed by the graph at its points with
their colours, signs and framings, cuts the cobordism into one to the surface and one from it.

## Main definitions

* `Canon.DecoratedCobordism.IsSplit`: the hypotheses on the function and the parametrisation.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} (C : DecoratedCobordism S T)
  (F : DecoratedSurface r) (f : C.Carrier → ℝ) (e : F.surface.carrier → C.Carrier)

/-- The zero level of `f`, parametrised by `e` as the outgoing boundary of the sublevel, splits
the cobordism at the decorated surface `F`. -/
structure IsSplit : Prop where
  contMDiff_fun : ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ f
  contMDiff_param : ContMDiff (𝓡 2) (collarModel 2) ∞ e
  injective_param : Function.Injective e
  injective_differential : ∀ y, Function.Injective (differential (𝓡 2) (collarModel 2) e y)
  range_param : range e = f ⁻¹' {0}
  differential_ne_zero : ∀ y, differential (collarModel 2) 𝓘(ℝ, ℝ) f (e y) ≠ 0
  outward : ∀ y v, 0 < differential (collarModel 2) 𝓘(ℝ, ℝ) f (e y) v →
    PreservesOrientation
      ((differential (𝓡 2) (collarModel 2) e y).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
      (prodOrientation (F.surface.orientation.orient y) realOrientation)
      (C.bordism.orientation.orient (e y))
  inFace_neg : ∀ x, f (C.bordism.inFace x) < 0
  outFace_pos : ∀ z, 0 < f (C.bordism.outFace z)
  image_inter : C.graph.image ∩ f ⁻¹' {0} = e '' F.points
  coupon_ne_zero : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, f (C.graph.coupon k q) ≠ 0
  crossing : ∀ i s, ∀ t ∈ C.graph.domain s, C.graph.curve s t = e (F.point i).proj →
    C.graph.strandColour s = F.colour i ∧
      0 < (if F.sign i then (-1 : ℝ) else 1) *
        differential (collarModel 2) 𝓘(ℝ, ℝ) f (e (F.point i).proj) (C.graph.velocity s t) ∧
      ∃ a : ℝ, 0 < a ∧
        ((C.graph.band s t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          a • differential (𝓡 2) (collarModel 2) e (F.point i).proj
            ((if F.sign i then (1 : ℝ) else -1) • (F.point i).2)
  omega_param : ∀ j : C(F.Punctured, C.Complement), (∀ y, (j y : C.Carrier) = e y) → ∀ z,
    RelativeCohomologyOne.toHomologyHom C.omega (singularHomologyMap 1 j z) =
      RelativeCohomologyOne.toHomologyHom F.omega z
  admissible : ∀ x, f x ≤ 0 →
    Disjoint (connectedComponentIn {p | f p ≤ 0} x) C.bordism.inBoundary →
    (∃ s, Projective (C.graph.strandColour s) ∧ ∃ t ∈ C.graph.domain s,
      C.graph.curve s t ∈ connectedComponentIn {p | f p ≤ 0} x) ∨
    ∃ γ : C(Circle, C.Complement),
      (∀ w, (γ w : C.Carrier) ∈ connectedComponentIn {p | f p ≤ 0} x) ∧
        ∀ m : ℤ, RelativeCohomologyOne.toHomologyHom C.omega (loopHomologyClass γ) ≠
          QuotientAddGroup.mk (m : ℂ)

/-- The classes of the complement of the graph relative to the base points on the boundary and on
the level. -/
abbrev LevelClass : Type :=
  RelativeCohomologyOne C.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' (C.basePoints ∪ e '' range F.basePoint))

end Canon.DecoratedCobordism

end
