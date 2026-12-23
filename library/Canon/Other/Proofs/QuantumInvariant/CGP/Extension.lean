import Canon.Other.Proofs.Manifold.PlacedStrand
import Canon.Other.Proofs.QuantumInvariant.CGP.Invariant

/-!
# The invariant of admissible connected triples

A triple with an integral class has in general no computable presentation. When a strand has a
projective colour `P`, a piece of it is replaced by two coupons through which `P` is a direct
summand of `V_α ⊗ W`, for `α` no integer; the new triple has a computable presentation and its
invariant is the value of the invariant on the given one.

## Main definitions

* `Canon.ColouredTriple.IsAdmissible`: admissible triples.
* `Canon.ColouredTriple.IsLocalModification`: the modification at a projective strand.
* `Canon.ColouredTriple.IsExtendedCGPInvariant`: the invariant of admissible connected triples.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- The triple is admissible: it is compatible and on every connected component of the manifold
some strand has a projective colour, or the class takes a value outside `ℤ / 2ℤ` on some closed
curve off the graph.

-/
def IsAdmissible (X : ColouredTriple r) : Prop :=
  X.IsCompatible ∧ ∀ x : X.manifold.carrier,
    (∃ e, Projective (X.graph.strandColour e) ∧ X.graph.curve e 0 ∈ connectedComponent x) ∨
      ∃ γ : C(Circle, ↥X.graph.imageᶜ), (γ 1 : X.manifold.carrier) ∈ connectedComponent x ∧
        ∀ m : ℤ, X.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)

/-- The box of space in which a diagram of two slices with at most two ends on a line is drawn. -/
def modificationBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 3 ∧ x 1 ∈ Icc (-1 : ℝ) 1 ∧ x 2 ∈ Icc (0 : ℝ) 2}

/-- Outside the set `B` the class `ω'` of the complement of `G` agrees with the class of the
triple: the two have one pullback to the part of the complement of the graph of `X` outside `B`,
which also misses `G`. -/
def AgreesOutside (X : ColouredTriple r)
    (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier)
    (ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (B : Set X.manifold.carrier) : Prop :=
  ∃ (j : C(↥(X.graph.image ∪ B)ᶜ, ↥X.graph.imageᶜ)) (j' : C(↥(X.graph.image ∪ B)ᶜ, ↥G.imageᶜ)),
    (∀ p, (j p : X.manifold.carrier) = p) ∧ (∀ p, (j' p : X.manifold.carrier) = p) ∧
      ∀ z, ω' (singularHomologyMap 1 j' z) = X.omega (singularHomologyMap 1 j z)

/-- The graph `G'` with the class `ω'` is a modification of the triple `X` at a projective strand:
`G'` is closed and compatible with `ω'`, and inside a box of a positively oriented copy of space
the graph of `X` is one vertical straight
strand of a projective colour `P`, and there `G'` is a coupon `f : P → V_α ⊗ W` under a coupon
`g : V_α ⊗ W → P` with `g f = id`, for some `α` that is no integer; outside the box the graphs
agree and the classes agree on the complement of both. Compatibility fixes the value of `ω'` on
the meridian of the strand of colour `V_α`: the degree `α + r - 1` of that module modulo `2`.

-/
def IsLocalModification (X : ColouredTriple r)
    (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier)
    (ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop :=
  ∃ (P W : UnrolledWeightModule r) (α : ℂ)
    (f : CouponColour (UnrolledWeightModule r) [(P, true)]
      [(highestWeightModule r α, true), (W, true)])
    (g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
      [(P, true)])
    (φ : EuclideanSpace ℝ (Fin 3) → X.manifold.carrier),
    Projective P ∧ (∀ n : ℤ, α ≠ n) ∧ f ≫ g = 𝟙 _ ∧
    (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧ Function.Injective φ ∧
    IsOrientationPreserving (standardOrientation 3) X.manifold.orientation φ ∧
    (∀ c, Disjoint (X.graph.coupon c '' Icc 0 1) (φ '' modificationBox)) ∧
    X.graph.strandsAlong (𝓡 3) id (φ '' modificationBox) =
      placeStrand φ '' {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])} ∧
    (let Γ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        [(P, true)] [(P, true)] :=
      ⟨[⟨[], .coupon f, []⟩, ⟨[], .coupon g, []⟩], rfl, rfl, rfl⟩
    G.strandsAlong (𝓡 3) id (φ '' modificationBox) = placeStrand φ '' Γ.drawnStrands ∧
      G.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ =
        X.graph.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ ∧
      G.couponsAlong id =
        X.graph.couponsAlong id ∪ (fun q ↦ (q.1, φ ∘ q.2)) '' Γ.drawnCoupons) ∧
    (∃ hG, IsCompatible ⟨X.manifold, G, hG, ω'⟩) ∧
    X.AgreesOutside G ω' (φ '' modificationBox)

/-- `x` is a value `N(M, T, ω)` of the admissible triple with connected manifold: the value from
a computable presentation, or that of a modification at a projective strand.

-/
def IsExtendedCGPInvariant (X : ColouredTriple r) (x : ℂ) : Prop :=
  ConnectedSpace X.manifold.carrier ∧ X.IsAdmissible ∧ (X.IsCGPInvariant x ∨
    ∃ G hG ω', X.IsLocalModification G ω' ∧ IsCGPInvariant ⟨X.manifold, G, hG, ω'⟩ x)

end Canon.ColouredTriple

end
