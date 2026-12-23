/-
The map of Roger and Yang to the functions on decorated Teichmüller space.
-/
import Canon.Skein.RogerYang.ClassicalLimit
import Canon.Skein.RogerYang.Simple

/-!
# The map of Roger and Yang

Roger and Yang map the classical limit `C(Σ)` of the skein algebra of arcs and links to the
functions on decorated Teichmüller space.  This file describes their map and its value at a point.

## Main definitions

* `Published2.RogerYang.IsClassicalEvaluation x ev φ`: the homomorphism `φ` is the value at `x`,
  where `ev` is the value of the coefficients.
* `Published2.RogerYang.IsClassicalMap ev Φ`: the homomorphism `Φ` is the map of Roger and Yang.
-/

open Skein.RogerYang Teichmuller
open scoped Manifold ContDiff

namespace Published2.RogerYang

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {ι : S → Sbar}

/-- The homomorphism `φ` from the classical limit `C(Σ)` of the skein algebra of arcs and links to
the complex numbers is the *evaluation at the point `x`* of the map of Roger and Yang from `C(Σ)` to
the functions on decorated Teichmüller space.  By
`FurtherTheory.RogerYang.map_mk_eq_neg_one_pow_mul` it sends every generalized curve `α`, also one
that crosses itself, to `(-1) ^ c(α) λ(α)`, where `c(α)` is the curling number and `λ(α)` is the
product of the lengths of the components.  This is the formula of Roger and Yang.

The value of a puncture is the length of its horocycle at `x`, and the value of a curve without
crossings is the product of the generalized traces of its components at `x`: the lambda length of an
arc, and `2 cosh (l / 2)` for a loop of length `l`, with the sign `-1` for a trivial loop.

See more: roger-yang-skein-algebra-arcs p.16
Convention: the source has complex Laurent polynomials in the punctures as coefficients; here they are any ring with a unit `u v` for every puncture `v`, and `ev` gives their values at `x`.  Links with crossings get their values from the skein relations. -/
def IsClassicalEvaluation {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R]
    {u : ((Set.range ι)ᶜ : Set Sbar) → Rˣ} (x : DecoratedSpace ι) (ev : R →+* ℂ)
    (φ : ClassicalLimit o R u →+* ℂ) : Prop :=
  (∀ r, φ (algebraMap R _ r) = ev r) ∧
  (∀ v, ev (u v) = (x.horocycleLength ⟨v.1, v.2⟩ : ℝ)) ∧
  ∀ (L : Link (Set.range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
    φ (ClassicalLimit.mk o R u L) = classicalValue x c a

/-- The homomorphism `Φ` from the classical limit `C(Σ)` of the skein algebra of arcs and links to
the functions on decorated Teichmüller space is the *map of Roger and Yang*: its value at every
point `x` is the evaluation there.  On a punctured surface of negative Euler characteristic these
are exactly the homomorphisms of their formula: as functions of `x`, every puncture goes to the
length of its horocycle, and every generalized curve `α` in general position to `(-1) ^ c(α) λ(α)`
(theorem `FurtherTheory.RogerYang.isClassicalMap_iff`).  There is such a map for every punctured
surface with a puncture (`Published2.RogerYang.ClassicalEvaluationSanity.exists_isClassicalMap`).
So it sends a puncture to the length of its horocycle, and a curve without crossings to the product
of the generalized traces of its components, as functions of `x`.

See more: roger-yang-skein-algebra-arcs p.16
Convention: the source has complex Laurent polynomials in the punctures as coefficients; here they are any ring with a unit `u v` for every puncture `v`, and `ev` sends them to functions.  That the functions are smooth is part of the theorem of the source. -/
def IsClassicalMap {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R]
    {u : ((Set.range ι)ᶜ : Set Sbar) → Rˣ} (ev : R →+* (DecoratedSpace ι → ℂ))
    (Φ : ClassicalLimit o R u →+* (DecoratedSpace ι → ℂ)) : Prop :=
  ∀ x, IsClassicalEvaluation x ((Pi.evalRingHom _ x).comp ev) ((Pi.evalRingHom _ x).comp Φ)

end Published2.RogerYang
