/-
Classical shadows and puncture invariants of representations of the Kauffman bracket skein
algebra of a surface.
-/
import Canon.Skein.CurveClass
import Canon.FundamentalGroup.FreeLoop
import Canon.CharacterVariety.Character
import Canon.Surface.PeripheralAround
import Canon.Surface.Punctured
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Classical shadows of representations of the skein algebra

A representation `ρ` of the Kauffman bracket skein algebra of an oriented surface `S` at a root of
unity `A` sends the class of a simple closed curve, threaded by a Chebyshev polynomial, to a
scalar operator.  When these scalars are minus the traces of an `SL₂(ℂ)`-character `r` of the
fundamental group of `S` on the curves, `r` is a classical shadow of `ρ`.  Around a puncture the
class of a small loop itself acts by a scalar, the puncture invariant.

Simple closed curves are maps `γ : C(Circle, S)` that are injective, smooth and regular as
functions of the angle, with values in the interior of `S`; the knot over such a curve is the
vertical band `Skein.curveClass`, and the trace of a character on the curve is its value at the
elements of the fundamental group related to `γ` by `FundamentalGroup.RepresentsLoop`.

## Main definitions

* `Skein.IsClassicalShadow o A ρ r`: the character `r` is a classical shadow of `ρ`.
* `Skein.IsPunctureInvariant o A ρ ι v p`: the number `p` is the puncture invariant of `ρ` at the
  puncture `v` of `S`, one of the points removed from the closed surface `Sbar` in which `ι`
  presents `S`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The character `r` of the fundamental group of the connected oriented surface `S` is a
*classical shadow* of the representation `ρ` of the Kauffman bracket skein algebra of `S` with
parameter `A`: `S` is two-dimensional and path-connected and, for every simple closed curve `γ`
of `S`, the Chebyshev polynomial `T_N` evaluated at the
operator `ρ [γ]` is minus the trace of `r` on `γ` times the identity.  Here `[γ]` is the class of
the knot over `γ` with vertical framing, `T_N` is the Chebyshev polynomial of the first kind
normalised by `T_0 = 2`, `T_1 = x`, `T_n = x T_{n-1} - T_{n-2}` (so that
`T_N (2 cos θ) = 2 cos (N θ)`), `N` is the order of `A ^ 2`, and the trace of `r` on `γ` is the
value of `r` at the elements of the fundamental group that `γ` represents.

The relation involves `ρ` and `r` alone, and the hypotheses of the theorems are not part of it.
It is the classical shadow of the sources for `A ^ N = -1`.  For `A ^ N = 1` their shadow is a
character twisted by spin structures, with the relation of
`Skein.TwistedCharacter.IsClassicalShadow`; that one need not come from a character `r`.
When `A ^ 2` is not a root of unity, `N = 0` and `T_0` is the constant `2`.  On the zero space
every character of a connected surface satisfies the relation.  As `S` is path-connected, every
closed curve is represented by elements of the fundamental group, all conjugate, so `r` takes one
value on each curve and the relation constrains every curve.

See more: bonahon-wong-representations-I p.2
See more: takenov-small-surfaces p.1
Convention: `S` is path-connected (else nothing is a shadow), finite type not asked; `N` is the order of `A ^ 2`, so `N = 0`, `T_0 = 2` if `A ^ 2` is no root of unity; a simple closed curve is a smooth regular injective circle in the interior, its knot the vertical band over it, its trace at any representative. -/
def IsClassicalShadow [T2Space S] (o : Manifold.Orientation I S) (A : ℂˣ) {V : Type*}
    [AddCommGroup V]
    [Module ℂ V] (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    {x₀ : S} (r : CharacterVariety.characterSet (FundamentalGroup S x₀)) : Prop :=
  Module.finrank ℝ E = 2 ∧ PathConnectedSpace S ∧ ∀ γ : C(Circle, S), Function.Injective γ →
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) →
    (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
    (∀ z, I.IsInteriorPoint (γ z)) →
    ∀ g : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop g γ →
      Polynomial.aeval (ρ (curveClass o ℂ A (Set.range γ)))
        (Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))) = -(r.1 g) • (1 : Module.End ℂ V)

/-- The complex number `p` is the *puncture invariant* at the puncture `v` of the representation
`ρ` of the Kauffman bracket skein algebra of the surface `S` with parameter `A`.  The map `ι`
presents `S` as a closed surface `Sbar` with finitely many points removed, in the sense of
`Surface.IsPuncturedSurface`; the point `v` of `Sbar` is one of the removed points, the punctures
of `S`; and for every simple closed curve `γ` of `S` that is a small loop going once around `v`,
the operator `ρ [γ]` of the class of the knot over `γ` with vertical framing is `p` times the
identity.  A small loop around `v` is a curve whose image in `Sbar` bounds a closed disc that
contains `v` in its interior and no other puncture.

No number is a puncture invariant when `ι` does not present `S` as a punctured surface, or at a
point `v` that is not a puncture.  On the zero space every number is a puncture invariant at
every puncture.

See more: bonahon-wong-representations-I p.13
See more: takenov-small-surfaces p.2
Convention: there is no puncture invariant unless `ι` presents `S` as a punctured surface (`Surface.IsPuncturedSurface`) and `v` is a puncture; simple closed curves are smooth regular injective maps of the circle to the interior, with vertical bands as knots; small loops around `v` act by `p`. -/
def IsPunctureInvariant [T2Space S] (o : Manifold.Orientation I S) (A : ℂˣ) {V : Type*}
    [AddCommGroup V]
    [Module ℂ V] (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    {Sbar : Type*} [TopologicalSpace Sbar] (ι : S → Sbar) (v : Sbar) (p : ℂ) : Prop :=
  (∃ g s : ℕ, Surface.IsPuncturedSurface ι g s) ∧ v ∉ Set.range ι ∧
    ∀ γ : C(Circle, S), Function.Injective γ →
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) →
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
      (∀ z, I.IsInteriorPoint (γ z)) →
      Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ) →
        ρ (curveClass o ℂ A (Set.range γ)) = p • (1 : Module.End ℂ V)

end Skein
