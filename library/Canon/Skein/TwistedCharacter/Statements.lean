/-
The classical shadow theorem of Bonahon and Wong for representations of the Kauffman bracket
skein algebra, in the case where the shadow is a twisted character.
-/
import Canon.Skein.TwistedCharacter
import Canon.Surface.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The classical shadow of a representation of the skein algebra: twisted characters

Let `A` be a complex number such that `A ^ 2` is a primitive `N`-th root of unity with `N` odd,
and `A ^ N = 1`.  An irreducible finite-dimensional representation of the Kauffman bracket skein
algebra of an oriented surface of finite type then has exactly one classical shadow in the
twisted character variety of the surface: threading a simple closed curve by the Chebyshev
polynomial `T_N` gives a scalar operator, minus the trace of the twisted character on the curve.

A surface of finite type is a space of type `(g, 0, p)` in the sense of `Surface.IsOfType`, with a
smooth structure and an orientation.  The twisted characters are those of
`Skein.TwistedCharacter`, and the classical shadow relation is
`Skein.TwistedCharacter.IsClassicalShadow`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The classical shadow theorem of Bonahon and Wong, case `A ^ N = 1`.  Let `S` be a connected
oriented surface of finite type, `N` an odd number, and `A` a nonzero complex number such that `A ^ 2` is a
primitive `N`-th root of unity and `A ^ N = 1`.  Every irreducible representation `ρ` of the
Kauffman bracket skein algebra of `S` on a finite-dimensional complex vector space `V` has
exactly one classical shadow among the twisted characters of `S`: exactly one twisted character
`r` such that, for every simple closed curve `γ` of `S`, with `[γ]` the class of the knot over
`γ` with vertical framing, the operator `T_N (ρ [γ]) = ρ (T_N [γ])` is minus the trace of `r` on
`γ` times the identity of `V`.

Catalogue: qt-thm-classical-shadow-of-an-irreducible-skein-algebra-representat-2
First proved or stated (we believe): Bonahon, Wong (2016), Representations of the Kauffman bracket skein algebra I: Invariants and miraculous cancellations. -/
theorem existsUnique_twistedCharacter_isClassicalShadow [T2Space S] [ConnectedSpace S]
    (o : Manifold.Orientation I S)
    {g p : ℕ} (hS : Surface.IsOfType S g 0 p) (v₀ : Manifold.PuncturedTangentBundle I S)
    (A : ℂˣ) {N : ℕ} (hN : Odd N) (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N)
    (hAN : (A : ℂ) ^ N = 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible
      (ρ : SkeinModule (thickenedOrientation o) ℂ A →* Module.End ℂ V)) :
    ∃! r : TwistedCharacter I S v₀, TwistedCharacter.IsClassicalShadow o A ρ r :=
  sorry

end Skein
