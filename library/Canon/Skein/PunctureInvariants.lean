/-
The collection of puncture invariants of a representation of the Kauffman bracket skein algebra
of a punctured surface.
-/
import Canon.Skein.ClassicalShadow

/-!
# The puncture invariants of a representation of the skein algebra

Let `S` be a surface with punctures, presented by `ι : S → Sbar` as a closed surface `Sbar` with
finitely many points removed, and let `ρ` be a representation of its Kauffman bracket skein
algebra with parameter `A`.  For an irreducible `ρ` of finite dimension at a root of unity, the
class of a small loop around the `k`-th puncture acts by a scalar `p k`, the puncture invariant
of `ρ` at that puncture.  This file names the whole collection: one number for each puncture.

## Main definitions

* `Skein.ArePunctureInvariants o A ρ ι p`: the numbers `p k`, one for each puncture `k` of the
  surface presented by `ι`, are the puncture invariants of the representation `ρ`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The complex numbers `p k`, one for each puncture `k`, are the *puncture invariants* of the
representation `ρ` of the Kauffman bracket skein algebra of the surface `S` with parameter `A`.
The map `ι` presents `S` as a closed surface `Sbar` with finitely many points removed; these
points, the points of `Sbar` outside the image of `ι`, are the punctures of `S` and index the
numbers.  For every puncture `k` the number `p k` is the puncture invariant of `ρ` at `k` in the
sense of `Skein.IsPunctureInvariant`: for every simple closed curve `γ` of `S` that is a small
loop going once around `k`, the operator `ρ [γ]` of the class of the knot over `γ` with vertical
framing is `p k` times the identity.

No family of numbers is the collection of puncture invariants when `ι` does not present `S` as a
punctured surface.  When `S` is closed it has no puncture, and the empty family is the
collection.  On the zero space every family is one.

See more: takenov-small-surfaces p.2
See more: takenov-small-surfaces p.1
See more: takenov-small-surfaces p.2
Convention: the punctured surface is given with an embedding `ι` into a closed surface (`Surface.IsPuncturedSurface`), its punctures are the points outside the image and index the family; any parameter `A` and any representation are allowed, with no family unless `ι` presents a punctured surface and every family on the zero space. -/
def ArePunctureInvariants [T2Space S] (o : Manifold.Orientation I S) (A : ℂˣ) {V : Type*}
    [AddCommGroup V]
    [Module ℂ V] (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    {Sbar : Type*} [TopologicalSpace Sbar] (ι : S → Sbar) (p : ↥(Set.range ι)ᶜ → ℂ) : Prop :=
  (∃ g s : ℕ, Surface.IsPuncturedSurface ι g s) ∧
    ∀ k : ↥(Set.range ι)ᶜ, IsPunctureInvariant o A ρ ι k (p k)

end Skein
