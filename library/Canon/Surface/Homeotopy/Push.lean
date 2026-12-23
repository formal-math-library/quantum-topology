/-
Point pushing by homeomorphisms: the mapping classes that drag the marked point around a loop.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Surface.Homeotopy

/-!
# Point pushing by homeomorphisms

Let `S` be an oriented manifold and `x` a point of `S`.  A continuous family of homeomorphisms
of `S` that are the identity on the boundary, starting at the identity, drags `x` along a path;
when the path closes up, the last member fixes `x` and has a mapping class in
`Surface.HomeoMod o {x}`.

## Main definition

* `Surface.HomeoMod.IsPush o x γ φ`: the mapping class `φ` is obtained in this way from a loop
  of class `γ`.
-/

open scoped Manifold

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  (o : Manifold.Orientation I S) (x : S)

/-- The mapping class `φ` of `S` with the marked point `x` *is a push along* the class `γ` of
the fundamental group at `x`: some family `F t` of homeomorphisms, continuous in time and point
together, each the identity on the boundary, with `F 0` the identity, moves `x` through a loop
`t ↦ F t x` of class `γ` and ends at a homeomorphism `F 1` of class `φ`.

See more: koberda-santharoubane-quotients-surface-groups-homology p.5
Convention: a relation, in any finite dimension; `x` runs forwards through a loop of class `γ`, and `φ` is the class of the end `F 1`; that each interior class has exactly one push is not part of the definition. -/
def HomeoMod.IsPush (γ : FundamentalGroup S x) (φ : HomeoMod o {x}) : Prop :=
  ∃ F : unitInterval → S ≃ₜ S, Continuous (fun p : unitInterval × S => F p.1 p.2) ∧
    (∀ t, F t ∈ Homeomorph.fixing (I.boundary S)) ∧ F 0 = 1 ∧
    ∃ (h₁ : F 1 ∈ homeoGroup o {x}) (q : Path x x), (∀ t, q t = F t x) ∧
      (QuotientGroup.mk ⟨F 1, h₁⟩ : HomeoMod o {x}) = φ ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = γ

end Surface
