/-
Point pushes: the mapping classes obtained by dragging a marked point around a loop.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Surface.MappingClassGroup

/-!
# Point pushes

Let `S` be an oriented smooth manifold and `x₀` a point of `S`.  An isotopy of `S` that starts
at the identity drags the point `x₀` along a path; when the path is a loop, the end of the
isotopy is a diffeomorphism fixing `x₀`.  Its mapping class in `Surface.Mod o {x₀}`, the mapping
class group of `S` with the marked point `x₀`, is a point push along the homotopy class of the
loop.

## Main definition

* `Surface.Mod.IsPointPush o x₀ γ φ`: the mapping class `φ` of `S` with marked point `x₀` is
  the class of the end of a smooth isotopy of `S` from the identity along which `x₀` runs
  through a loop of class `γ`.

On a finite-dimensional Hausdorff manifold, with or without boundary, every class of the
fundamental group at an interior point has exactly one point push, and at a boundary point only
the trivial class has one.  On a manifold without boundary the resulting map is
`Surface.Mod.pointPush`, defined in `Canon.Surface.PointPush.Map`.
-/

open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (x₀ : S)

/-- The mapping class `φ` of `S` with the marked point `x₀` *is a point push along* the class
`γ` of the fundamental group of `S` at `x₀`: there is a smooth isotopy `F` of `S`, through
orientation-preserving diffeomorphisms fixing the boundary and starting at the identity, whose
end `F 1` fixes `x₀` and has mapping class `φ`, and along which the point `x₀` runs through a
loop `t ↦ F t x₀` of class `γ`.

See more: koberda-santharoubane-quotients-surface-groups-homology p.9
See more: koberda-santharoubane-quotients-surface-groups-homology p.5
Convention: stated as a relation, for manifolds of any dimension; the isotopy starts at the identity, the point runs forwards through a loop of class `γ`, and `φ` is the class of the end `F 1`; so `φ⁻¹` is reached from the identity by an isotopy moving the point through the reversed loop `t ↦ γ (1 - t)`. -/
def Mod.IsPointPush (γ : FundamentalGroup S x₀) (φ : Mod o {x₀}) : Prop :=
  ∃ F : ℝ → S ≃ₜ S, (∀ t, F t ∈ diffeoGroup o ∅) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => F p.1 p.2) ∧
    F 0 = 1 ∧
    ∃ (h₁ : F 1 ∈ diffeoGroup o {x₀}) (q : Path x₀ x₀), (∀ t : unitInterval, q t = F t x₀) ∧
      (QuotientGroup.mk ⟨F 1, h₁⟩ : Mod o {x₀}) = φ ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = γ

end Surface
