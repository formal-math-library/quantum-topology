/-
The point-pushing map from the fundamental group of a manifold to the mapping class group of
the manifold with a marked point.
-/
import Canon.Surface.PointPush
import Canon.Lemmas.Surface.PointPush.Relation

/-!
# The point-pushing map

Let `S` be a finite-dimensional Hausdorff smooth manifold, with or without boundary, with an
orientation `o`, and let `x₀` be an interior point of `S`.  A class `γ` of the fundamental group
of `S` at `x₀` is realised by diffeomorphisms of `S` fixing `x₀`: the ends of the smooth
isotopies of `S` that start at the identity and drag `x₀` around a loop of class `γ`.  Such a
diffeomorphism exists (`Surface.exists_isPushAlong`), and any two of them are isotopic through
diffeomorphisms fixing `x₀`, so that they have one mapping class in the mapping class group of
`S` with the marked point `x₀`.  This gives the point-pushing map of the Birman exact sequence.

## Main definitions

* `Surface.IsPushAlong o x₀ γ f`: the diffeomorphism `f` fixing `x₀` is the end of a smooth
  isotopy of `S` from the identity along which `x₀` runs through a loop of class `γ`.
* `Surface.Mod.pointPush o x₀ hx₀ γ`: the point push of the class `γ` of the fundamental group
  at the interior point `x₀`, the mapping class of such a diffeomorphism.

The relation `Surface.Mod.IsPointPush o x₀ γ φ` of `Canon.Surface.PointPush` holds exactly when
`φ` is the mapping class of a diffeomorphism `f` with `Surface.IsPushAlong o x₀ γ f`, and at an
interior point exactly when `φ` is `Surface.Mod.pointPush o x₀ hx₀ γ`.
-/

open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (x₀ : S)

/-- The diffeomorphism `f` of `S` fixing `x₀` *pushes `x₀` along* the class `γ` of the
fundamental group of `S` at `x₀`: there is a smooth isotopy `F` of `S`, through
orientation-preserving diffeomorphisms that fix the boundary and may move `x₀`, which starts at
the identity and ends at `f`, and along which the point `x₀` runs through a loop `t ↦ F t x₀` of
class `γ`. -/
def IsPushAlong (γ : FundamentalGroup S x₀) (f : diffeoGroup o {x₀}) : Prop :=
  ∃ F : ℝ → S ≃ₜ S, (∀ t, F t ∈ diffeoGroup o ∅) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => F p.1 p.2) ∧
    F 0 = 1 ∧ F 1 = f ∧
    ∃ q : Path x₀ x₀, (∀ t : unitInterval, q t = F t x₀) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = γ

variable {x₀} in
/-- At an interior point every class of the fundamental group is pushed along by some
diffeomorphism: the loop can be moved off the boundary, and the marked point can then be dragged
around it by an isotopy of the manifold. -/
theorem exists_isPushAlong (hx₀ : I.IsInteriorPoint x₀) (γ : FundamentalGroup S x₀) :
    ∃ f : diffeoGroup o {x₀}, IsPushAlong o x₀ γ f := by
  obtain ⟨-, F, hF, hFs, hF0, h₁, q, hq, -, hγ⟩ :=
    Mod.exists_isPointPush_of_isInteriorPoint o hx₀ γ
  exact ⟨⟨F 1, h₁⟩, F, hF, hFs, hF0, rfl, q, hq, hγ⟩

/-- The *point push* of a class `γ` of the fundamental group of `S` at an interior point `x₀`:
the mapping class, in the mapping class group of `S` with the marked point `x₀`, of a
diffeomorphism fixing `x₀` that pushes `x₀` along `γ`, that is, of the end of a smooth isotopy
of `S` from the identity which drags `x₀` once around a loop of class `γ`.  Such a
diffeomorphism exists, and the mapping class is the same for all of them.

See more: koberda-santharoubane-quotients-surface-groups-homology p.5
See more: koberda-santharoubane-quotients-surface-groups-homology p.9
Convention: `x₀` is an interior point of a finite-dimensional Hausdorff manifold with or without boundary, whose mapping classes fix the boundary pointwise; the point is dragged forwards along the loop, so the map is multiplicative for the product `p * q = q.trans p` of the fundamental group. -/
noncomputable def Mod.pointPush (hx₀ : I.IsInteriorPoint x₀) (γ : FundamentalGroup S x₀) :
    Mod o {x₀} :=
  QuotientGroup.mk (exists_isPushAlong o hx₀ γ).choose

end Surface
