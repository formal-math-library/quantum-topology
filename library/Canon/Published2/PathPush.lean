/-
Point pushing: ambient isotopies that push a point along a path.
-/
import Canon.Published2.AmbientIsotopy.Operations
import Canon.Published2.AmbientIsotopy.Supported
import Mathlib.Topology.Homotopy.Path

/-!
# Pushing a point along a path

An ambient isotopy of a manifold pushes each point along a path.  Point pushing asks for an ambient
isotopy that pushes a given point along a given path, up to homotopy, and moves only the points of a
given part of the manifold.

## Main definitions

* `Published2.PathPush I W γ`: the isotopies, supported in `W`, that push the start of the path `γ`
  along `γ`.
* `Published2.PathPush.congr`: the same isotopy pushes along every homotopic path.
* `Published2.PathPush.refl`: the constant isotopy pushes along the constant path.
-/

open scoped Manifold

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A *push along the path* `γ` in the manifold `M`, from `x` to `y`, with support in `W`: an
ambient isotopy `F` of `M`, with compact support in the subset `W`, along which the point `x` runs
through a path `t ↦ F t x`, for `0 ≤ t ≤ 1`, from `x` to `y` that is homotopic to `γ` with end
points fixed.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Dowdall, Dilatation versus self-intersection number for point-pushing pseudo-Anosov
homeomorphisms, arXiv:1004.3936, Section 2.1; Lentner, Mierach, Schweigert and Sommerhäuser,
Hochschild Cohomology, Modular Tensor Categories, and Mapping Class Groups I, arXiv:2003.06527; Chen
and Salter, The Birman exact sequence does not virtually split, arXiv:1804.11235, 2.3
Convention: the path need not be closed, and the homotopy of paths may leave `W`. -/
structure PathPush (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (W : Set M) {x y : M} (γ : Path x y) where
  /-- The ambient isotopy. -/
  isotopy : AmbientIsotopy I M
  /-- It is compactly supported in `W`. -/
  isCompactlySupportedIn : isotopy.IsCompactlySupportedIn W
  /-- It moves the start of the path along a path homotopic to the given one. -/
  exists_trace : ∃ q : Path x y, (∀ t : unitInterval, q t = isotopy.stage t x) ∧ q.Homotopic γ

namespace PathPush

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {W : Set M}
  {x y : M}

/-- A push along a path is a push along every path that is homotopic to it with end points fixed.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Dowdall, Dilatation versus self-intersection number for point-pushing pseudo-Anosov
homeomorphisms, arXiv:1004.3936, Section 2.1; Lentner, Mierach, Schweigert and Sommerhäuser,
Hochschild Cohomology, Modular Tensor Categories, and Mapping Class Groups I, arXiv:2003.06527; Chen
and Salter, The Birman exact sequence does not virtually split, arXiv:1804.11235, 2.3 -/
def congr {γ γ' : Path x y} (P : PathPush I W γ) (h : γ.Homotopic γ') : PathPush I W γ' :=
  { P with exists_trace := P.exists_trace.imp fun _ hq => ⟨hq.1, hq.2.trans h⟩ }

variable (I W x)

/-- The constant isotopy, which is a push along the constant path.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Dowdall, Dilatation versus self-intersection number for point-pushing pseudo-Anosov
homeomorphisms, arXiv:1004.3936, Section 2.1; Lentner, Mierach, Schweigert and Sommerhäuser,
Hochschild Cohomology, Modular Tensor Categories, and Mapping Class Groups I, arXiv:2003.06527; Chen
and Salter, The Birman exact sequence does not virtually split, arXiv:1804.11235, 2.3 -/
noncomputable def refl : PathPush I W (Path.refl x) where
  isotopy := AmbientIsotopy.refl I M
  isCompactlySupportedIn := ⟨∅, Set.empty_subset W, isCompact_empty, fun _ _ _ => rfl⟩
  exists_trace := ⟨Path.refl x, fun _ => rfl, Path.Homotopic.refl _⟩

end PathPush

end Published2
