/-
Surgery on a 3-manifold with a link along a framed 0-sphere whose points lie on the link.
-/
import Canon.Knot.Basic
import Canon.Manifold.Surgery

/-!
# Surgery along a framed 0-sphere on a link

A framed 0-sphere in a 3-manifold consists of two balls.  Surgery along it removes them and joins
their boundary spheres by a tube, which is a self connected sum of the manifold.  When the balls are
centred at points of a link, the link runs through the tube along two straight lines, and so the
new manifold contains a new link.

## Main definitions

* `Published3.IsFramedZeroSphereAlong S L`: the framed 0-sphere `S` lies along the oriented link
  `L`.
* `Published3.IsZeroSphereSurgery S L o' i K`: surgery along `S` turns the manifold and the link `L`
  into the manifold oriented by `o'` and the link `K`, and `i` identifies the old and new points.
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Published3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}

/-- The framed 0-sphere `S : S⁰ × D³ ↪ M` is a **framed 0-sphere along the oriented link** `L`:

* the points of `L` in the two balls are those of the diameters `S (u, (y, 0, 0))`;
* `L` runs through one diameter in the direction of growing `y` and through the other in the
  direction of falling `y`.  So over `(1, 0, 0)`, and likewise over `(-1, 0, 0)`, the link leaves
  one of the balls and enters the other.

See more: zemke-link-cobordisms-functoriality p.55
Convention: framed 0-spheres reverse orientation, as in `Manifold.FramedSphere.Embedding`. -/
def IsFramedZeroSphereAlong (S : Manifold.FramedSphere.Embedding o 0 3)
    (L : Knot.Link (𝓡 3) M n) : Prop :=
  (∀ u w, S.toFun (u, w) ∈ L.carrier ↔ w.1 1 = 0 ∧ w.1 2 = 0) ∧
    ∃ (l : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → Fin n)
      (t : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → ℝ → ℝ),
      (∀ u w, w.1 1 = 0 → w.1 2 = 0 → L (l u) (t u (w.1 0)) = S.toFun (u, w)) ∧
        ∃ u, StrictMonoOn (t u) (Icc (-1) 1) ∧ StrictAntiOn (t (-u)) (Icc (-1) 1)

/-- **Surgery along a framed 0-sphere on a link.**  Let `S` be a framed 0-sphere along the oriented
link `L` of `M`.  The manifold `N` with the oriented link `K` is the result `(M(S), L(S))` of the
surgery:

* `N` is the result of surgery on `M` along `S`, as in `Manifold.FramedSphere.IsSurgery`: it
  contains the tube `[-1, 1] × S²`, and `i` identifies the complement of the belt sphere
  `B = {0} × S²` with the complement of the two centres in `M`;
* `K` has the points of `L` off the belt sphere, and their limit points on it.  So in the tube it
  consists of the two segments `[-1, 1] × {(±1, 0, 0)}`;
* off the belt sphere `K` runs in the direction of `L`.

See more: zemke-link-cobordisms-functoriality p.55
Convention: as in the source the new link is given by its points and its orientation; the parametrisation of `K` is left free. -/
def IsZeroSphereSurgery {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {m : ℕ}
    (S : Manifold.FramedSphere.Embedding o 0 3) (L : Knot.Link (𝓡 3) M n)
    (o' : Manifold.Orientation (𝓡 3) N) (i : N → M) (K : Knot.Link (𝓡 3) N m) : Prop :=
  IsFramedZeroSphereAlong S L ∧ ∃ B : Set N, S.IsBeltSphere i B ∧
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ i Bᶜ ∧ InjOn i Bᶜ ∧ (∀ y ∈ Bᶜ, o'.PreservesAt o i y) ∧
    i '' Bᶜ = S.coreᶜ ∧ K.carrier = closure (i ⁻¹' L.carrier \ B) ∧
    ∀ j t, K j t ∉ B → ∃ (l : Fin n) (f : ℝ → ℝ), StrictMono f ∧ ∀ᶠ s in 𝓝 t, i (K j s) = L l (f s)

end Published3
