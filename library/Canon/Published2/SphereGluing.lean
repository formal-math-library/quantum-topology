import Canon.Bordism.Basic
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Gluing closed oriented manifolds along spheres

From a family of closed oriented manifolds remove the interiors of pairs of disjoint balls, and glue
the boundary spheres of each pair.  When the balls of a pair lie in different manifolds this forms
their connected sum; when they lie in the same one it is a self-connected sum, which adds a handle.
One ball of each pair preserves orientation and the other reverses it, so that the result is
oriented.

## Main definitions

* `Published2.SphereGluing M κ`: pairs of balls in the manifolds of the family `M`, indexed by `κ`.
* `Published2.SphereGluing.IsGluedBy D P j`: the map `j` presents the closed oriented manifold `P`
  as the result of gluing the family along the data `D`.
* `Published2.SphereGluing.pair`: the data of the connected sum of two manifolds.
-/

open scoped Manifold ContDiff
open BordismB

namespace Published2

/-- **Pairs of balls** along which the closed oriented manifolds `M i` of dimension `m` can be
glued. The pair `k` consists of two balls, the first marked `true` and the second marked `false`,
which lie in the same manifold or in different ones.  All the balls are disjoint.  The first ball of
every pair preserves orientation and the second reverses it.

A ball is given by a smooth embedding of the whole space `ℝ^m` as an open subset of one of the
manifolds; the ball is the image of the closed unit ball, and the rest serves as a collar.

See more: standard textbooks
Convention: the dimension `m` is arbitrary, the source's case being three; the balls are given with collars, and it is these larger open balls that are disjoint, which is no restriction after shrinking. -/
structure SphereGluing {m : ℕ} {ι : Type*} [Finite ι] (M : ι → ClosedOrientedManifold m)
    (κ : Type*) [Finite κ] where
  /-- The first (`true`) and the second (`false`) ball of the pair `k`, with its collar. -/
  ball : κ → Bool → EuclideanSpace ℝ (Fin m) → Σ i, (M i).carrier
  injective_ball : Function.Injective fun p : κ × Bool × EuclideanSpace ℝ (Fin m) =>
    ball p.1 p.2.1 p.2.2
  preserves_ball : ∀ k, ∃ (i : ι) (b : EuclideanSpace ℝ (Fin m) → (M i).carrier),
    ball k true = Sigma.mk i ∘ b ∧ IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ b ∧
      (Manifold.Orientation.euclidean m).Preserves (M i).orientation b
  reverses_ball : ∀ k, ∃ (i : ι) (b : EuclideanSpace ℝ (Fin m) → (M i).carrier),
    ball k false = Sigma.mk i ∘ b ∧ IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ b ∧
      (Manifold.Orientation.euclidean m).Reverses (M i).orientation b

namespace SphereGluing

variable {m : ℕ} {ι : Type*} [Finite ι] {M : ι → ClosedOrientedManifold m} {κ : Type*} [Finite κ]

/-- The map `j` from the disjoint union of the manifolds `M i` presents the closed oriented manifold
`P` as the **result of gluing** them along the pairs of balls `D`: for every pair the two open balls
are removed and their boundary spheres are glued by `ball k true u ↦ ball k false u`, `‖u‖ = 1`.

In full, on the points other than the centres of the balls,

* `j` is a local diffeomorphism which preserves orientation;
* every point of `P` is a value of `j`;
* two points have the same value under `j` exactly when they are equal or lie in the two balls of
  one pair, with their collars, and correspond to each other under the inversion in the unit
  sphere.

See more: standard textbooks
Convention: the spheres are glued with their collars, by the inversion `u ↦ u / ‖u‖²`, so that the result is smooth; the values of `j` at the centres of the balls play no part. -/
def IsGluedBy (D : SphereGluing M κ) (P : ClosedOrientedManifold m)
    (j : (Σ i, (M i).carrier) → P.carrier) : Prop :=
  (∀ i x, (∀ k s, D.ball k s 0 ≠ ⟨i, x⟩) →
    IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ (fun y => j ⟨i, y⟩) x ∧
      (M i).orientation.PreservesAt P.orientation (fun y => j ⟨i, y⟩) x) ∧
  (∀ y, ∃ p, (∀ k s, D.ball k s 0 ≠ p) ∧ j p = y) ∧
  ∀ p q, (∀ k s, D.ball k s 0 ≠ p) → (∀ k s, D.ball k s 0 ≠ q) →
    (j p = j q ↔ p = q ∨ ∃ k s u, p = D.ball k s u ∧
      q = D.ball k (!s) (EuclideanGeometry.inversion 0 1 u))

/-- The data of the **connected sum** of two closed oriented manifolds `M` and `N`: one pair of
balls, an orientation-preserving ball `a` in `M` and an orientation-reversing ball `b` in `N`.

See more: fnop-foundations-four-manifolds p.31
Convention: the balls are smooth and are given with collars, as open embeddings of the whole space `ℝ^m`; `M` and `N` need not be connected. -/
def pair (M N : ClosedOrientedManifold m) (a : EuclideanSpace ℝ (Fin m) → M.carrier)
    (b : EuclideanSpace ℝ (Fin m) → N.carrier)
    (ha : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ a) (ha' : Function.Injective a)
    (hb : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ b) (hb' : Function.Injective b)
    (hM : (Manifold.Orientation.euclidean m).Preserves M.orientation a)
    (hN : (Manifold.Orientation.euclidean m).Reverses N.orientation b) :
    SphereGluing (fun s : Bool => cond s M N) Unit where
  ball _ s u := match s with
    | true => ⟨true, a u⟩
    | false => ⟨false, b u⟩
  injective_ball := by
    rintro ⟨⟨⟩, s, u⟩ ⟨⟨⟩, t, v⟩ h
    cases s <;> cases t <;> simp_all [Sigma.mk.injEq, ha'.eq_iff, hb'.eq_iff]
  preserves_ball _ := ⟨true, a, rfl, ha, hM⟩
  reverses_ball _ := ⟨false, b, rfl, hb, hN⟩

end SphereGluing

end Published2
