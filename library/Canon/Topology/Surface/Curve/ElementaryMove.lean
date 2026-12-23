/-
Elementary moves on generic immersed curves in a surface.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Elementary moves on generic curves

A smooth map `f : M → S` of a closed one-dimensional manifold into a surface is generic when it is
an immersion which crosses itself only in transverse double points. There are three elementary
moves between generic immersions, each changing the curve inside a disc of the surface only:
`(w1)` the birth or death of a monogon, `(w2)` the birth or death of a bigon, `(w3)` the jump of
one branch over the crossing of two others. In Goldman's work on invariant functions, any two
homotopic generic immersions are joined by a chain of such moves.

## Main definitions

* `Surface.GenericCurve.IsGeneric f`: the map `f` is a generic immersion.
* `Surface.GenericCurve.Picture j`: a picture of `j` arcs in the plane.
* `Surface.GenericCurve.crossings a k l`: the crossings of the arc `a k` of a picture with the
  arc `a l`.
* `Surface.GenericCurve.IsPicturePair j a b`: the pictures `a`, `b` of `j` arcs are the two
  pictures of the move `(wj)`, the one with fewer crossings first.
* `Surface.GenericCurve.IsElementaryMove j f g`: the generic immersion `g` arises from the generic
  immersion `f` by the move `(wj)`, in one of its two directions.
-/

open scoped Manifold ContDiff

namespace Surface.GenericCurve

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The map `f : M → S` of a one-dimensional manifold into a surface is a generic immersion: it
is smooth, its differential is injective at every point, at two different points `x`, `y` with
the same image the images of the two differentials, both read in the model plane through the
chart at `f x`, together span the plane, and every point of `S` has at most two preimages. -/
def IsGeneric (f : M → S) : Prop :=
  ContMDiff (𝓡 1) (𝓡 2) ∞ f ∧ (∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) f x)) ∧
    (∀ x y, x ≠ y → f x = f y →
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) f x).toLinearMap ⊔ LinearMap.range
          (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
            mfderiv (𝓡 1) (𝓡 2) f y).toLinearMap = ⊤) ∧
    ∀ p, (f ⁻¹' {p}).encard ≤ 2

/-- A picture of `j` arcs in the plane: a family of `j` maps of the real line into the plane, of
each of which only the part on `[0, 1]` is used. -/
abbrev Picture (j : ℕ) : Type :=
  Fin j → ℝ → EuclideanSpace ℝ (Fin 2)

/-- The crossings of the arc `a k` of a picture with the arc `a l`: the pairs `(s, t)` of
parameters in `[0, 1]` with `a k s = a l t`, where `s ≠ t` is asked when `k = l`. A point at
which an arc crosses itself gives two such pairs, `(s, t)` and `(t, s)`. -/
def crossings {j : ℕ} (a : Picture j) (k l : Fin j) : Set (ℝ × ℝ) :=
  {st | st.1 ∈ Set.Icc (0 : ℝ) 1 ∧ st.2 ∈ Set.Icc (0 : ℝ) 1 ∧ a k st.1 = a l st.2 ∧
    (k = l → st.1 ≠ st.2)}

/-- The pictures `a` and `b` of `j` arcs in the plane are the two pictures of the move `(wj)`,
the picture `a` being the one with fewer crossings when `j` is `1` or `2`.

* `j = 1`: the arc of `a` does not cross itself, and the arc of `b` crosses itself at exactly one
  point, which gives two pairs of parameters.
* `j = 2`: no arc of `a` or of `b` crosses itself, the two arcs of `a` do not meet, and the two
  arcs of `b` cross exactly twice.
* `j = 3`: no arc of `a` or of `b` crosses itself, any two different arcs cross exactly once in
  `a` and in `b`, and along every arc the crossings with the two other arcs come in one order in
  `a` and in the other order in `b`.
* No two pictures form such a pair for another `j`. -/
def IsPicturePair : (j : ℕ) → Picture j → Picture j → Prop
  | 1, a, b => crossings a 0 0 = ∅ ∧ (crossings b 0 0).ncard = 2
  | 2, a, b => (∀ k, crossings a k k = ∅ ∧ crossings b k k = ∅) ∧
      crossings a 0 1 = ∅ ∧ (crossings b 0 1).ncard = 2
  | 3, a, b => (∀ k, crossings a k k = ∅ ∧ crossings b k k = ∅) ∧
      (∀ k l, k ≠ l → (crossings a k l).ncard = 1 ∧ (crossings b k l).ncard = 1) ∧
      ∀ k l m : Fin 3, k ≠ l → k ≠ m → l ≠ m →
        ∀ s t s' t' u v u' v', (s, t) ∈ crossings a k l → (s', t') ∈ crossings a k m →
          (u, v) ∈ crossings b k l → (u', v') ∈ crossings b k m →
            (s' > s ∧ u > u') ∨ (s > s' ∧ u' > u)
  | _, _, _ => False

/-- An **elementary move** `(wj)` between generic immersions `f, g : M → S` of a closed
one-dimensional manifold `M` into a surface `S`: the birth or death of a monogon for `j = 1`, the
birth or death of a bigon for `j = 2`, the jump over a double point for `j = 3`.

Both `f` and `g` are generic immersions: smooth immersions whose only self-intersections are
transverse double points. They differ on `j` disjoint closed intervals of `M` only, the images
`e k [0, 1]` of `j` arcs `e k` in `M`. On these intervals the two maps are the two pictures of
the move, drawn in a closed disc of `S`: there are an embedding `φ` of the plane into `S` and two
pictures `a`, `b` of `j` arcs in the closed unit disc, each arc with its two ends on the unit
circle and the rest inside, the arcs `a k` and `b k` with the same ends, such that
`f (e k t) = φ (a k t)` and `g (e k t) = φ (b k t)`, and such that `a`, `b` or `b`, `a` is the
pair of pictures of `(wj)`.

* `(w1)`: one picture is an arc which does not cross itself, the other an arc between the same
  ends which crosses itself once; the loop which it makes bounds a monogon in the disc.
* `(w2)`: one picture is two arcs which do not meet, the other two arcs which cross twice and
  bound a bigon in the disc; no arc crosses itself.
* `(w3)`: both pictures are three arcs of which any two cross once, no arc crossing itself, and
  along every arc the two crossings come in opposite orders in the two pictures: one arc has
  passed over the crossing of the two others.

All crossings are transverse and the three crossings of `(w3)` are different points, since `f`
and `g` are generic. The disc is embedded, so the arcs cross in `S` as they do in the pictures;
the rest of the curve may run through the disc. The relation is symmetric, which covers the two
directions of a move, and two generic immersions are related by an elementary move when it holds
for `j = 1`, `2` or `3`; it holds for no other `j`.

An arc of a picture is a continuous map of the real line into the plane of which only the part
on `[0, 1]` is used, and an interval of `M` is the image of `[0, 1]` under a smooth map of the
real line into `M` which is injective on `[0, 1]`; the embedding `φ` is an injective immersion of
the whole plane, which carries the closed unit disc onto the disc of the move.

See more: goldman-invariant-functions p.29
See more: goldman-invariant-functions p.30
See more: goldman-invariant-functions p.29
Convention: `IsElementaryMove j f g` is the symmetric relation that `g` arises from `f` by `(wj)` in either direction. The pictures are drawn in a disc embedded in `S`, through which the rest of the curve may pass; `S` is any Hausdorff smooth surface without boundary, not asked to be connected. -/
def IsElementaryMove [T2Space M] [CompactSpace M] [IsManifold (𝓡 1) ∞ M] [T2Space S]
    [IsManifold (𝓡 2) ∞ S] (j : ℕ) (f g : M → S) : Prop :=
  IsGeneric f ∧ IsGeneric g ∧
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → S) (e : Fin j → ℝ → M) (a b : Picture j),
      ContMDiff (𝓡 2) (𝓡 2) ∞ φ ∧ (∀ u, Function.Injective (mfderiv (𝓡 2) (𝓡 2) φ u)) ∧
      Function.Injective φ ∧ (∀ k, ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (e k)) ∧
      Set.InjOn (fun kt : Fin j × ℝ => e kt.1 kt.2) (Set.univ ×ˢ Set.Icc 0 1) ∧
      (∀ x, (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, e k t ≠ x) → f x = g x) ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, f (e k t) = φ (a k t) ∧ g (e k t) = φ (b k t)) ∧
      (∀ k, Continuous (a k) ∧ Continuous (b k) ∧ a k 0 = b k 0 ∧ a k 1 = b k 1 ∧
        a k 0 ∈ Metric.sphere 0 1 ∧ a k 1 ∈ Metric.sphere 0 1 ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, a k t ∈ Metric.ball 0 1 ∧ b k t ∈ Metric.ball 0 1) ∧
      (IsPicturePair j a b ∨ IsPicturePair j b a)

end Surface.GenericCurve
