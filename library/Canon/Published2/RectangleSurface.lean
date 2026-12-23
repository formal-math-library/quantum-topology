/-
Surfaces glued from the rectangles of a fat graph.
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Canon.Published2.CodedTree
import Canon.Published2.GraphMap.Strand
import Mathlib.Analysis.Complex.Basic

/-!
# Surfaces glued from rectangles

Each edge of a fat graph is made into a rectangle, with a length and a width. The sides along the
edges form a circle around each face of the graph, and the sides at the ends of the edges form a
circle around each vertex. All these circles are folded together to trees, by maps `z ↦ ± z + c`, so
that the horizontal and the vertical lines of the rectangles fit together. In this way Bestvina and
Handel construct the surface of a pseudo-Anosov homeomorphism, with its two invariant foliations,
from an efficient map of a fat graph to itself. The homeomorphism stretches the rectangles, makes
them narrower, and lays them over each other as the map of the graph tells.

## Main definitions

* `Published2.RectangleSurface.CircleFolding π a`: contour functions on the circles of a permutation
  `π` of arcs of the lengths `a`.
* `Published2.RectangleSurface.Folding f`: rectangles for the edges of a fat graph, with foldings of
  the circles around its faces and its vertices, and the homeomorphism that belongs to the map `f`.
* `Published2.RectangleSurface.Folding.Surface F`: the surface glued from the rectangles.

## See more

* M. Bestvina, M. Handel, *Train-tracks for surface homeomorphisms*
-/

noncomputable section

namespace Published2.RectangleSurface

open Set

/-- The length of the circle that runs through the arc `d`, when the arcs have the lengths `a` and
each arc `e` is followed by the arc `π e`. -/
def circleLength {D : Type*} (π : Equiv.Perm D) (a : D → ℝ) (d : D) : ℝ :=
  ∑ᶠ e ∈ {e | π.SameCycle d e}, a e

/-- The circles of a permutation `π` are made of arcs `d` of the lengths `a d`, the arc `π d`
following the arc `d`. A *folding* of these circles is a contour function on each of them. It is
given by its value `height d t` at the point at the distance `t` from the start of the arc `d`, in
the direction of `d`.

See more: standard textbooks -/
structure CircleFolding {D : Type*} (π : Equiv.Perm D) (a : D → ℝ) where
  /-- The contour function, seen from the start of an arc. -/
  height : D → ℝ → ℝ
  height_perm : ∀ d t, height (π d) t = height d (a d + t)
  isContour : ∀ d, ∃ f : AddCircle (circleLength π a d) → ℝ, CodedTree.IsContour f ∧
    ∀ t : ℝ, f t = height d t

/-- The point at the distance `s` from the start of the arc `d` is folded to the point at the
distance `t` from the start of the arc `e`, which is reached from it by going along the circle: both
are the same point of the tree coded by the contour function. -/
def CircleFolding.Folds {D : Type*} {π : Equiv.Perm D} {a : D → ℝ} (h : CircleFolding π a)
    (d : D) (s : ℝ) (e : D) (t : ℝ) : Prop :=
  ∃ n : ℕ, e = (π ^ n) d ∧
    CodedTree.treeSetoid (h.height d) s (∑ k ∈ Finset.range n, a ((π ^ k) d) + t)

variable {V L : Type*} {Γ : FatGraph V L}

/-- The rectangle of the link `i`, seen in the direction of `i`: the real part is the distance from
the start of `i`, and the imaginary part the distance from the right side. -/
def rectangle (length width : L → ℝ) (i : L) : Set ℂ := Icc 0 (length i) ×ℂ Icc 0 (width i)

/-- The points of the rectangles that are glued. A link and its reversal have the same rectangle,
seen from its two ends. On the left sides of the links the foldings of the circles around the faces
decide, and on the sides at the ends of the links those of the circles around the vertices.

See more: standard textbooks -/
inductive Glued {length width : L → ℝ} (faces : CircleFolding Γ.facePerm length)
    (vertices : CircleFolding Γ.next width) :
    (Σ i, rectangle length width i) → (Σ i, rectangle length width i) → Prop
  | turn (i : L) (z : rectangle length width i) (w : rectangle length width (Γ.reverse i)) :
      (z + w : ℂ) = ⟨length i, width i⟩ → Glued faces vertices ⟨i, z⟩ ⟨Γ.reverse i, w⟩
  | face (i j : L) (z : rectangle length width i) (w : rectangle length width j) :
      z.1.im = width i → w.1.im = width j → faces.Folds i z.1.re j w.1.re →
        Glued faces vertices ⟨i, z⟩ ⟨j, w⟩
  | vertex (i j : L) (z : rectangle length width i) (w : rectangle length width j) :
      z.1.re = length i → w.1.re = length j → vertices.Folds i z.1.im j w.1.im →
        Glued faces vertices ⟨i, z⟩ ⟨j, w⟩

open Classical in
/-- *Rectangles for a map* `f` of a fat graph `Γ` to itself. Each link has a length and a width,
which it shares with its reversal. The sides on the left of the links form a circle around each
face, as the face permutation tells, and the sides at the ends of the links form a circle around
each vertex. On each of these circles there is a contour function, and no two corners at a vertex
are folded together.

These data belong to the map `f` by the homeomorphism of the glued surface. It stretches lengths by
a factor greater than one, shrinks widths by the same factor, and lays the rectangle of a link over
those of the links in the path of this link under `f`, one after the other, in each of them at some
distance `y` from the right side.

See more: standard textbooks
See more: Fehrenbach and Los, Roots, symmetries and conjugacy of pseudo-Anosov mapping classes,
arXiv:0710.2043 (after Bestvina and Handel, 1995)
Convention: the map may be any one that has such rectangles; Bestvina and Handel find them for an efficient and irreducible map. -/
structure Folding (f : GraphMap Γ.toLinkGraph Γ.toLinkGraph) where
  /-- The length of a link. -/
  length : L → ℝ
  /-- The width of a link. -/
  width : L → ℝ
  length_pos : ∀ i, 0 < length i
  width_pos : ∀ i, 0 < width i
  length_reverse : ∀ i, length (Γ.reverse i) = length i
  width_reverse : ∀ i, width (Γ.reverse i) = width i
  /-- The folding of the circles around the faces. -/
  faces : CircleFolding Γ.facePerm length
  /-- The folding of the circles around the vertices. -/
  vertices : CircleFolding Γ.next width
  eq_of_folds : ∀ i j, vertices.Folds i 0 j 0 → i = j
  /-- The factor by which lengths are stretched and widths are shrunk. -/
  factor : ℝ
  one_lt_factor : 1 < factor
  sum_length : ∀ i, ((f.onEdge i).map length).sum = factor * length i
  sum_width : ∀ j, ∑ᶠ i, (f.onEdge i).count j * width i = factor * width j
  /-- The homeomorphism of the glued surface. -/
  stretch : Quot (Glued faces vertices) ≃ₜ Quot (Glued faces vertices)
  stretch_mk : ∀ s : f.Strand, ∃ y, ∀ z : rectangle length width s.edge,
    let x := factor * z.1.re - (((f.onEdge s.edge).take s.index).map length).sum
    x ∈ Icc 0 (length (f.over s)) → ∃ w : rectangle length width (f.over s),
      (w : ℂ) = ⟨x, y + z.1.im / factor⟩ ∧ stretch (Quot.mk _ ⟨s.edge, z⟩) = Quot.mk _ ⟨f.over s, w⟩

/-- The *surface glued from the rectangles* of a fat graph: the quotient space of the disjoint union
of the rectangles by the equivalence relation that is generated by the gluings of their sides.

See more: standard textbooks -/
def Folding.Surface {f : GraphMap Γ.toLinkGraph Γ.toLinkGraph} (F : Folding f) : Type _ :=
  Quot (Glued F.faces F.vertices)

instance {f : GraphMap Γ.toLinkGraph Γ.toLinkGraph} (F : Folding f) : TopologicalSpace F.Surface :=
  inferInstanceAs (TopologicalSpace (Quot (Glued F.faces F.vertices)))

end Published2.RectangleSurface
