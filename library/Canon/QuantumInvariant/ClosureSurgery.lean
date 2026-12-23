/-
Surgery on the closure of a braid word with its blackboard framing.
-/
import Canon.Braid.Closure
import Canon.Kirby.Surgery
import Canon.ReshetikhinTuraev.LinkingMatrix

/-!
# Surgery along a closed braid

A braid word closes up to a link in `ℝ³`, the closed braid of the word, which is seen in the
3-sphere through the stereographic projection.  The diagram of the closed braid gives each
component its blackboard framing, whose integer is the sum of the signs of the crossings of the
component with itself.  Surgery on this framed link presents a closed oriented 3-manifold.

## Main definitions

* `Braid.IsFramedClosure w L e`: the framed link `L` in the 3-sphere is, up to isotopy, the
  closure of the word `w` with its blackboard framing, the component `c` of `L` being the cycle
  `e c` of the permutation of the word.
* `Braid.IsClosureSurgery w M o`: the oriented 3-manifold `(M, o)` is obtained from the
  3-sphere by surgery along the closure of `w` with its blackboard framing.
-/

open scoped Manifold

namespace Braid

variable {n m : ℕ} (w : List (Fin (n - 1) × Bool))

section Framed

variable (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
  (e : Fin m → ReshetikhinTuraev.Component w)

/-- The framed link `L` in the 3-sphere is the closure of the braid word `w` with its blackboard
framing, and `e` names the components: the underlying link of `L` is isotopic, with the labels
and the orientations of the components kept, to the image in the 3-sphere of the closed braid
`L₀` of `w` in `ℝ³` whose component `c` starts, at the angle `0`, in the slot `f c`; the
component `c` is the cycle `e c` of the slot `f c` under the permutation of the word; and the
framing of the component `c` is the diagonal entry of the linking matrix of the word at `e c`,
the sum of the signs of the crossings of that component with itself.  This writhe is the linking
number of the component with its push-off along the axis of the braid.

See more: habiro-le-unified-simple-lie p.92
See more: habiro-le-unified-simple-lie p.19
Convention: the blackboard framing of the diagram of the closed braid, seen along the axis, is recorded by its integer, the writhe of the component; a letter is a positive crossing; the components are oriented along the strands of the braid; the link is taken up to isotopy. -/
def IsFramedClosure : Prop :=
  ∃ (f : Fin m → Fin n) (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
    IsClosedBraidFrom w f L₀ ∧ L.toLink.IsotopicB L₀.toSphere ∧
      (∀ c, e c = ReshetikhinTuraev.Component.mk w (f c)) ∧
        ∀ c, L.framing c = ReshetikhinTuraev.linkingMatrix w (e c) (e c)

end Framed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The oriented manifold `(M, o)` is obtained from the 3-sphere by surgery along the closure of
the braid word `w` with its blackboard framing: some framed link `L` in the 3-sphere is that
framed closure, and `(M, o)` is the result of surgery on `L`.  This is a relation between a word
and an oriented manifold, as `Kirby.IsSurgery` is one between a framed link and an oriented
manifold; the word determines the manifold up to orientation-preserving diffeomorphism, which
is not part of the definition. -/
def IsClosureSurgery (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) : Prop :=
  ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (e : Fin m → ReshetikhinTuraev.Component w), IsFramedClosure w L e ∧ Kirby.IsSurgery L M o

end Braid
