import Canon.Lemmas.Links3.Tangle.BundleCrossing
import Canon.Lemmas.Links3.Tangle.IsotopyWrithe
import Canon.Published3.Tangle.TetrahedralTangle
import Canon.Published3.Tangle.Writhe

/-!
# Tests for the tetrahedral tangle

* The diagram has six minima and three crossings.
* The tetrahedral graph is planar: when the third vertex is closed by a coupon, the arc that crosses
  its strands may pass under them as well as over them.
* As a tangle with free ends the two diagrams differ.
-/

namespace Published3.TetrahedralTangleSanity

open Diagram.Layered Piece SlicedTangle SlicedWord

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The diagram has nine simple tangles, six minima and three crossings. -/
theorem length_tetrahedral (p q r s t u : TangleEnd I) :
    (tetrahedral p q r s t u : SlicedTangle bot top _ _).1.length = 9 :=
  rfl

/-- When all arcs run upwards at their left ends, two of the crossings are positive and one is
negative. -/
theorem writhe_tetrahedral (i : I) :
    (tetrahedral (i, true) (i, true) (i, true) (i, true) (i, true) (i, true) :
      SlicedTangle bot top _ _).writhe = 1 :=
  rfl

/-- The tetrahedral tangle with the arc `t` under the strands of the third vertex. -/
def under (p q r s t u : TangleEnd I) : SlicedTangle bot top []
    ([p, q, r] ++ [r.flip, s, t] ++ [s.flip, q.flip, u] ++ [t.flip, u.flip, p.flip]) :=
  ⟨(tetrahedralWord p q r s t u).take 6 ++ (crossingWord false [t.flip] [s.flip, q.flip, u]).map
    (Layer.whisker [p, q, r, r.flip, s, t] [u.flip, p.flip]), by
      simp [tetrahedralWord, crossingWord, IsPath, Layer.dom, Layer.cod, Layer.whisker, Layer.pass,
        Piece.dom, Piece.cod, Piece.cup, Piece.cross]⟩

/-- The coupon `k` on the strands of the third vertex. -/
def closeThird (p q r s t u : TangleEnd I) {k : K} (h : bot k = [s.flip, q.flip, u])
    (h' : top k = []) : SlicedTangle bot top
      ([p, q, r] ++ [r.flip, s, t] ++ [s.flip, q.flip, u] ++ [t.flip, u.flip, p.flip])
      ([p, q, r] ++ [r.flip, s, t] ++ [t.flip, u.flip, p.flip]) :=
  ⟨[([p, q, r, r.flip, s, t], node k, [t.flip, u.flip, p.flip])], by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, node, h, h']⟩

/-- **The tetrahedral graph is planar:** when the third vertex is closed by a coupon, the arc `t`
may pass over or under the strands of this vertex. -/
theorem isotopic_closeThird (p q r s t u : TangleEnd I) {k : K} (h : bot k = [s.flip, q.flip, u])
    (h' : top k = []) :
    ((tetrahedral p q r s t u).comp (closeThird p q r s t u h h')).Isotopic
      ((under p q r s t u).comp (closeThird p q r s t u h h')) := by
  have key (over : Bool) : WordEquivalent (IsotopyMove bot top) bot top
      (t.flip :: [s.flip, q.flip, u]) (Layer.pass t.flip over [] [s.flip, q.flip, u] ++
        [([], node k, [t.flip])]) [([t.flip], node k, [])] [t.flip] := by
    refine (WordEquivalent.of_rel (.inr (.inl ⟨t.flip, k, over, ?_, ?_⟩)) ?_ ?_).symm
    · simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, node, h, h']
    · simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, node, h, h', Layer.pass, cross]
    · rw [h']
      rfl
    · rw [h]
  have hw : IsPath TangleEnd.flip bot top [] ((tetrahedralWord p q r s t u).take 6)
      ([p, q, r, r.flip, s, t] ++ (t.flip :: [s.flip, q.flip, u]) ++ [u.flip, p.flip]) := by
    simp [tetrahedralWord, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup]
  exact ((WordEquivalent.refl hw).append (((key true).trans (key false).symm).whisker
    [p, q, r, r.flip, s, t] [u.flip, p.flip])).2.2

/-- With free ends the two diagrams differ. -/
theorem not_isotopic_under [IsEmpty K] (i : I) :
    ¬ (tetrahedral (i, true) (i, true) (i, true) (i, true) (i, true) (i, true) :
      SlicedTangle bot top _ _).Isotopic (under _ _ _ _ _ _) := by
  intro h
  have h1 : (1 : ℤ) = -1 := h.writhe_eq
  exact absurd h1 (by decide)

end Published3.TetrahedralTangleSanity
