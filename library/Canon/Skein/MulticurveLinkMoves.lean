/-
The Reidemeister moves of links with ends at marked points.
-/
import Canon.Skein.MulticurveLinkRelations

/-!
# The Reidemeister moves of a marked surface

Muller lists four local moves for the diagrams of links whose arcs end at marked points.  They are
relations between two links which agree outside coordinates of a disc, in which each of the two
is a given picture: a family of paths with heights.

The pictures of the second and of the third move and of the marked move are fixed paths, the
straight ones bent by the bump `β t = Real.smoothTransition (2 - t * t)`, which is `1` for
`|t| ≤ 1` and `0` for `t * t ≥ 2`.  The modified first move is given by the properties of the
curled path, since any such path is as good as another.

## Main definitions

* `Skein.MulticurveLink.IsModifiedReidemeisterOne`: two opposite kinks curling one way are removed.
* `Skein.MulticurveLink.IsReidemeisterTwo`: two crossings of one strand over another are removed.
* `Skein.MulticurveLink.IsMarkedReidemeisterTwo`: a crossing next to the common end is removed.
* `Skein.MulticurveLink.IsReidemeisterThree`: a strand is pushed across a crossing.
* `Skein.MulticurveLink.IsReidemeisterMove`: one of these moves, in either direction.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

open HomotopicMulticurves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

namespace MulticurveLink

/-- The bump by which the pictures of the moves are bent: it is `1` for `|t| ≤ 1` and `0` for
`t * t ≥ 2`. -/
def moveBump (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t * t)

/-- The straight strand of the modified first move. -/
def axisPicture (_ : Fin 1) (t : ℝ) : ℂ := ⟨t, 0⟩

/-- The **curled strand** `γ` of the modified first move, with heights `h`: the axis outside the
disc of radius `2`, immersed, with exactly two double points, at the parameters `a < a'` and
`b < b'` one after the other, both crossed transversely and in the same sense, so that the two
loops turn in one rotational direction; at one the earlier passage is higher and at the other the
later one, so that the two writhes are opposite. -/
def IsOppositeKinkPair (γ : ℝ → ℂ) (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧ (∀ t, 2 ≤ |t| → γ t = (t : ℂ)) ∧
    (∀ t, |t| ≤ 2 → ‖γ t‖ ≤ 2) ∧
    ∃ a a' b b', a < a' ∧ a' < b ∧ b < b' ∧ γ a = γ a' ∧ γ b = γ b' ∧
      (∀ t u, t < u → γ t = γ u → (t = a ∧ u = a') ∨ (t = b ∧ u = b')) ∧
      0 < (starRingEnd ℂ (deriv γ a) * deriv γ a').im *
        (starRingEnd ℂ (deriv γ b) * deriv γ b').im ∧
      (h a - h a') * (h b - h b') < 0

/-- The **modified first move**: in coordinates of a disc free of marked points `L` is a strand
with two opposite kinks curling one way and `L'` the strand without them. -/
def IsModifiedReidemeisterOne (o : Manifold.Orientation I S) (L L' : MulticurveLink I M) : Prop :=
  ∃ e γ h, IsDiscChart o univ e ∧ Disjoint e.source M ∧ L.AgreeOff L' e.source ∧
    IsOppositeKinkPair γ h ∧
    L.HasPicture e (fun _ : Fin 1 => univ) (fun _ => γ) (fun _ => h) ∧
    L'.HasPicture e (fun _ => univ) axisPicture (fun _ _ => 0)

/-- The two strands of the second move, crossing twice. -/
def twoCrossed (i : Fin 2) (t : ℝ) : ℂ :=
  ⟨t, if i = 0 then 1 - 2 * moveBump t else 2 * moveBump t - 1⟩

/-- The two strands of the second move, without a crossing. -/
def twoParallel (i : Fin 2) (t : ℝ) : ℂ := ⟨t, if i = 0 then 1 else -1⟩

/-- The **second move**: in coordinates of a disc free of marked points `L` is two strands
crossing twice in succession, one above the other both times, and `L'` the two without
crossing. -/
def IsReidemeisterTwo (o : Manifold.Orientation I S) (L L' : MulticurveLink I M) : Prop :=
  ∃ e, IsDiscChart o univ e ∧ Disjoint e.source M ∧ L.AgreeOff L' e.source ∧
    L.HasPicture e (fun _ => univ) twoCrossed (fun i _ => if i = 0 then 1 else 0) ∧
    L'.HasPicture e (fun _ => univ) twoParallel (fun i _ => if i = 0 then 1 else 0)

/-- The strands at the marked point: two which run to the rays through `1 + i` and `-1 + i`, the
first bent to the other side near the point if `crossed`, and rays `d` beside them. -/
def markedStrands {k : ℕ} (crossed : Bool) (d : Fin k → ℂ) : Fin (2 + k) → ℝ → ℂ :=
  Fin.append
    (fun i t => ⟨(if i = 0 then 1 else -1) * t * (if crossed then 1 - 2 * moveBump t else 1), t⟩)
    fun j t => (t : ℂ) * d j

/-- The **marked second move**: in coordinates of a half-disc about a marked point `p` of the
boundary, `L` has two strands ending at `p`, the one higher at `p` crossing once over the other,
and `L'` the two without crossing, which hence approach `p` in the reverse order, at the same
heights.  Further ends at `p` may lie beside the two, with any heights. -/
def IsMarkedReidemeisterTwo (o : Manifold.Orientation I S) (L L' : MulticurveLink I M) : Prop :=
  ∃ (e : PartialEquiv S ℂ) (k : ℕ) (d : Fin k → ℂ) (h : Fin (2 + k) → ℝ),
    IsDiscChart o {z | 0 ≤ z.im} e ∧ e.source ∩ M = {e.symm 0} ∧ L.AgreeOff L' e.source ∧
    (∀ j, 0 ≤ (d j).im ∧ (d j).im < |(d j).re|) ∧
    (∀ j l, SameRay ℝ (d j) (d l) → j = l) ∧
    h (Fin.castAdd k 0) ≠ h (Fin.castAdd k 1) ∧
    L.HasPicture e (fun _ => Ici 0) (markedStrands true d) (fun i _ => h i) ∧
    L'.HasPicture e (fun _ => Ici 0) (markedStrands false d) (fun i _ => h i)

/-- The three strands of the third move: the two diagonals and a strand passing above their
crossing (`up`) or below it. -/
def threeStrands (up : Bool) (i : Fin 3) (t : ℝ) : ℂ :=
  if i = 0 then ⟨t, t⟩
  else if i = 1 then ⟨t, -t⟩
  else ⟨t, (if up then 1 / 2 else -1 / 2) * moveBump t⟩

/-- The **third move**: in coordinates of a disc free of marked points `L` and `L'` are two
strands crossing at the centre and a third, pushed from one side of the crossing to the other,
the three lying at the same three heights in both. -/
def IsReidemeisterThree (o : Manifold.Orientation I S) (L L' : MulticurveLink I M) : Prop :=
  ∃ (e : PartialEquiv S ℂ) (h : Fin 3 → ℝ), IsDiscChart o univ e ∧ Disjoint e.source M ∧
    L.AgreeOff L' e.source ∧ Function.Injective h ∧
    L.HasPicture e (fun _ => univ) (threeStrands true) (fun i _ => h i) ∧
    L'.HasPicture e (fun _ => univ) (threeStrands false) (fun i _ => h i)

/-- A **Reidemeister move** of links with ends at marked points, in either direction: the modified
first move, the second move, the marked second move or the third move.  Each changes the link
only in the coordinates of one disc.

See more: muller-skein-cluster-marked-surfaces p.11
See more: muller-skein-cluster-marked-surfaces p.10
See more: muller-skein-cluster-marked-surfaces p.11
Convention: a link is a transverse multicurve with crossing data; the surface is any smooth oriented surface with corners; the marked move is made at a marked point of the boundary; in the third move the strands lie at three heights. -/
def IsReidemeisterMove (o : Manifold.Orientation I S) (L L' : MulticurveLink I M) : Prop :=
  ∃ X Y, (X = L ∧ Y = L' ∨ X = L' ∧ Y = L) ∧
    (IsModifiedReidemeisterOne o X Y ∨ IsReidemeisterTwo o X Y ∨
      IsMarkedReidemeisterTwo o X Y ∨ IsReidemeisterThree o X Y)

end MulticurveLink

end Skein
