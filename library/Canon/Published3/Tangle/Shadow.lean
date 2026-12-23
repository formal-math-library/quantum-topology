/-
The plane curves under a moving tangle.
-/
import Canon.Published3.Knot.MovingCurves
import Canon.Published3.Tangle.Isotopy
import Canon.Tangle.Diagram

/-!
# The shadow of a tangle isotopy

A tangle is drawn by projecting it along the `y`-axis to the `(x, z)`-plane.  When the tangle moves,
its projection is a system of arcs and closed curves that move in the plane, and the singular
moments of this motion are the moments of the Reidemeister moves.

## Main definitions

* `Published3.tangleShadow hF`: the moving plane curves under the isotopy `F`.
-/

open Set
open scoped Manifold ContDiff

namespace Published3

variable {a c : ℕ}

/-- The *projection of a moving tangle*: the curves in the `(x, z)`-plane under the arcs and the
closed components of the tangles `F t`, where `F` is an isotopy of tangles and `t` is the time.  The
arcs have the parameter interval `[0, 1]`, and the closed curves `[0, 1)`.

See more: khovanov-functor-valued-tangles p.27
See more: standard textbooks
Convention: tangles are projected along the `y`-axis; only the times from `0` to `1` count. -/
def tangleShadow {F : ℝ → TangleB a c} (hF : IsTangleIsotopy F) :
    MovingCurves 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Fin a ⊕ Fin c) where
  finrank_eq_two' := by simp
  toFun t := Sum.elim (fun i s => TangleB.proj ((F t).arc i s))
    fun j s => TangleB.proj ((F t).circle j s)
  domain := Sum.elim (fun _ => Icc 0 1) fun _ => Ico 0 1
  ordConnected' := Sum.rec (fun _ => ordConnected_Icc) fun _ => ordConnected_Ico
  nontrivial' := Sum.rec (fun _ => ⟨0, by simp, 1 / 2, by norm_num, by norm_num⟩)
    fun _ => ⟨0, by simp, 1 / 2, by norm_num, by norm_num⟩
  contMDiff' k := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    cases k with
    | inl i => exact (hF.isSmoothFamily.2.2.1 i).fst.prodMk (hF.isSmoothFamily.2.2.1 i).snd.snd
    | inr j => exact (hF.isSmoothFamily.2.2.2 j).fst.prodMk (hF.isSmoothFamily.2.2.2 j).snd.snd
  interior' _ _ _ _ _ := BoundarylessManifold.isInteriorPoint

end Published3
