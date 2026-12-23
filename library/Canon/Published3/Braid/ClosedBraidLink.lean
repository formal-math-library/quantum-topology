/-
The links in space that closed braids form.
-/
import Canon.Knot.Transverse.BraidAxis
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Published3.Braid.ClosedBraid

/-!
# The link of a closed braid

The solid torus `S¹ × ℂ` is the complement of an unknotted axis in the 3-sphere, so that a closed
braid in it forms an oriented link in space, one that runs around the axis with increasing angle.

## Main definitions

* `Published3.ClosedBraid.curve`, `Published3.ClosedBraid.link`: the closed curve through a point
  of a closed braid, and the oriented link of these curves in `ℝ³`.
* `Published3.ClosedBraid.IsBraidOf`: the closed braid is the one that a link around the axis is.
-/

open scoped Manifold ContDiff

namespace Published3.ClosedBraid

variable {n m : ℕ} (B : ClosedBraid n)

/-- The distance from the vertical axis and the height of the `k`-th point of the closed braid at
the angle `s`, when the solid torus `S¹ × ℂ` is the complement of the axis in `ℝ³`: the point
`(s, x + y i)` is at the angle `s` about the axis, at the distance `exp (-x)` from it and at the
height `y`. -/
noncomputable def page (k : Fin n) (s : ℝ) : ℝ × ℝ :=
  (Real.exp (-(B.strand k s).re), (B.strand k s).im)

theorem contDiff_page (k : Fin n) : ContDiff ℝ ∞ (B.page k) :=
  (Real.contDiff_exp.comp (Complex.reCLM.contDiff.comp (B.contDiff_strand k)).neg).prodMk
    (Complex.imCLM.contDiff.comp (B.contDiff_strand k))

theorem page_add_two_pi (k : Fin n) (s : ℝ) :
    B.page k (s + 2 * Real.pi) = B.page (B.perm k) s := by
  simp only [page, B.strand_add_two_pi]

theorem injective_page (s : ℝ) : Function.Injective fun k => B.page k s := fun _ _ h =>
  B.injective_strand s (Complex.ext (neg_injective (Real.exp_injective (congrArg Prod.fst h)))
    (congrArg Prod.snd h))

theorem page_fst_pos (k : Fin n) (s : ℝ) : 0 < (B.page k s).1 := Real.exp_pos _

/-- The closed curve in `ℝ³` that the closed braid traces through its `k`-th point.  The strand
of this point is followed around the axis, at constant speed of the angle, for as many turns as
the cycle of `k` under the permutation of the points has elements; then it closes up.

See more: rudolph-algebraic-functions-closed p.2
Convention: the solid torus is the complement of the vertical axis, by the map of `page`, which preserves the orientation; the curve has period `2π`, starts at the angle `0` and runs counterclockwise seen from above. -/
noncomputable def curve (k : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Braid.ClosedBraid.cyl (B.page k (Function.minimalPeriod B.perm k * t))
    (Function.minimalPeriod B.perm k * t)

/-- The oriented link in `ℝ³` that the closed braid becomes when the solid torus `S¹ × ℂ` is
embedded in the standard way, as the complement of the vertical axis.  It has one component for
each cycle of the permutation of the points, the closed curve through the points of the cycle,
oriented by the circle.

See more: rudolph-algebraic-functions-closed p.2
Convention: the link lies in `ℝ³`, the 3-sphere without a point of the axis; the components are numbered in the order of the least points of their cycles, where they start. -/
noncomputable def link : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    (Braid.ClosedBraid.numCycles B.perm) :=
  Braid.ClosedBraid.strandLink B.perm B.page (Braid.ClosedBraid.cycleMin B.perm)
    (Braid.ClosedBraid.existsUnique_sameCycle_cycleMin B.perm) B.contDiff_page B.page_add_two_pi
    B.injective_page B.page_fst_pos

/-- The closed braid `B` is the closed braid that the oriented link `L` of `ℝ³` is: the link runs
around the vertical axis with increasing angle, and in the solid torus that is the complement of
the axis it consists of the points of `B`.  The points of `B` at the angle `s` are the points in
which `L` meets the half-plane at this angle.

See more: eens-knot-contact-homology p.27
See more: orevkov-shevchishin-markov-theorem-transversal p.2
Convention: the unknot about which the link is braided is given by its complementary axis, the vertical axis; `B` is determined by `L` up to the numbering of the points. -/
def IsBraidOf (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  L.IsClosedBraidAboutAxis ∧
    L.carrier = {x | ∃ (k : Fin n) (s : ℝ), x = Braid.ClosedBraid.cyl (B.page k s) s}

end Published3.ClosedBraid
