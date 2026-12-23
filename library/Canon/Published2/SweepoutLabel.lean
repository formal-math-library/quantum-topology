/-
Labels of pairs of levels of two sweepouts.
-/
import Canon.Geometry.Manifold.RegularValueOn
import Canon.Published2.BoundingDiscs

/-!
# Labels of levels of two sweepouts

Two Heegaard splittings of a 3-manifold are compared through functions whose levels are parallel
copies of their surfaces.  Where a level `P` of the first function is transverse to a level `Q` of
the second, the curves of `P ∩ Q` that are essential in `P` and bound a disc on one side of `P`
label the pair by that side.

## Main definitions

* `Published2.HasSweepoutLabel f g s t U`: the levels `f = s` and `g = t` have the label `U`.
-/

open scoped Manifold

namespace Published2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Let `f` and `g` be smooth functions on the 3-manifold `M`, such as the sweepouts of two Heegaard
splittings, with the level surfaces `P = {f = s}` and `Q = {g = t}`, and let `U` be a side of `P`.
The pair `(s, t)` *has the label* `U` if it is a regular value of `(f, g) : M → ℝ²`, so that `P` and
`Q` are transverse, and some simple closed curve in `P ∩ Q` is essential in `P`, that is, bounds no
disc in `P`, and bounds a disc in `U`.

See more: standard notion (J. H. Rubinstein and M. Scharlemann, Comparing Heegaard splittings of non-Haken 3-manifolds, Topology 35 (1996), 1005-1026)
Convention: the side is an open subset such as `{f < s}` or `{f > s}`, whose closure is one of the two handlebodies; the labels for the sides of `Q` are those of the pair `(t, s)` for `g` and `f`. -/
def HasSweepoutLabel (f g : M → ℝ) (s t : ℝ) (U : Set M) : Prop :=
  Manifold.IsRegularValueOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (f x, g x)) (s, t) Set.univ ∧
    ∃ C ⊆ f ⁻¹' {s} ∩ g ⁻¹' {t}, BoundingDiscs.BoundsDiscIn U C ∧
      ¬ Surface.BoundsDisk (X := f ⁻¹' {s}) (Subtype.val ⁻¹' C)

end Published2
