/-
Polygons with their sides identified in pairs, and the closed surfaces that they give.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Polygons with their sides identified in pairs

Every closed connected surface arises from a polygon by identifying its sides in pairs.  Such a
polygon is written as a word: its sides are read counterclockwise, two sides that are identified
have the same letter, and the letter is inverted where the side is run against its direction.  The
words of the classification of closed surfaces are

* `a a⁻¹` for the sphere,
* `a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_g b_g a_g⁻¹ b_g⁻¹` for the connected sum of `g ≥ 1` tori,
* `a₁ a₁ ⋯ a_g a_g` for the connected sum of `g ≥ 1` projective planes.

## Main definitions

* `Published3.PolygonScheme A`: a polygon with its sides identified in pairs, with letters in `A`.
* `Published3.PolygonScheme.Surface`: the closed surface that it gives.
* `Published3.PolygonScheme.sphere`, `Published3.PolygonScheme.orientable`,
  `Published3.PolygonScheme.nonorientable`: the polygons of the classification.
-/

namespace Published3

/-- A **polygon with its sides identified in pairs**, given by its word.  The sides are read
counterclockwise; `(a, true)` stands for the letter `a` and `(a, false)` for its inverse `a⁻¹`, as
in a free group.  Every letter that occurs names exactly two sides, which are identified: in the
same direction round the polygon if the letter occurs as `a ⋯ a`, in opposite directions if it
occurs as `a ⋯ a⁻¹`.

See more: standard notion (Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Definitions 5.1.1 and 5.2.4; Colin de Verdière, Computational topology of graphs on
surfaces, arXiv:1702.05358) -/
structure PolygonScheme (A : Type*) [DecidableEq A] where
  /-- The word of the polygon. -/
  word : List (A × Bool)
  /-- Every letter of the word occurs in it twice, counted with its inverse. -/
  count_letter : ∀ x ∈ word, (word.map Prod.fst).count x.1 = 2

namespace PolygonScheme

section Surface

variable {A : Type*} [DecidableEq A] (P : PolygonScheme A)

/-- The point at the time `t` of the side `r` of the polygon, when the side is run in the direction
of its letter.  The polygon is the closed unit disc, and its sides are arcs of equal length of the
boundary circle, beginning at the point `1`. -/
noncomputable def sidePoint (r : Fin P.word.length) (t : unitInterval) :
    Metric.closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp (2 * Real.pi * ((r : ℕ) + (if (P.word.get r).2 then (t : ℝ) else 1 - t)) /
    P.word.length), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩

/-- Two points of the polygon are identified directly: they are the points at the same time of two
sides with the same letter. -/
def Glued (x y : Metric.closedBall (0 : ℂ) 1) : Prop :=
  ∃ r s t, (P.word.get r).1 = (P.word.get s).1 ∧ x = P.sidePoint r t ∧ y = P.sidePoint s t

/-- The **closed surface of a polygon** with its sides identified in pairs: the quotient space of
the polygon, a closed disc, in which each side is glued to the side with the same letter.

See more: standard notion (Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Definitions 5.1.1 and 5.2.4; Colin de Verdière, Computational topology of graphs on
surfaces, arXiv:1702.05358)
Convention: a polygon without sides is a closed disc in which nothing is identified. -/
def Surface : Type :=
  Quot P.Glued

instance : TopologicalSpace P.Surface :=
  inferInstanceAs (TopologicalSpace (Quot P.Glued))

end Surface

/-- The **polygon of the sphere**, with two sides and the word `a a⁻¹`.

See more: standard notion (Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Definition 5.2.4; Colin de Verdière, Computational topology of graphs on surfaces,
arXiv:1702.05358) -/
def sphere : PolygonScheme Unit where
  word := [((), true), ((), false)]
  count_letter := by decide

/-- The **polygon of the closed orientable surface** of genus `g ≥ 1`, with `4g` sides and the word
`a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_g b_g a_g⁻¹ b_g⁻¹`; the letters are `a_i = (i, 0)` and `b_i = (i, 1)`.

See more: standard notion (Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Definitions 5.1.1 and 5.2.4; Colin de Verdière, Computational topology of graphs on
surfaces, arXiv:1702.05358)
Convention: for `g = 0` the word is empty; the sphere has the polygon `sphere`. -/
def orientable (g : ℕ) : PolygonScheme (Fin g × Fin 2) where
  word := (List.finRange g).flatMap fun i =>
    [((i, 0), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]
  count_letter := by
    rintro ⟨⟨i, j⟩, -⟩ -
    simp only [List.map_flatMap, List.count_flatMap, ← Fin.sum_univ_def]
    fin_cases j <;> simp [List.count_cons, Finset.sum_add_distrib]

/-- The **polygon of the closed nonorientable surface** with `g ≥ 1` crosscaps, with `2g` sides and
the word `a₁ a₁ ⋯ a_g a_g`.

See more: standard notion (Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Definitions 5.1.1 and 5.2.4; Colin de Verdière, Computational topology of graphs on
surfaces, arXiv:1702.05358)
Convention: for `g = 0` the word is empty. -/
def nonorientable (g : ℕ) : PolygonScheme (Fin g) where
  word := (List.finRange g).flatMap fun i => [(i, true), (i, true)]
  count_letter := by
    rintro ⟨i, -⟩ -
    simp [List.map_flatMap, List.count_flatMap, ← Fin.sum_univ_def, Function.comp_def,
      List.count_cons]

end PolygonScheme

end Published3
