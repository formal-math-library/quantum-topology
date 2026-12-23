/-
The local pictures of the framed skein relations.
-/
import Canon.Knot.Framed
import Canon.Lemmas.Links2.SkeinPicture
import Canon.Published2.StringTangle

/-!
# The local pictures of the skein relations

A skein relation is a linear relation between framed oriented links that are identical outside a
ball and differ inside it as its pictures do.  The pictures are string tangles.

## Main definitions

* `Published2.SkeinPicture.crossing s`: the picture of a crossing of sign `s`.
* `Published2.SkeinPicture.smoothing`: the picture of its smoothing.
* `Published2.SkeinPicture.Shows φ T L`: inside the ball `φ B` the framed link `L` is the tangle
  `T`.
* `Published2.SkeinPicture.AgreeOutside U L L'`: outside `U` the framed links `L` and `L'` are
  identical.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Published2.SkeinPicture

/-- The tangle of the cube with the two strings `γ` and `γ'`, both with the vertical framing. -/
private def ofStrands {γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsStrand γ) (h' : IsStrand γ')
    (hne : ∀ t, γ t ≠ γ' t) : StringTangle Skein.standardBall 2 where
  string := ![γ, γ']
  framing _ _ := Homfly.vertical
  contDiff_string i := (h.forall_pair h' i).contDiff
  contDiff_framing _ := contDiff_const
  string_injective i j _ _ _ _ hst := h.injective_pair h' hne i j hst
  linearIndependent i t _ := (h.forall_pair h' i).linearIndependent t
  string_mem_interior i t ht := mem_interior_standardBall ((h.forall_pair h' i).abs_lt t ht)
  string_mem i _ ht := (h.forall_pair h' i).mem_standardBall ht
  transverse i _ ht := (h.forall_pair h' i).transverse ht

/-- The picture of a **crossing** of sign `s`, which is the picture `L₊` of the oriented skein
relation for `s = 1` and `L₋` for `s = -1`.  One string runs along the first axis and the other one
along the second axis; seen from above, the first one is the upper one at a positive crossing and
the lower one at a negative crossing.

See more: morton-samuelson-homflypt-skein-algebra p.8
See more: ohtsuki-problems-invariants p.18
Convention: the ball is the cube `[-3, 3]³`; the blackboard framing is given by the vertical vector, and positive crossings obey the right-hand rule. -/
def crossing (s : ℤˣ) : StringTangle Skein.standardBall 2 :=
  ofStrands (γ := fun t => !₂[6 * t - 3, 0, (s : ℤ) * Skein.hill (6 * t - 3)])
    (γ' := fun t => !₂[0, 6 * t - 3, -(s : ℤ) * Skein.hill (6 * t - 3)])
    (isStrand_first (abs_unit_le s)) (isStrand_second ((abs_neg _).trans_le (abs_unit_le s)))
    (first_ne_second s)

/-- The picture of the **smoothing** of a crossing, the picture `L₀` of the oriented skein relation:
two strings in a horizontal plane, one from the beginning of the first axis to the end of the second
one, and one from the beginning of the second axis to the end of the first one.

See more: morton-samuelson-homflypt-skein-algebra p.8
See more: ohtsuki-problems-invariants p.18
Convention: as for the crossing. -/
def smoothing : StringTangle Skein.standardBall 2 :=
  ofStrands (γ := fun t => Homfly.smoothingArc 1 (6 * t - 3))
    (γ' := fun t => Homfly.smoothingArc (-1) (6 * t - 3))
    (isStrand_smoothingArc (by simp)) (isStrand_smoothingArc (by simp)) smoothingArc_ne

variable {B : Set (EuclideanSpace ℝ (Fin 3))} {k m n : ℕ}

/-- The points of a string tangle, each with the vectors that point along it in the direction of
its string and the vectors that lie on the side of its framing. -/
def tanglePoints (T : StringTangle B k) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i, Homfly.framedPointsOn (T.string i) (T.framing i) (Icc 0 1)

/-- The points of a framed link, each with the vectors that point along it in the direction of the
link and the vectors that lie on the side of its framing. -/
def linkPoints (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i, Homfly.framedPointsOn (L.toFun i) (L.framing i) univ

/-- The framed oriented link `L` **shows** the string tangle `T` in the ball `φ B`: it meets the
ball in the image of `T`, with the direction and the framing that `φ` and its derivative carry
over from `T`.

See more: morton-samuelson-homflypt-skein-algebra p.8
Convention: a framing counts up to positive multiples and multiples of the velocity; `φ B` is a ball where `φ` is an embedding of `B` as in `Skein.IsOrientedBall`. -/
def Shows (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T : StringTangle B k)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  linkPoints L ∩ Prod.fst ⁻¹' (φ '' B) =
    (fun q => (φ q.1, fderiv ℝ φ q.1 q.2.1, fderiv ℝ φ q.1 q.2.2)) '' tanglePoints T

/-- The framed oriented links `L` and `L'` are **identical outside** the set `U`: outside `U` they
have the same points, directions and framings.

See more: morton-samuelson-homflypt-skein-algebra p.8
See more: ohtsuki-problems-invariants p.18
Convention: the sources' `U` is a ball; a framing counts up to positive multiples and multiples of the velocity; the components need not correspond to each other. -/
def AgreeOutside (U : Set (EuclideanSpace ℝ (Fin 3)))
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  linkPoints L \ Prod.fst ⁻¹' U = linkPoints L' \ Prod.fst ⁻¹' U

end Published2.SkeinPicture
