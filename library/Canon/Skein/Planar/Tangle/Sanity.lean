/-
Tests for the pictures in the plane: boxes, annuli, curve systems, diagrams, tangles, networks.
-/
import Canon.Lemmas.Planar.Anticlockwise
import Canon.Lemmas.Planar.CircleArc
import Canon.Lemmas.Planar.CoherentUnique
import Canon.Lemmas.Planar.MultiplicationExchange
import Canon.Lemmas.Planar.MultiplicationInsertion
import Canon.Lemmas.Planar.MultiplicationTangle
import Canon.Lemmas.Planar.MultiplicationTwo
import Canon.Lemmas.Planar.ThreeDiscs
import Canon.Skein.Planar.Tangle
import Canon.Skein.Planar.Examples.Sanity
import Canon.Skein.Planar.PrincipalGraph.Sanity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Basic
import Mathlib.RingTheory.Complex
import Mathlib.Tactic

/-!
# Tests for the pictures in the plane behind planar algebras

The plane is `ℂ`, the point `(x, y)` being `x + y i`.

* `PlanarAlgebra.standardBox k` is the rectangle `[0, k + 1] × [0, 1]`: its four corners, points
  outside it, its interior, compactness and convexity, and the boxes grow with `k`.
* `PlanarAlgebra.standardBoxMark k` lists the `2 k` marked points, the label `ℓ` of the source
  being the index `ℓ - 1`: the values for `k = 1, 2, 3`, the general formulas `(ℓ, 1)` for the
  labels `ℓ ≤ k` and `(k + 1 - j, 0)` for the labels `k + j`, the marked points are distinct, lie
  on the upper and the lower edge and are not corners, the labels run from left to right on the
  upper edge and from right to left on the lower one, and the marked points with labels `ℓ` and
  `2 k + 1 - ℓ` lie one above the other.
* `PlanarAlgebra.annulus j k` is the rectangle `(j + 2) B_k - (1/2, 1/2)` with the interior of
  `B_j` removed, in these words and in coordinates: the box `B_j` lies in the interior of the
  rectangle, its boundary and its marked points lie in the annulus, its interior does not, the
  annulus is compact and not convex, and points of `A_{2,1}`.
* `PlanarAlgebra.annulusOuterMark j k` lists the marked points of the outer boundary: they are
  distinct points of the annulus on the upper and the lower edge of the outer rectangle, and the
  values for `A_{2,1}`.
* `PlanarAlgebra.IsOrientedDiffeo φ`: the identity, the translations and the multiplications by
  a non-zero complex number preserve the orientation, the complex conjugation does not;
  compositions and inverses.
* `PlanarAlgebra.CurveSystem`, with `CurveSystem.endpoint` and `CurveSystem.support`: the vertical
  diameter as a single arc, with its end points `-i` and `i`, and the round circle of radius
  `1 / 2` as a single closed curve, with their supports; end points are pairwise different points
  of the support, closed curves are traced once over a period, the support is compact; two
  crossing diameters, a curve whose curvature jumps and a curve with a cusp are not curves of a
  curve system, and a circle run twice is not a closed curve of one.
* `PlanarAlgebra.PlanarDiagram.disc` and `PlanarAlgebra.PlanarDiagram.complement`: the outer disc
  is the closed unit disc, the internal discs are disjoint compact subsets of the open unit disc;
  the complement is open and meets neither the strings nor the internal discs; the complements of
  the diameter diagram (the open disc without the diameter) and of the diagram with one internal
  disc of radius `1 / 2` (an open annulus).
* `PlanarAlgebra.PlanarTangle.strings T` lists the strings of a tangle in the unit disc: each is a
  compact connected curve in the closed disc, different strings are disjoint and together they
  are the curves of the tangle; a string does not enter an internal disc; an open string meets
  the marked points in its two end points and a closed string in none. The string of the
  diameter tangle `PlanarAlgebra.DiamCross.diamTangle` is the straight segment from `-i` to `i`,
  and the string of the round loop tangle `PlanarAlgebra.ExamplesSanity.loopTangle` is the circle
  of radius `1 / 2`.
* `PlanarAlgebra.PlanarNetwork`: a circle away from one `0`-box (`circleNetwork`), an arc joining
  the two marked points of one `1`-box (`arcNetwork`), and `b` separated `0`-boxes without
  curves (`squaresNetwork`); the curves end on the marked points, each marked point ends one
  arc, so `2 m` is the sum of the `2 k_i`, a box without arcs is a `0`-box, no curve meets a
  `0`-box, and the picture is compact.  Further: two caps on one `2`-box (`capNetwork`), half
  circles that meet its upper and its lower edge at right angles; an arc tangent to the edge
  of its box, a mirror image of a box and two boxes in one place do not occur.
* `PlanarAlgebra.PlanarNetwork.IsPositive N P`: around an anticlockwise circle the positive
  region is not the outer one, around a clockwise circle it is; the empty network is positive
  for the whole plane, a network with a box is not; the complement of a positive region in the
  regions is a shading too, and it is not positive; a network with a curve has only one
  coherent orientation.
* `PlanarAlgebra.LabelledPlanarNetwork L`: the arc network labelled by an element of `L 1`, two
  labellings of one network, the circle network with its `0`-box labelled from `L 0 = {x, y}`
  in exactly two ways; when `L 0` is empty the labels are those of the boxes of size `k ≥ 1`
  with `L k` nonempty and the `0`-boxes carry none; labelled networks with equal pictures and
  equal labels are equal, and without labels the labelled networks are the networks.
* `PlanarAlgebra.PlanarDiagram`: the diagram of the vertical diameter; the marked points of a
  disc lie on its boundary circle and different discs share none; the number of arcs is the sum
  of the colours of the discs; the strings lie in the closed unit disc and cross the unit
  circle where they end on it; the boundary of every disc is a smooth simple closed curve.
  Further examples: an internal disc of colour `0` and radius `1 / 2` without strings, and an
  internal disc of colour `1` with an arc joining its two marked points.  Every marked point is
  the end of exactly one arc, a diagram without arcs has colours `0`, and no closed string
  meets an internal disc.  A single marked point on a disc, an internal disc touching the outer
  circle, an arc tangent to the outer circle (an arc of a parabola through `i`), an arc that
  ends inside the picture, an internal disc taken twice, a closed string inside an internal
  disc and an outer disc of radius `1 / 2` do not occur.
* `PlanarAlgebra.PlanarTangle`, its shading and its stars: a tangle without strings and internal
  discs is all white or all black, and both occur, the source's two kinds of `0`-tangle; on the
  two sides of a diameter exactly one half disc is black; the diameter tangle black on the
  right has its star on the left, at the white region; a region is black or white as a whole,
  the black set lies in the open disc, the star of a disc lies on its boundary circle away from
  the marked points, and a disc of colour `0` has none.
* `PlanarAlgebra.PlanarTangle.IsOuterBlack`: the black and the white tangle without strings; the
  black annulus around an internal disc is black next to the boundary although the centre is
  not black; the round loop black inside is not; when the outer disc has colour `0` the region
  next to the boundary is black or white, never both, and being black there is an invariant of
  diffeomorphic tangles.
* `PlanarAlgebra.PlanarTangle.IsAnnular`: the closing tangle, annular from colour `1` to colour
  `0`, and the round hole are annular; no tangle without internal discs and no multiplication
  tangle is; being annular is invariant under diffeomorphism.
* `PlanarAlgebra.PlanarTangle.Equiv`: an equivalence relation; diffeomorphic tangles have the
  same number of internal discs and the same colours, and both or none of them have strings or
  black regions; the two shadings of the picture without strings are not diffeomorphic, and
  neither are the white tangles with one and with no internal disc; a tangle is diffeomorphic
  to each of its rotations (`rotateTangle`), so the tangle of the vertical diameter, black on
  the right, is diffeomorphic to a tangle of the horizontal diameter, black below; the
  multiplication tangle is not diffeomorphic to the multiplication tangle with its internal
  discs exchanged, and the two are different elements of the planar operad.
* `PlanarAlgebra.PlanarTangle.IsComposite`: the hole of the tangle with one internal disc is
  filled by the tangle without discs of the same shading, and by no tangle of the other
  shading, the source's rule for colour `0`; the index of the disc runs from `1` to the number
  of internal discs, the composite has `n + n' - 1` internal discs and the colour of the first
  tangle, the colours of the disc and of the inserted tangle agree, and diffeomorphic tangles
  have the same composites; a composite with strings: the diameter tangle inserted into the
  upper disc of the multiplication tangle gives a tangle with the lower disc alone and two
  strings, the upper string, the diameter and the middle string having become one.
* `PlanarAlgebra.PlanarOperad.IsComp`: the composition of classes is computed on any
  representatives; the class of the black annulus composed with the class of the black disc is
  the class of the black disc and not the class of the white disc, and for either shading the
  composite class is the only one (`isComp_holeTangle_iff`); no composite at the index `0`;
  the class of the multiplication tangle composed at its first input with the class of the
  diameter tangle is the class of a tangle with one internal disc and two strings, and every
  composite of these two classes has one internal disc and two strings.
* `PlanarAlgebra.LabelSet L`, for a family indexed by the positive integers as in the source:
  every `L k` embeds as the component of index `k`, different components are disjoint and
  cover the set of labels, maps from it are families of maps from the components; `L_1 = {x, y}`
  alone gives two labels, two equal one-point sets give two labels; a family indexed by `ℕ`
  with `L 0` empty has the labels of its restriction to the positive integers.
* The multiplication `1`-tangle `PlanarAlgebra.MulPicture.mulTangle`, a tangle with marked
  internal discs: its strings are three arcs of the imaginary axis, with their six end points;
  its discs `D₁` and `D₂` have radius `1 / 4` and centres `i / 2` and `-i / 2`, with their marked
  points; its complement is the open unit disc without the axis and the two discs, and has two
  regions; it is black on the right, not black all round the boundary, and the stars of its
  three discs are the left halves of their circles.
* `PlanarAlgebra.PlanarTangle.IsMultiplication`: `mulTangle` is a multiplication tangle of
  colour `1` and of no other colour; a multiplication tangle of colour `k` has exactly `k`
  strings between any two of its three discs and `3 k` strings in all, none of them closed,
  and it is not annular; with its internal discs
  exchanged (`mulTangleSwap`) the tangle is not a multiplication tangle, although it is a
  renumbering of one.  A multiplication tangle of colour `2`
  (`PlanarAlgebra.MulTwo.twoTangle false`): the same two discs, six strings on the imaginary
  axis and on the line `re z = 3 / 20`, black between the two lines; with the star of `D₁`
  moved to its other white interval (`PlanarAlgebra.MulTwo.twoTangle true`) the picture is not
  a multiplication tangle, is not diffeomorphic to the first and has another class in `T_2(L)`.
* `PlanarAlgebra.LabelledPlanarTangle` and `PlanarAlgebra.TangleClasses`: the multiplication
  tangle with `D₁` labelled `x` and `D₂` labelled `y`, for `L_1 = {x, y}` (`mulLabelled`): its
  four labellings are different and there is no other; a disc whose colour has no label cannot
  be labelled; the label of a disc is a label of the colour of that disc, not of the colour of
  the outer disc; in `T_1(L)` the exchange of the internal discs together with their labels
  gives the same element, and the four labellings give four elements; a tangle and its
  rotations give one element (`tangleClass_rotate`).  Without any labels the
  tangles without internal discs are still labelled tangles, and the only ones: the outer disc
  carries no label and every internal disc carries one, whereas a labelled planar network
  leaves the boxes whose size has no label unlabelled.  Tangles with labels only on the discs
  whose colour has a label are the labelled tangles over the family with one blank label in
  the colours without labels.
* The tangle `PlanarAlgebra.ThreeDiscs.threeDiscsTangle`, with three internal discs of colour
  `0` on the vertical axis and a circle around two of them, black inside the circle, and its
  classes in `PlanarAlgebra.TangleClasses` for boolean labels (`threeDiscsClass`): the class
  remembers the label of the disc outside the circle, so exchanging the labels of that disc
  and of a disc inside the circle changes the class.  In `T_0(L)` the tangles without strings
  and internal discs make up one class: the black one is not admitted.
-/

namespace PlanarAlgebra.TangleTests

open Set Complex PlanarAlgebra

/-! ### The standard box -/

/-- The standard `k`-box is the rectangle with sides `[0, k + 1]` and `[0, 1]`. -/
theorem standardBox_eq_reProdIm (k : ℕ) :
    standardBox k = Icc (0 : ℝ) (k + 1) ×ℂ Icc (0 : ℝ) 1 :=
  rfl

/-- Example. The four corners `(0, 0)`, `(k + 1, 0)`, `(k + 1, 1)` and `(0, 1)` of the standard
`k`-box belong to it. -/
theorem corners_mem_standardBox (k : ℕ) :
    (0 : ℂ) ∈ standardBox k ∧ (⟨k + 1, 0⟩ : ℂ) ∈ standardBox k ∧
      (⟨k + 1, 1⟩ : ℂ) ∈ standardBox k ∧ (⟨0, 1⟩ : ℂ) ∈ standardBox k := by
  have hk : (0 : ℝ) ≤ k + 1 := by positivity
  refine ⟨⟨⟨le_rfl, hk⟩, le_rfl, zero_le_one⟩, ⟨⟨hk, le_rfl⟩, le_rfl, zero_le_one⟩,
    ⟨⟨hk, le_rfl⟩, zero_le_one, le_rfl⟩, ⟨le_rfl, hk⟩, zero_le_one, le_rfl⟩

/-- Value. The point `(2, 1)` is a corner of the standard `1`-box. -/
theorem two_one_mem_standardBox_one : (⟨2, 1⟩ : ℂ) ∈ standardBox 1 := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num, le_rfl⟩
  norm_num

/-- Non-example. The point `(3, 1)` lies to the right of the standard `1`-box. -/
theorem three_one_notMem_standardBox_one : (⟨3, 1⟩ : ℂ) ∉ standardBox 1 := by
  rintro ⟨⟨-, h⟩, -⟩
  norm_num at h

/-- Non-example. The point `(1, 2)` lies above the standard `1`-box. -/
theorem one_two_notMem_standardBox_one : (⟨1, 2⟩ : ℂ) ∉ standardBox 1 := by
  rintro ⟨-, -, h⟩
  norm_num at h

/-- Non-example. Points to the left of, to the right of, below and above the standard `k`-box do
not belong to it. -/
theorem notMem_standardBox (k : ℕ) :
    (⟨-1, 0⟩ : ℂ) ∉ standardBox k ∧ (⟨k + 2, 0⟩ : ℂ) ∉ standardBox k ∧
      (⟨0, -1⟩ : ℂ) ∉ standardBox k ∧ (⟨0, 2⟩ : ℂ) ∉ standardBox k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨h, -⟩, -⟩
    norm_num at h
  · rintro ⟨⟨-, h⟩, -⟩
    have h' : (k : ℝ) + 2 ≤ k + 1 := h
    linarith
  · rintro ⟨-, h, -⟩
    norm_num at h
  · rintro ⟨-, -, h⟩
    norm_num at h

/-- Property. The standard `k`-box has width `k + 1` and height `1`: the differences of the
coordinates of two of its points are at most `k + 1` and `1`, and these values are attained. -/
theorem width_height_standardBox (k : ℕ) :
    (∀ z ∈ standardBox k, ∀ w ∈ standardBox k, z.re - w.re ≤ k + 1 ∧ z.im - w.im ≤ 1) ∧
      ∃ z ∈ standardBox k, ∃ w ∈ standardBox k, z.re - w.re = k + 1 ∧ z.im - w.im = 1 := by
  refine ⟨fun z hz w hw => ⟨?_, ?_⟩, ⟨k + 1, 1⟩, (corners_mem_standardBox k).2.2.1, 0,
    (corners_mem_standardBox k).1, by simp, by simp⟩
  · linarith [hz.1.2, hw.1.1]
  · linarith [hz.2.2, hw.2.1]

/-- Property. The interior of the standard `k`-box is the open rectangle with sides `(0, k + 1)`
and `(0, 1)`. -/
theorem interior_standardBox (k : ℕ) :
    interior (standardBox k) = {z : ℂ | z.re ∈ Ioo (0 : ℝ) (k + 1) ∧ z.im ∈ Ioo (0 : ℝ) 1} := by
  rw [standardBox_eq_reProdIm, interior_reProdIm, interior_Icc, interior_Icc]
  rfl

/-- Property. The standard `k`-box is compact. -/
theorem isCompact_standardBox (k : ℕ) : IsCompact (standardBox k) := by
  rw [standardBox_eq_reProdIm]
  exact isCompact_Icc.reProdIm isCompact_Icc

/-- Property. The standard `k`-box is convex. -/
theorem convex_standardBox (k : ℕ) : Convex ℝ (standardBox k) := by
  have h1 : Convex ℝ {z : ℂ | z.re ∈ Icc (0 : ℝ) (k + 1)} :=
    (convex_Icc (0 : ℝ) (k + 1)).is_linear_preimage reLm.isLinear
  have h2 : Convex ℝ {z : ℂ | z.im ∈ Icc (0 : ℝ) 1} :=
    (convex_Icc (0 : ℝ) 1).is_linear_preimage imLm.isLinear
  exact h1.inter h2

/-- Property. The standard boxes grow with `k`, and strictly so: the corner `(l + 1, 1)` of the
`l`-box does not belong to the `k`-box for `k < l`. -/
theorem standardBox_strictMono {k l : ℕ} (h : k < l) :
    standardBox k ⊆ standardBox l ∧ (⟨l + 1, 1⟩ : ℂ) ∉ standardBox k := by
  have h' : (k : ℝ) < l := by exact_mod_cast h
  refine ⟨fun z hz => ⟨⟨hz.1.1, hz.1.2.trans (by linarith)⟩, hz.2⟩, ?_⟩
  rintro ⟨⟨-, h1⟩, -⟩
  have h2 : (l : ℝ) + 1 ≤ k + 1 := h1
  linarith

/-! ### The marked points of the standard box -/

/-- Value. The standard `1`-box has the marked points `1 = (1, 1)` and `2 = (1, 0)`. -/
theorem standardBoxMark_one :
    standardBoxMark 1 0 = ⟨1, 1⟩ ∧ standardBoxMark 1 1 = ⟨1, 0⟩ := by
  refine ⟨?_, ?_⟩ <;> simp [standardBoxMark]

/-- Value. The standard `2`-box has the marked points `1 = (1, 1)`, `2 = (2, 1)`, `3 = (2, 0)`
and `4 = (1, 0)`. -/
theorem standardBoxMark_two :
    standardBoxMark 2 0 = ⟨1, 1⟩ ∧ standardBoxMark 2 1 = ⟨2, 1⟩ ∧
      standardBoxMark 2 2 = ⟨2, 0⟩ ∧ standardBoxMark 2 3 = ⟨1, 0⟩ := by
  refine ⟨by simp [standardBoxMark], ?_, by simp [standardBoxMark], by simp [standardBoxMark]⟩
  simp [standardBoxMark]
  norm_num

/-- Value. The third marked point of the standard `2`-box is `(2, 0)`: the labels continue from
right to left on the lower edge. -/
theorem standardBoxMark_two_two : standardBoxMark 2 2 = ⟨2, 0⟩ :=
  standardBoxMark_two.2.2.1

/-- Value. The standard `3`-box has the marked points `(1, 1)`, `(2, 1)`, `(3, 1)`, `(3, 0)`,
`(2, 0)` and `(1, 0)`, in this order. -/
theorem standardBoxMark_three :
    standardBoxMark 3 0 = ⟨1, 1⟩ ∧ standardBoxMark 3 1 = ⟨2, 1⟩ ∧ standardBoxMark 3 2 = ⟨3, 1⟩ ∧
      standardBoxMark 3 3 = ⟨3, 0⟩ ∧ standardBoxMark 3 4 = ⟨2, 0⟩ ∧
      standardBoxMark 3 5 = ⟨1, 0⟩ := by
  refine ⟨by simp [standardBoxMark], ?_, ?_, by simp [standardBoxMark], by simp [standardBoxMark],
    by simp [standardBoxMark]⟩
  · simp [standardBoxMark]
    norm_num
  · simp [standardBoxMark]
    norm_num

/-- Property. The marked point with the label `ℓ = i + 1 ≤ k` is `(ℓ, 1)`, on the upper edge. -/
theorem standardBoxMark_upper (k i : ℕ) (hi : i < k) :
    standardBoxMark k ⟨i, by omega⟩ = ⟨i + 1, 1⟩ := by
  simp [standardBoxMark, hi]

/-- Property. The marked point with the label `k + j`, where `j = i + 1 ≤ k`, is
`(k + 1 - j, 0) = (k - i, 0)`, on the lower edge. -/
theorem standardBoxMark_lower (k i : ℕ) (hi : i < k) :
    standardBoxMark k ⟨k + i, by omega⟩ = ⟨(k : ℝ) - i, 0⟩ := by
  have h : ((2 * k - (k + i) : ℕ) : ℝ) = (k : ℝ) - i := by
    rw [show 2 * k - (k + i) = k - i by omega, Nat.cast_sub hi.le]
  simp [standardBoxMark, h]

/-- Property. The coordinates of the marked points: the first `k` lie on the upper edge, the
others on the lower edge, and none of them is a corner of the box. -/
theorem standardBoxMark_re_im (k : ℕ) (i : Fin (2 * k)) :
    ((standardBoxMark k i).im = if (i : ℕ) < k then 1 else 0) ∧
      0 < (standardBoxMark k i).re ∧ (standardBoxMark k i).re < k + 1 := by
  by_cases hi : (i : ℕ) < k
  · have h := standardBoxMark_upper k i hi
    rw [Fin.eta] at h
    have h' : (i : ℝ) < k := by exact_mod_cast hi
    rw [h, if_pos hi]
    exact ⟨rfl, by positivity, by simpa using h'⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi)
    have hmk : m < k := by have := i.2; omega
    have h := standardBoxMark_lower k m hmk
    have hi' : i = ⟨k + m, by omega⟩ := Fin.ext hm
    have h' : (m : ℝ) < k := by exact_mod_cast hmk
    have h'' : (0 : ℝ) ≤ m := by positivity
    rw [hi', h, if_neg (by simp)]
    exact ⟨rfl, by simpa using h', by simp; linarith⟩

/-- Property. The marked points belong to the standard box and not to its interior: they lie on
its boundary. -/
theorem standardBoxMark_mem_frontier (k : ℕ) (i : Fin (2 * k)) :
    standardBoxMark k i ∈ frontier (standardBox k) := by
  obtain ⟨him, h0, h1⟩ := standardBoxMark_re_im k i
  have hmem : standardBoxMark k i ∈ standardBox k := by
    refine ⟨⟨h0.le, h1.le⟩, ?_⟩
    rw [him]
    split_ifs <;> simp
  refine ⟨subset_closure hmem, fun hint => ?_⟩
  rw [interior_standardBox] at hint
  obtain ⟨-, h2, h3⟩ := hint
  rw [him] at h2 h3
  split_ifs at h2 h3 <;> simp at h2 h3

/-- Property. The labels increase from left to right on the upper edge and continue from right
to left on the lower edge. -/
theorem standardBoxMark_re_lt (k : ℕ) (i i' : Fin (2 * k)) (h : i < i') :
    (i' < k → (standardBoxMark k i).re < (standardBoxMark k i').re) ∧
      (k ≤ i → (standardBoxMark k i').re < (standardBoxMark k i).re) := by
  have hlt : (i : ℕ) < i' := h
  refine ⟨fun hi' => ?_, fun hi => ?_⟩
  · have h1 := standardBoxMark_upper k i (by omega)
    have h2 := standardBoxMark_upper k i' hi'
    rw [Fin.eta] at h1 h2
    rw [h1, h2]
    have : (i : ℝ) < i' := by exact_mod_cast hlt
    simpa using this
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le (hi.trans hlt.le)
    have hmm : m < m' := by omega
    have h1 := standardBoxMark_lower k m (by have := i.2; omega)
    have h2 := standardBoxMark_lower k m' (by have := i'.2; omega)
    rw [show i = ⟨k + m, by have := i.2; omega⟩ from Fin.ext hm,
      show i' = ⟨k + m', by have := i'.2; omega⟩ from Fin.ext hm', h1, h2]
    have : (m : ℝ) < m' := by exact_mod_cast hmm
    simpa using this

/-- Property. The marked points are pairwise distinct, so there are `2 k` of them. -/
theorem standardBoxMark_injective (k : ℕ) : Function.Injective (standardBoxMark k) := by
  intro i i' h
  by_contra hne
  wlog hlt : i < i' generalizing i i'
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have him := congrArg Complex.im h
  rw [(standardBoxMark_re_im k i).1, (standardBoxMark_re_im k i').1] at him
  have hre := congrArg Complex.re h
  by_cases hi' : (i' : ℕ) < k
  · exact ((standardBoxMark_re_lt k i i' hlt).1 hi').ne hre
  · by_cases hi : (i : ℕ) < k
    · rw [if_pos hi, if_neg hi'] at him
      exact one_ne_zero him
    · exact ((standardBoxMark_re_lt k i i' hlt).2 (not_lt.1 hi)).ne hre.symm

/-- Property. The marked points with the labels `ℓ` and `2 k + 1 - ℓ` lie one above the other:
they are exchanged by the reflection in the line `y = 1 / 2`. -/
theorem standardBoxMark_rev (k : ℕ) (i : Fin (2 * k)) :
    standardBoxMark k i.rev = ⟨(standardBoxMark k i).re, 1 - (standardBoxMark k i).im⟩ := by
  have hi := i.2
  by_cases h : (i : ℕ) < k
  · have h1 := standardBoxMark_upper k i h
    rw [Fin.eta] at h1
    have h2 := standardBoxMark_lower k (k - 1 - i) (by omega)
    have hrev : i.rev = ⟨k + (k - 1 - i), by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    rw [hrev, h2, h1, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    apply Complex.ext <;> simp
    ring
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    have h1 := standardBoxMark_lower k m (by omega)
    have h2 := standardBoxMark_upper k (k - 1 - m) (by omega)
    have hrev : i.rev = ⟨k - 1 - m, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    rw [hrev, h2, show i = ⟨k + m, by omega⟩ from Fin.ext hm, h1, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    apply Complex.ext <;> simp
    ring

/-! ### The annulus -/

/-- The rectangle `(j + 2) B_k - (1/2, 1/2)`, the image of the standard `k`-box under the map
`p ↦ (j + 2) p - (1/2, 1/2)`, has the sides `[-1/2, (j + 2)(k + 1) - 1/2]` and
`[-1/2, j + 3/2]`. -/
theorem image_standardBox (j k : ℕ) :
    (fun p : ℂ => ((j : ℝ) + 2) • p - ⟨1 / 2, 1 / 2⟩) '' standardBox k =
      Icc (-1 / 2 : ℝ) ((j + 2) * (k + 1) - 1 / 2) ×ℂ Icc (-1 / 2 : ℝ) (j + 3 / 2) := by
  have hj : (0 : ℝ) < j + 2 := by positivity
  ext z
  constructor
  · rintro ⟨p, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [sub_re, smul_re, smul_eq_mul]
      nlinarith
    · simp only [sub_re, smul_re, smul_eq_mul]
      nlinarith
    · simp only [sub_im, smul_im, smul_eq_mul]
      nlinarith
    · simp only [sub_im, smul_im, smul_eq_mul]
      nlinarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨((j : ℝ) + 2)⁻¹ • (z + ⟨1 / 2, 1 / 2⟩), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp only [smul_re, add_re, smul_eq_mul]
      exact mul_nonneg (inv_pos.2 hj).le (by linarith)
    · simp only [smul_re, add_re, smul_eq_mul]
      rw [inv_mul_le_iff₀ hj]
      linarith
    · simp only [smul_im, add_im, smul_eq_mul]
      exact mul_nonneg (inv_pos.2 hj).le (by linarith)
    · simp only [smul_im, add_im, smul_eq_mul]
      rw [inv_mul_le_iff₀ hj]
      linarith
    · show ((j : ℝ) + 2) • ((j : ℝ) + 2)⁻¹ • (z + ⟨1 / 2, 1 / 2⟩) - ⟨1 / 2, 1 / 2⟩ = z
      rw [smul_inv_smul₀ hj.ne', add_sub_cancel_right]

/-- Property. The annulus `A_{j,k}` is the complement of the interior of `B_j` in the rectangle
`(j + 2) B_k - (1/2, 1/2)`, the image of `B_k` under the map `p ↦ (j + 2) p - (1/2, 1/2)`. -/
theorem annulus_eq_image_diff_interior (j k : ℕ) :
    annulus j k = (fun p : ℂ => ((j : ℝ) + 2) • p - ⟨1 / 2, 1 / 2⟩) '' standardBox k \
      interior (standardBox j) := by
  have hj : ((j : ℝ) + 2) ≠ 0 := by positivity
  have h : (fun p : ℂ => ((j : ℝ) + 2) • p - ⟨1 / 2, 1 / 2⟩) '' standardBox k =
      {z | ((j : ℝ) + 2)⁻¹ • (z + ⟨1 / 2, 1 / 2⟩) ∈ standardBox k} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      show ((j : ℝ) + 2)⁻¹ • (((j : ℝ) + 2) • p - ⟨1 / 2, 1 / 2⟩ + ⟨1 / 2, 1 / 2⟩) ∈ standardBox k
      rwa [sub_add_cancel, inv_smul_smul₀ hj]
    · intro hz
      refine ⟨_, hz, ?_⟩
      show ((j : ℝ) + 2) • ((j : ℝ) + 2)⁻¹ • (z + ⟨1 / 2, 1 / 2⟩) - ⟨1 / 2, 1 / 2⟩ = z
      rw [smul_inv_smul₀ hj, add_sub_cancel_right]
  rw [interior_standardBox, h]
  rfl

/-- Property. In coordinates: the annulus `A_{j,k}` consists of the points of the rectangle with
sides `[-1/2, (j + 2)(k + 1) - 1/2]` and `[-1/2, j + 3/2]` that do not lie in the open rectangle
with sides `(0, j + 1)` and `(0, 1)`. -/
theorem mem_annulus_iff (j k : ℕ) (z : ℂ) :
    z ∈ annulus j k ↔
      (z.re ∈ Icc (-1 / 2 : ℝ) ((j + 2) * (k + 1) - 1 / 2) ∧
        z.im ∈ Icc (-1 / 2 : ℝ) (j + 3 / 2)) ∧
      ¬(z.re ∈ Ioo (0 : ℝ) (j + 1) ∧ z.im ∈ Ioo (0 : ℝ) 1) := by
  rw [annulus_eq_image_diff_interior, image_standardBox, interior_standardBox]
  rfl

/-- Property. The standard `j`-box lies in the interior of the rectangle
`(j + 2) B_k - (1/2, 1/2)`, so that removing its interior leaves an annulus. -/
theorem standardBox_subset_interior_image (j k : ℕ) :
    standardBox j ⊆
      interior ((fun p : ℂ => ((j : ℝ) + 2) • p - ⟨1 / 2, 1 / 2⟩) '' standardBox k) := by
  rw [image_standardBox, interior_reProdIm, interior_Icc, interior_Icc]
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩
  have hj : (0 : ℝ) ≤ j := by positivity
  have hk : (0 : ℝ) ≤ k := by positivity
  refine ⟨⟨by linarith, ?_⟩, by linarith, by linarith⟩
  nlinarith

/-- Property. The annulus `A_{j,k}` together with the standard `j`-box fills the rectangle
`(j + 2) B_k - (1/2, 1/2)`. -/
theorem annulus_union_standardBox (j k : ℕ) :
    annulus j k ∪ standardBox j =
      (fun p : ℂ => ((j : ℝ) + 2) • p - ⟨1 / 2, 1 / 2⟩) '' standardBox k := by
  rw [annulus_eq_image_diff_interior]
  have h := (standardBox_subset_interior_image j k).trans interior_subset
  refine Subset.antisymm (union_subset sdiff_subset h) fun z hz => ?_
  by_cases hz' : z ∈ interior (standardBox j)
  · exact Or.inr (interior_subset hz')
  · exact Or.inl ⟨hz, hz'⟩

/-- Property. The boundary of the standard `j`-box lies in the annulus `A_{j,k}`: it is its
inner boundary. -/
theorem frontier_standardBox_subset_annulus (j k : ℕ) :
    frontier (standardBox j) ⊆ annulus j k := by
  intro z hz
  rw [annulus_eq_image_diff_interior]
  have hz' : z ∈ standardBox j := by
    have h := hz.1
    rwa [(isCompact_standardBox j).isClosed.closure_eq] at h
  exact ⟨interior_subset (standardBox_subset_interior_image j k hz'), hz.2⟩

/-- Non-example. No interior point of the standard `j`-box lies in the annulus `A_{j,k}`; for
instance the point `(1/2, 1/2)` does not. -/
theorem interior_standardBox_disjoint_annulus (j k : ℕ) :
    Disjoint (interior (standardBox j)) (annulus j k) ∧ (⟨1 / 2, 1 / 2⟩ : ℂ) ∉ annulus j k := by
  have hj : (0 : ℝ) ≤ j := by positivity
  refine ⟨?_, fun h => ?_⟩
  · rw [annulus_eq_image_diff_interior]
    exact disjoint_sdiff_right
  · rw [mem_annulus_iff] at h
    exact h.2 ⟨⟨by norm_num, by simp; linarith⟩, by norm_num, by norm_num⟩

/-- Property. The `2 j` marked points of the standard `j`-box lie in the annulus `A_{j,k}`: they
are the marked points of its inner boundary. -/
theorem standardBoxMark_mem_annulus (j k : ℕ) (i : Fin (2 * j)) :
    standardBoxMark j i ∈ annulus j k :=
  frontier_standardBox_subset_annulus j k (standardBoxMark_mem_frontier j i)

/-- Property. The annulus `A_{j,k}` is compact. -/
theorem isCompact_annulus (j k : ℕ) : IsCompact (annulus j k) := by
  rw [annulus_eq_image_diff_interior, image_standardBox]
  exact (isCompact_Icc.reProdIm isCompact_Icc).diff isOpen_interior

/-- Property. The annulus `A_{j,k}` has a hole: it is not convex, since the points
`(-1/2, 1/2)` and `(j + 3/2, 1/2)` to the left and to the right of the `j`-box belong to it and
their midpoint does not. -/
theorem not_convex_annulus (j k : ℕ) : ¬Convex ℝ (annulus j k) := by
  have hj : (0 : ℝ) ≤ j := by positivity
  have hk : (0 : ℝ) ≤ k := by positivity
  intro h
  have h1 : (⟨-1 / 2, 1 / 2⟩ : ℂ) ∈ annulus j k := by
    rw [mem_annulus_iff]
    refine ⟨⟨⟨le_rfl, ?_⟩, by norm_num, by simp; linarith⟩, fun h => ?_⟩
    · simp only
      nlinarith
    · have := h.1.1
      norm_num at this
  have h2 : (⟨j + 3 / 2, 1 / 2⟩ : ℂ) ∈ annulus j k := by
    rw [mem_annulus_iff]
    refine ⟨⟨⟨by simp; linarith, ?_⟩, by norm_num, by simp; linarith⟩, fun h => ?_⟩
    · simp only
      nlinarith
    · have := h.1.2
      simp only at this
      linarith
  have h3 := h h1 h2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [mem_annulus_iff] at h3
  refine h3.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith

/-- Value. The annulus `A_{2,1}` is the rectangle with sides `[-1/2, 15/2]` and `[-1/2, 7/2]`
without the open rectangle with sides `(0, 3)` and `(0, 1)`. -/
theorem mem_annulus_two_one_iff (z : ℂ) :
    z ∈ annulus 2 1 ↔ (z.re ∈ Icc (-1 / 2 : ℝ) (15 / 2) ∧ z.im ∈ Icc (-1 / 2 : ℝ) (7 / 2)) ∧
      ¬(z.re ∈ Ioo (0 : ℝ) 3 ∧ z.im ∈ Ioo (0 : ℝ) 1) := by
  rw [mem_annulus_iff]
  norm_num

/-- Value. The upper right corner `(15/2, 7/2)` of the outer rectangle belongs to `A_{2,1}`. -/
theorem upper_corner_mem_annulus_two_one : (⟨15 / 2, 7 / 2⟩ : ℂ) ∈ annulus 2 1 := by
  rw [mem_annulus_two_one_iff]
  norm_num

/-- Value. The lower left corner `(-1/2, -1/2)` of the outer rectangle belongs to `A_{2,1}`. -/
theorem lower_corner_mem_annulus_two_one : (⟨-1 / 2, -1 / 2⟩ : ℂ) ∈ annulus 2 1 := by
  rw [mem_annulus_two_one_iff]
  norm_num

/-- Value. The point `(3, 1/2)` on the right edge of the standard `2`-box belongs to
`A_{2,1}`: only the interior of the box is removed. -/
theorem three_half_mem_annulus_two_one : (⟨3, 1 / 2⟩ : ℂ) ∈ annulus 2 1 := by
  rw [mem_annulus_two_one_iff]
  norm_num

/-- Non-example. The point `(5/2, 1/2)` of the interior of the standard `2`-box does not belong
to `A_{2,1}`: the box removed is `B_2`, not `B_1`. -/
theorem five_half_notMem_annulus_two_one : (⟨5 / 2, 1 / 2⟩ : ℂ) ∉ annulus 2 1 := by
  rw [mem_annulus_two_one_iff]
  norm_num

/-- Non-example. The point `(8, 0)` lies to the right of `A_{2,1}`: the rectangle that is
scaled is `B_1`, not `B_2`. -/
theorem eight_zero_notMem_annulus_two_one : (⟨8, 0⟩ : ℂ) ∉ annulus 2 1 := by
  rw [mem_annulus_two_one_iff]
  norm_num

/-- Value. The annulus `A_{j,0}` lies in a square of side `j + 2`: it is this square without the
interior of the standard `j`-box. -/
theorem mem_annulus_zero_iff (j : ℕ) (z : ℂ) :
    z ∈ annulus j 0 ↔ (z.re ∈ Icc (-1 / 2 : ℝ) (j + 3 / 2) ∧ z.im ∈ Icc (-1 / 2 : ℝ) (j + 3 / 2)) ∧
      z ∉ interior (standardBox j) := by
  rw [mem_annulus_iff, interior_standardBox]
  have h : ((j : ℝ) + 2) * ((0 : ℕ) + 1) - 1 / 2 = j + 3 / 2 := by
    push_cast
    ring
  rw [h]
  rfl

/-! ### The marked points of the outer boundary -/

/-- Value. The two marked points of the outer boundary of `A_{2,1}` are `(7/2, 7/2)` and
`(7/2, -1/2)`. -/
theorem annulusOuterMark_two_one :
    annulusOuterMark 2 1 0 = ⟨7 / 2, 7 / 2⟩ ∧ annulusOuterMark 2 1 1 = ⟨7 / 2, -1 / 2⟩ := by
  rw [annulusOuterMark, annulusOuterMark, standardBoxMark_one.1, standardBoxMark_one.2]
  refine ⟨?_, ?_⟩ <;> apply Complex.ext <;> simp <;> norm_num

/-- Property. The coordinates of the marked points of the outer boundary: the first `k` lie on
the upper edge `y = j + 3/2` of the outer rectangle, the point with the label `ℓ = i + 1` at
`x = (j + 2) ℓ - 1/2`, and the others lie on its lower edge `y = -1/2`; none of them is a
corner. -/
theorem annulusOuterMark_re_im (j k : ℕ) (i : Fin (2 * k)) :
    ((annulusOuterMark j k i).im = if (i : ℕ) < k then (j : ℝ) + 3 / 2 else -1 / 2) ∧
      ((i : ℕ) < k → (annulusOuterMark j k i).re = ((j : ℝ) + 2) * (i + 1) - 1 / 2) ∧
      -1 / 2 < (annulusOuterMark j k i).re ∧
      (annulusOuterMark j k i).re < ((j : ℝ) + 2) * (k + 1) - 1 / 2 := by
  obtain ⟨him, h0, h1⟩ := standardBoxMark_re_im k i
  have hj : (0 : ℝ) < j + 2 := by positivity
  have hre : (annulusOuterMark j k i).re = ((j : ℝ) + 2) * (standardBoxMark k i).re - 1 / 2 := by
    simp [annulusOuterMark]
  have him' : (annulusOuterMark j k i).im = ((j : ℝ) + 2) * (standardBoxMark k i).im - 1 / 2 := by
    simp [annulusOuterMark]
  refine ⟨?_, fun hi => ?_, ?_, ?_⟩
  · rw [him', him]
    split_ifs <;> ring
  · have h := standardBoxMark_upper k i hi
    rw [Fin.eta] at h
    rw [hre, h]
  · rw [hre]
    nlinarith
  · rw [hre]
    nlinarith

/-- Property. The marked points of the outer boundary belong to the annulus `A_{j,k}`. -/
theorem annulusOuterMark_mem_annulus (j k : ℕ) (i : Fin (2 * k)) :
    annulusOuterMark j k i ∈ annulus j k := by
  obtain ⟨him, -, h0, h1⟩ := annulusOuterMark_re_im j k i
  have hj : (0 : ℝ) ≤ j := by positivity
  rw [mem_annulus_iff]
  refine ⟨⟨⟨h0.le, h1.le⟩, ?_⟩, fun h => ?_⟩
  · rw [him]
    split_ifs
    · exact ⟨by linarith, le_rfl⟩
    · exact ⟨le_rfl, by linarith⟩
  · have h2 := h.2
    rw [him] at h2
    split_ifs at h2
    · have := h2.2
      linarith
    · have := h2.1
      norm_num at this

/-- Property. The marked points of the outer boundary are pairwise distinct, so there are `2 k`
of them. -/
theorem annulusOuterMark_injective (j k : ℕ) : Function.Injective (annulusOuterMark j k) := by
  have hj : ((j : ℝ) + 2) ≠ 0 := by positivity
  intro i i' h
  apply standardBoxMark_injective k
  have h' : ((j : ℝ) + 2) • standardBoxMark k i = ((j : ℝ) + 2) • standardBoxMark k i' :=
    sub_left_injective h
  exact smul_right_injective ℂ hj h'

/-! ### Orientation-preserving diffeomorphisms of the plane -/

section OrientedDiffeo

open scoped ContDiff

/-- The identity of the plane preserves the orientation. -/
theorem isOrientedDiffeo_refl : IsOrientedDiffeo (Homeomorph.refl ℂ) := by
  refine ⟨contDiff_id, contDiff_id, fun z => ?_⟩
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ)) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
  rw [h, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact zero_lt_one

/-- A translation of the plane preserves the orientation. -/
theorem isOrientedDiffeo_addRight (c : ℂ) : IsOrientedDiffeo (Homeomorph.addRight c) := by
  refine ⟨contDiff_id.add contDiff_const, contDiff_id.add contDiff_const, fun z => ?_⟩
  have h : fderiv ℝ (⇑(Homeomorph.addRight c)) z = ContinuousLinearMap.id ℝ ℂ := by
    show fderiv ℝ (fun w : ℂ => w + c) z = _
    rw [fderiv_add_const]
    exact fderiv_id
  rw [h, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact zero_lt_one

/-- Multiplication by a non-zero complex number, a rotation followed by a scaling, preserves the
orientation: its Jacobian determinant is `|c|²`. -/
theorem isOrientedDiffeo_mulLeft₀ (c : ℂ) (hc : c ≠ 0) :
    IsOrientedDiffeo (Homeomorph.mulLeft₀ c hc) := by
  refine ⟨contDiff_const.mul contDiff_id, ?_, fun z => ?_⟩
  · rw [Homeomorph.mulLeft₀_symm_apply]
    exact contDiff_const.mul contDiff_id
  · have h : fderiv ℝ (⇑(Homeomorph.mulLeft₀ c hc)) z = ContinuousLinearMap.mul ℝ ℂ c :=
      (ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.fderiv
    have h' : ((ContinuousLinearMap.mul ℝ ℂ c : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = LinearMap.mul ℝ ℂ c :=
      rfl
    rw [h, h', ← Algebra.coe_lmul_eq_mul, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 hc

/-- The complex conjugation, a reflection of the plane, is a diffeomorphism that reverses the
orientation. -/
theorem not_isOrientedDiffeo_conj : ¬IsOrientedDiffeo Complex.conjCLE.toHomeomorph := by
  rintro ⟨-, -, h⟩
  have h0 := h 0
  have hf : fderiv ℝ (⇑Complex.conjCLE.toHomeomorph) 0 = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.fderiv
  have hl : ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      Complex.conjAe.toLinearEquiv.toLinearMap := rfl
  rw [hf, hl, Complex.det_conjAe] at h0
  norm_num at h0

/-- Orientation-preserving diffeomorphisms compose. -/
theorem isOrientedDiffeo_trans {φ ψ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ)
    (hψ : IsOrientedDiffeo ψ) : IsOrientedDiffeo (φ.trans ψ) := by
  refine ⟨hψ.1.comp hφ.1, hφ.2.1.comp hψ.2.1, fun z => ?_⟩
  have hd : fderiv ℝ (⇑(φ.trans ψ)) z = (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z) :=
    fderiv_comp z (hψ.1.differentiable (by simp) _) (hφ.1.differentiable (by simp) _)
  rw [hd, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos (hψ.2.2 _) (hφ.2.2 _)

/-- The inverse of an orientation-preserving diffeomorphism preserves the orientation. -/
theorem isOrientedDiffeo_symm {φ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ) :
    IsOrientedDiffeo φ.symm := by
  refine ⟨hφ.2.1, hφ.1, fun w => ?_⟩
  have hcomp : (fderiv ℝ φ (φ.symm w)).comp (fderiv ℝ φ.symm w) = ContinuousLinearMap.id ℝ ℂ := by
    have h1 : fderiv ℝ (⇑φ ∘ ⇑φ.symm) w = (fderiv ℝ φ (φ.symm w)).comp (fderiv ℝ φ.symm w) :=
      fderiv_comp w (hφ.1.differentiable (by simp) _) (hφ.2.1.differentiable (by simp) _)
    rw [← h1, show ⇑φ ∘ ⇑φ.symm = id from funext φ.apply_symm_apply]
    exact fderiv_id
  have hdet : LinearMap.det (fderiv ℝ φ (φ.symm w) : ℂ →ₗ[ℝ] ℂ) *
      LinearMap.det (fderiv ℝ φ.symm w : ℂ →ₗ[ℝ] ℂ) = 1 := by
    rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, hcomp,
      ContinuousLinearMap.coe_id, LinearMap.det_id]
  have hpos := hφ.2.2 (φ.symm w)
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith

end OrientedDiffeo

/-! ### Curve systems -/

section Curves

open Metric Filter Topology
open scoped ContDiff

/-- The two end points of the arcs of a curve system are pairwise different points. -/
theorem curveSystem_endpoint_injective (C : CurveSystem) : Function.Injective C.endpoint := by
  rintro ⟨a, e⟩ ⟨b, e'⟩ h
  have hmem : ∀ e : Bool, (bif e then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun e => by
    cases e <;> simp
  have hab : a = b := by
    by_contra hne
    have hd := C.disjoint (show (Sum.inl a : Fin C.m ⊕ Fin C.l) ≠ Sum.inl b from
      fun h => hne (Sum.inl_injective h))
    exact Set.disjoint_left.1 hd ⟨_, hmem e, rfl⟩ ⟨_, hmem e', h.symm⟩
  subst hab
  have ht := C.injOn_arc a (hmem e) (hmem e') h
  cases e <;> cases e' <;> simp_all

/-- A closed curve of a curve system returns to its starting point and is traced once over a
period. -/
theorem curveSystem_loop_closed (C : CurveSystem) (c : Fin C.l) :
    C.curve (.inr c) 1 = C.curve (.inr c) 0 ∧
      range (C.curve (.inr c)) = C.curve (.inr c) '' Icc 0 1 := by
  refine ⟨by simpa using C.periodic c 0, ?_⟩
  have h := (C.periodic c).image_Icc zero_lt_one 0
  rw [zero_add] at h
  exact h.symm

/-- The curves of a curve system are continuous. -/
theorem curveSystem_continuous (C : CurveSystem) (s : Fin C.m ⊕ Fin C.l) :
    Continuous (C.curve s) :=
  (C.smooth s).continuous

/-- The support of the vertical diameter is the segment from `-i` to `i`, and the support of the
round loop is the circle of radius `1 / 2`. -/
theorem support_diamCurves_loopCurves :
    DiamCross.diamCurves.support = segment ℝ (-I) I ∧
      ExamplesSanity.loopCurves.support = sphere 0 (1 / 2) := by
  refine ⟨?_, ExamplesSanity.loopCurves_support⟩
  rw [segment_eq_image]
  ext z
  simp only [CurveSystem.support, mem_iUnion]
  constructor
  · rintro ⟨a | c, t, ht, rfl⟩
    · refine ⟨t, ht, ?_⟩
      show _ = DiamCross.vseg (-1) 2 t
      apply Complex.ext
      · simp [DiamCross.vseg]
      · simp [DiamCross.vseg]; ring
    · exact c.elim0
  · rintro ⟨t, ht, rfl⟩
    refine ⟨.inl ⟨0, one_pos⟩, t, ht, ?_⟩
    show DiamCross.vseg (-1) 2 t = _
    apply Complex.ext
    · simp [DiamCross.vseg]
    · simp [DiamCross.vseg]; ring

/-- The vertical diameter is the one curve of a curve system with a single arc. -/
theorem exists_curveSystem_arc :
    ∃ C : CurveSystem, C.m = 1 ∧ C.l = 0 ∧ C.support = segment ℝ (-I) I := by
  exact ⟨DiamCross.diamCurves, rfl, rfl, support_diamCurves_loopCurves.1⟩

/-- The round circle of radius `1 / 2` is the one curve of a curve system with a single closed
curve. -/
theorem exists_curveSystem_loop :
    ∃ C : CurveSystem, C.m = 0 ∧ C.l = 1 ∧ C.support = sphere 0 (1 / 2) :=
  ⟨ExamplesSanity.loopCurves, rfl, rfl, ExamplesSanity.loopCurves_support⟩

/-- Two diameters that cross are not two arcs of a curve system. -/
theorem not_exists_curveSystem_cross :
    ¬∃ (C : CurveSystem) (a b : Fin C.m), a ≠ b ∧
      C.curve (.inl a) '' Icc 0 1 = segment ℝ (-I) I ∧
        C.curve (.inl b) '' Icc 0 1 = segment ℝ (-1) 1 := by
  rintro ⟨C, a, b, hab, ha, hb⟩
  have hd : Disjoint (C.curve (.inl a) '' Icc 0 1) (C.curve (.inl b) '' Icc 0 1) :=
    C.disjoint (show (Sum.inl a : Fin C.m ⊕ Fin C.l) ≠ Sum.inl b from
      fun h => hab (Sum.inl_injective h))
  rw [ha, hb] at hd
  have h0 : (0 : ℂ) ∈ segment ℝ (-I) I := by
    rw [segment_eq_image]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h0' : (0 : ℂ) ∈ segment ℝ (-1 : ℂ) 1 := by
    rw [segment_eq_image]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  exact Set.disjoint_left.1 hd h0 h0'

/-- The function `u ↦ u |u|` has the derivative `2 |u|`. -/
theorem hasDerivAt_mul_abs (u : ℝ) : HasDerivAt (fun u : ℝ => u * |u|) (2 * |u|) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have h1 : HasDerivAt (fun u : ℝ => u * |u|) (1 * |u| + u * -1) u :=
      (hasDerivAt_id' u).mul (hasDerivAt_abs_neg h)
    exact h1.congr_deriv (by rw [abs_of_neg h]; ring)
  · rw [hasDerivAt_iff_tendsto]
    have e : (fun x' : ℝ => ‖x' - 0‖⁻¹ * ‖x' * |x'| - 0 * |(0 : ℝ)| - (x' - 0) • (2 * |(0 : ℝ)|)‖) =
        fun x' : ℝ => |x'| := by
      funext x'
      rcases eq_or_ne x' 0 with rfl | hx
      · simp
      · simp only [sub_zero, abs_zero, mul_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_abs]
        field_simp
    rw [e]
    exact (continuous_abs.tendsto' 0 0 abs_zero)
  · have h1 : HasDerivAt (fun u : ℝ => u * |u|) (1 * |u| + u * 1) u :=
      (hasDerivAt_id' u).mul (hasDerivAt_abs_pos h)
    exact h1.congr_deriv (by rw [abs_of_pos h]; ring)

/-- A curve whose curvature jumps is not a curve of a curve system: the curve
`t ↦ (t - 1/2, (t - 1/2) |t - 1/2|)` has a continuous non-zero velocity, but it is not smooth. -/
theorem not_exists_curveSystem_corner :
    ¬∃ (C : CurveSystem) (s : Fin C.m ⊕ Fin C.l),
      C.curve s = fun t : ℝ => (⟨t - 1 / 2, (t - 1 / 2) * |t - 1 / 2|⟩ : ℂ) := by
  rintro ⟨C, s, h⟩
  have hs := C.smooth s
  rw [h] at hs
  have him : ContDiff ℝ ∞ (fun t : ℝ => (t - 1 / 2) * |t - 1 / 2|) :=
    Complex.imCLM.contDiff.comp hs
  have h2 : ContDiff ℝ ∞ (fun u : ℝ => u * |u|) := by
    have h' := him.comp (contDiff_id.add (contDiff_const (c := (1 / 2 : ℝ))))
    have e : (fun u : ℝ => u * |u|) =
        (fun t : ℝ => (t - 1 / 2) * |t - 1 / 2|) ∘ fun x : ℝ => id x + 1 / 2 := by
      funext u; simp
    rw [e]
    exact h'
  have hd : deriv (fun u : ℝ => u * |u|) = fun u => 2 * |u| :=
    funext fun u => (hasDerivAt_mul_abs u).deriv
  have h3 : ContDiff ℝ 1 (deriv fun u : ℝ => u * |u|) :=
    (contDiff_succ_iff_deriv.1 (h2.of_le (by norm_cast) : ContDiff ℝ (1 + 1) _)).2.2
  rw [hd] at h3
  have h4 : DifferentiableAt ℝ (fun u : ℝ => |u|) 0 := by
    have h5 := ((h3.differentiable (by norm_num)) 0).const_mul (1 / 2 : ℝ)
    have e : (fun u : ℝ => 1 / 2 * (2 * |u|)) = fun u : ℝ => |u| := by funext u; ring
    rwa [e] at h5
  exact not_differentiableAt_abs_zero h4

/-- A curve with a cusp is not a curve of a curve system: the semicubical parabola
`t ↦ ((t - 1/2)², (t - 1/2)³)` is smooth and injective, but its velocity vanishes at `t = 1/2`. -/
theorem not_exists_curveSystem_cusp :
    ¬∃ (C : CurveSystem) (s : Fin C.m ⊕ Fin C.l),
      C.curve s = fun t : ℝ => (⟨(t - 1 / 2) ^ 2, (t - 1 / 2) ^ 3⟩ : ℂ) := by
  rintro ⟨C, s, h⟩
  have hr := C.regular s (1 / 2)
  rw [h] at hr
  have h1 : HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 2) (2 * (1 / 2 - 1 / 2 : ℝ) ^ 1 * 1) (1 / 2) :=
    ((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).pow 2
  have h2 : HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 3) (3 * (1 / 2 - 1 / 2 : ℝ) ^ 2 * 1) (1 / 2) :=
    ((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).pow 3
  have h3 : HasDerivAt (fun t : ℝ => (((t - 1 / 2) ^ 2 : ℝ) : ℂ) + (((t - 1 / 2) ^ 3 : ℝ) : ℂ) * I)
      (((2 * (1 / 2 - 1 / 2 : ℝ) ^ 1 * 1 : ℝ) : ℂ) +
        ((3 * (1 / 2 - 1 / 2 : ℝ) ^ 2 * 1 : ℝ) : ℂ) * I) (1 / 2) :=
    h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)
  have e : (fun t : ℝ => (⟨(t - 1 / 2) ^ 2, (t - 1 / 2) ^ 3⟩ : ℂ)) =
      fun t : ℝ => (((t - 1 / 2) ^ 2 : ℝ) : ℂ) + (((t - 1 / 2) ^ 3 : ℝ) : ℂ) * I := by
    funext t
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [e, h3.deriv] at hr
  simp at hr

/-! ### End points of the arcs -/

/-- The arc `t ↦ (0, -1 + 2 t)` of a curve system starts at `-i` and ends at `i`. -/
theorem exists_endpoint_eq :
    ∃ (C : CurveSystem) (a : Fin C.m), (∀ t : ℝ, C.curve (.inl a) t = ⟨0, -1 + 2 * t⟩) ∧
      C.endpoint (a, false) = -I ∧ C.endpoint (a, true) = I := by
  refine ⟨DiamCross.diamCurves, ⟨0, one_pos⟩, fun t => rfl, ?_, ?_⟩
  · show DiamCross.vseg (-1) 2 0 = -I
    apply Complex.ext <;> simp [DiamCross.vseg]
  · show DiamCross.vseg (-1) 2 1 = I
    apply Complex.ext <;> simp [DiamCross.vseg]; norm_num

/-- The end points of an arc are its values at the parameters `0` and `1`. -/
theorem endpoint_false_true (C : CurveSystem) (a : Fin C.m) :
    C.endpoint (a, false) = C.curve (.inl a) 0 ∧ C.endpoint (a, true) = C.curve (.inl a) 1 :=
  ⟨rfl, rfl⟩

/-- The two end points of an arc are different. -/
theorem endpoint_false_ne_true (C : CurveSystem) (a : Fin C.m) :
    C.endpoint (a, false) ≠ C.endpoint (a, true) := fun h => by
  have := curveSystem_endpoint_injective C h
  simp at this

/-- The end points of the arcs lie on the curves. -/
theorem endpoint_mem_support (C : CurveSystem) (x : Fin C.m × Bool) :
    C.endpoint x ∈ C.support :=
  mem_iUnion.2 ⟨.inl x.1, bif x.2 then 1 else 0, by cases x.2 <;> simp, rfl⟩

/-! ### The support of a curve system -/

/-- The support of a curve system is compact. -/
theorem isCompact_support (C : CurveSystem) : IsCompact C.support :=
  isCompact_iUnion fun s => isCompact_Icc.image (C.smooth s).continuous

/-- The curve system without curves has empty support. -/
theorem support_eq_empty (C : CurveSystem) (hm : C.m = 0) (hl : C.l = 0) : C.support = ∅ := by
  rw [CurveSystem.support, iUnion_eq_empty]
  rintro (a | c)
  · exact (Fin.cast hm a).elim0
  · exact (Fin.cast hl c).elim0

end Curves

/-! ### The discs and the complement of a diagram -/

section Discs

open Metric

/-- The disc with index `0` is the closed unit disc. -/
theorem disc_zero (D : PlanarDiagram) : D.disc 0 = closedBall 0 1 := by
  rw [PlanarDiagram.disc, D.chart_zero]
  exact image_id _

/-- The internal discs lie in the open unit disc. -/
theorem disc_succ_subset_ball (D : PlanarDiagram) (i : Fin D.n) : D.disc i.succ ⊆ ball 0 1 :=
  D.inside i

/-- The internal discs are pairwise disjoint. -/
theorem pairwise_disjoint_disc_succ (D : PlanarDiagram) :
    Pairwise fun i j : Fin D.n => Disjoint (D.disc i.succ) (D.disc j.succ) :=
  D.disjoint

/-- A disc is compact, and it contains the image of the centre of the unit disc. -/
theorem isCompact_disc (D : PlanarDiagram) (i : Fin (D.n + 1)) :
    IsCompact (D.disc i) ∧ D.chart i 0 ∈ D.disc i :=
  ⟨(isCompact_closedBall 0 1).image (D.chart i).continuous,
    ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩

/-- The diagram with one internal disc of radius `1 / 2` about the centre: its internal disc. -/
theorem disc_roundDiagram_one :
    (ExamplesSanity.roundDiagram 1 le_rfl).disc 1 = closedBall 0 (1 / 2) := by
  ext z
  have h : (ExamplesSanity.roundDiagram 1 le_rfl).disc 1 =
      ExamplesSanity.half '' closedBall 0 1 := by
    simp [PlanarDiagram.disc, ExamplesSanity.roundDiagram]
  rw [h, ExamplesSanity.mem_half_image_iff, mem_closedBall_zero_iff]

/-- A diagram has the closed unit disc as its outer disc. -/
theorem exists_disc_zero_eq : ∃ D : PlanarDiagram, D.disc 0 = closedBall 0 1 :=
  ⟨DiamCross.diamDiagram, disc_zero _⟩

/-- A diagram may have the closed disc of radius `1 / 2` as an internal disc. -/
theorem exists_disc_eq_closedBall_half :
    ∃ (D : PlanarDiagram) (i : Fin (D.n + 1)), D.disc i = closedBall 0 (1 / 2) :=
  ⟨ExamplesSanity.roundDiagram 1 le_rfl, 1, disc_roundDiagram_one⟩

/-- The complement of a diagram is an open subset of the open unit disc. -/
theorem isOpen_complement (D : PlanarDiagram) : IsOpen D.complement ∧ D.complement ⊆ ball 0 1 := by
  refine ⟨?_, sdiff_subset⟩
  have hs : IsCompact D.curves.support :=
    isCompact_iUnion fun s => isCompact_Icc.image (D.curves.smooth s).continuous
  have hd : IsClosed (⋃ i : Fin D.n, D.disc i.succ) :=
    isClosed_iUnion_of_finite fun i => (isCompact_disc D i.succ).1.isClosed
  exact isOpen_ball.sdiff (hs.isClosed.union hd)

/-- The complement of a diagram meets neither the strings nor the internal discs. -/
theorem disjoint_complement (D : PlanarDiagram) :
    Disjoint D.complement D.curves.support ∧ ∀ i : Fin D.n, Disjoint D.complement (D.disc i.succ) :=
  ⟨Set.disjoint_left.2 fun _ hz hs => hz.2 (Or.inl hs),
    fun i => Set.disjoint_left.2 fun _ hz hd => hz.2 (Or.inr (mem_iUnion.2 ⟨i, hd⟩))⟩

/-- The diagram without internal discs whose one string is the vertical diameter: the complement
is the open unit disc without the diameter. -/
theorem exists_complement_eq_re_ne_zero :
    ∃ D : PlanarDiagram, D.n = 0 ∧ D.complement = ball 0 1 ∩ {z | z.re ≠ 0} :=
  ⟨DiamCross.diamDiagram, rfl, DiamCross.diamDiagram_complement⟩

/-- The diagram without strings with one internal disc of radius `1 / 2`: the complement is the
open annulus between the two circles. -/
theorem exists_complement_eq_annulus :
    ∃ D : PlanarDiagram, D.curves.m = 0 ∧ D.curves.l = 0 ∧
      D.complement = {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} :=
  ⟨ExamplesSanity.roundDiagram 1 le_rfl, rfl, rfl, ExamplesSanity.roundDiagram_one_complement⟩

/-- The diagram without internal discs whose one string is the round loop of radius `1 / 2`: the
centre lies in the complement and the point `1 / 2` of the loop does not. -/
theorem zero_mem_complement_loopDiagram :
    (0 : ℂ) ∈ ExamplesSanity.loopDiagram.complement ∧
      (1 / 2 : ℂ) ∉ ExamplesSanity.loopDiagram.complement := by
  rw [ExamplesSanity.mem_loopDiagram_complement, ExamplesSanity.mem_loopDiagram_complement]
  constructor
  · norm_num
  · rintro ⟨-, h⟩
    exact h (by norm_num)

end Discs

/-! ### Strings of a planar tangle -/

section Strings

open Metric

/-- A string is the image of the unit interval under a continuous curve: it is compact. -/
theorem isCompact_strings (T : PlanarTangle)
    (s : Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l) : IsCompact (T.strings s) :=
  isCompact_Icc.image (T.diagram.curves.smooth s).continuous

/-- A string is a connected curve. -/
theorem isConnected_strings (T : PlanarTangle)
    (s : Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l) : _root_.IsConnected (T.strings s) :=
  (isConnected_Icc zero_le_one).image _ (T.diagram.curves.smooth s).continuous.continuousOn

/-- The strings of a tangle are pairwise disjoint. -/
theorem pairwise_disjoint_strings (T : PlanarTangle) :
    Pairwise (Function.onFun Disjoint T.strings) :=
  T.diagram.curves.disjoint

/-- The strings of a tangle make up the curves of the tangle. -/
theorem iUnion_strings (T : PlanarTangle) : ⋃ s, T.strings s = T.diagram.curves.support :=
  rfl

/-- Different indices give different strings. -/
theorem strings_injective (T : PlanarTangle) : Function.Injective T.strings := by
  intro s s' h
  by_contra hne
  have hd := T.diagram.curves.disjoint hne
  have h0 : T.diagram.curves.curve s 0 ∈ T.diagram.curves.curve s '' Icc 0 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact Set.disjoint_left.1 hd h0 (by
    have : T.strings s = T.strings s' := h
    unfold PlanarTangle.strings at this
    rw [← this]; exact h0)

/-- The two end points of an open string lie on it. -/
theorem endpoint_mem_strings (T : PlanarTangle) (a : Fin T.diagram.curves.m) (b : Bool) :
    T.diagram.curves.endpoint (a, b) ∈ T.strings (.inl a) :=
  ⟨bif b then 1 else 0, by cases b <;> simp, rfl⟩

/-- A string lies in the closed unit disc. -/
theorem strings_subset_closedBall (T : PlanarTangle)
    (s : Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l) : T.strings s ⊆ closedBall 0 1 := by
  intro z hz
  have hsupp : z ∈ T.diagram.curves.support := mem_iUnion.2 ⟨s, hz⟩
  by_cases he : z ∈ range T.diagram.curves.endpoint
  · obtain ⟨x, rfl⟩ := he
    obtain ⟨i, hi⟩ := T.diagram.ends.mapsTo (mem_univ x)
    obtain ⟨w, hw, hwz⟩ := T.diagram.marks_sub i hi
    rw [← hwz]
    induction i using Fin.cases with
    | zero =>
      rw [T.diagram.chart_zero]
      exact sphere_subset_closedBall hw
    | succ j =>
      exact ball_subset_closedBall
        (T.diagram.inside j ⟨w, sphere_subset_closedBall hw, rfl⟩)
  · exact ball_subset_closedBall (T.diagram.interior ⟨hsupp, he⟩).1

/-- No string enters the interior of an internal disc. -/
theorem disjoint_strings_interior_disc (T : PlanarTangle)
    (s : Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l) (i : Fin T.diagram.n) :
    Disjoint (T.strings s) (T.diagram.chart i.succ '' ball 0 1) := by
  rw [Set.disjoint_left]
  rintro z hz ⟨w, hw, hwz⟩
  have hsupp : z ∈ T.diagram.curves.support := mem_iUnion.2 ⟨s, hz⟩
  have hdisc : z ∈ T.diagram.chart i.succ '' closedBall 0 1 :=
    ⟨w, ball_subset_closedBall hw, hwz⟩
  by_cases he : z ∈ range T.diagram.curves.endpoint
  · obtain ⟨x, rfl⟩ := he
    obtain ⟨k, hk⟩ := T.diagram.ends.mapsTo (mem_univ x)
    obtain ⟨v, hv, hvz⟩ := T.diagram.marks_sub k hk
    induction k using Fin.cases with
    | zero =>
      rw [T.diagram.chart_zero] at hvz
      have h1 := T.diagram.inside i hdisc
      rw [← hvz] at h1
      rw [mem_sphere_zero_iff_norm] at hv
      rw [mem_ball_zero_iff] at h1
      change ‖v‖ < 1 at h1
      rw [hv] at h1
      exact lt_irrefl 1 h1
    | succ j =>
      by_cases hij : i = j
      · subst hij
        have hvw : v = w := (T.diagram.chart i.succ).injective (hvz.trans hwz.symm)
        rw [hvw, mem_sphere_zero_iff_norm] at hv
        rw [mem_ball_zero_iff, hv] at hw
        exact lt_irrefl 1 hw
      · exact Set.disjoint_left.1 (T.diagram.disjoint hij) hdisc
          ⟨v, sphere_subset_closedBall hv, hvz⟩
  · exact (T.diagram.interior ⟨hsupp, he⟩).2 (mem_iUnion.2 ⟨i, hdisc⟩)

/-- An open string meets the marked points of the tangle exactly in its two end points. -/
theorem strings_inl_inter_marks (T : PlanarTangle) (a : Fin T.diagram.curves.m) :
    T.strings (.inl a) ∩ {p | ∃ i, p ∈ T.diagram.marks i} =
      {T.diagram.curves.endpoint (a, false), T.diagram.curves.endpoint (a, true)} := by
  ext z
  constructor
  · rintro ⟨hz, hm⟩
    obtain ⟨⟨b, e⟩, -, rfl⟩ := T.diagram.ends.surjOn hm
    have hba : b = a := by
      by_contra hne
      have hd := T.diagram.curves.disjoint
        (show (Sum.inl b : Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l) ≠ Sum.inl a from
          fun h => hne (Sum.inl_injective h))
      exact Set.disjoint_left.1 hd (endpoint_mem_strings T b e) hz
    subst hba
    cases e
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨endpoint_mem_strings T a false, T.diagram.ends.mapsTo (mem_univ _)⟩
    · exact ⟨endpoint_mem_strings T a true, T.diagram.ends.mapsTo (mem_univ _)⟩

/-- A closed string contains no marked point of the tangle. -/
theorem disjoint_strings_inr_marks (T : PlanarTangle) (c : Fin T.diagram.curves.l) :
    Disjoint (T.strings (.inr c)) {p | ∃ i, p ∈ T.diagram.marks i} := by
  rw [Set.disjoint_left]
  intro z hz hm
  obtain ⟨⟨b, e⟩, -, rfl⟩ := T.diagram.ends.surjOn hm
  exact Set.disjoint_left.1 (T.diagram.curves.disjoint
    (show (Sum.inl b : Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l) ≠ Sum.inr c from
      Sum.inl_ne_inr)) (endpoint_mem_strings T b e) hz

/-- The string of the diameter tangle is the vertical diameter, a straight-line string. -/
theorem strings_diamTangle :
    DiamCross.diamTangle.strings (.inl ⟨0, one_pos⟩) = segment ℝ (-I) I := by
  rw [segment_eq_image]
  refine image_congr fun t _ => ?_
  show DiamCross.vseg (-1) 2 t = _
  apply Complex.ext
  · simp [DiamCross.vseg]
  · simp [DiamCross.vseg]; ring

/-- The string of the round loop tangle is the circle of radius `1 / 2`, a closed string. -/
theorem strings_loopTangle :
    ExamplesSanity.loopTangle.strings (.inr ⟨0, one_pos⟩) = sphere 0 (1 / 2) := by
  rw [← ExamplesSanity.loopCurves_support]
  refine Subset.antisymm (fun z hz => mem_iUnion.2 ⟨_, hz⟩) fun z hz => ?_
  obtain ⟨s, hs⟩ := mem_iUnion.1 hz
  rcases s with a | c
  · exact a.elim0
  · have hc : c = ⟨0, one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 c.isLt)
    rwa [hc] at hs

/-- A vertical straight line between two marked points is a string of a tangle. -/
theorem exists_strings_eq_segment :
    ∃ (T : PlanarTangle) (a : Fin T.diagram.curves.m), T.strings (.inl a) = segment ℝ (-I) I :=
  ⟨DiamCross.diamTangle, ⟨0, one_pos⟩, strings_diamTangle⟩

/-- A closed loop is a string of a tangle. -/
theorem exists_strings_eq_sphere :
    ∃ (T : PlanarTangle) (c : Fin T.diagram.curves.l), T.strings (.inr c) = sphere 0 (1 / 2) :=
  ⟨ExamplesSanity.loopTangle, ⟨0, one_pos⟩, strings_loopTangle⟩

/-- The centre of the disc lies on the diameter; the point `1 / 2` does not. -/
theorem zero_mem_strings_diamTangle :
    (0 : ℂ) ∈ DiamCross.diamTangle.strings (.inl ⟨0, one_pos⟩) ∧
      (1 / 2 : ℂ) ∉ DiamCross.diamTangle.strings (.inl ⟨0, one_pos⟩) := by
  rw [strings_diamTangle]
  refine ⟨?_, ?_⟩
  · rw [segment_eq_image]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · rw [segment_eq_image]
    rintro ⟨t, -, ht⟩
    have := congrArg Complex.re ht
    simp at this

/-- The centre of the disc does not lie on the round loop; the point `1 / 2` does. -/
theorem half_mem_strings_loopTangle :
    (1 / 2 : ℂ) ∈ ExamplesSanity.loopTangle.strings (.inr ⟨0, one_pos⟩) ∧
      (0 : ℂ) ∉ ExamplesSanity.loopTangle.strings (.inr ⟨0, one_pos⟩) := by
  rw [strings_loopTangle]
  constructor <;> simp

end Strings

/-! ### Planar networks, their shadings and their labellings -/

section Networks

open Metric Filter Topology PlanarCurve
open scoped ContDiff Real

/-- Example. The curve system without curves. -/
noncomputable def emptySystem : CurveSystem where
  m := 0
  l := 0
  curve := fun _ _ => 0
  smooth := fun s => s.elim Fin.elim0 Fin.elim0
  regular := fun s => s.elim Fin.elim0 Fin.elim0
  injOn_arc := fun a => a.elim0
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := fun s => s.elim Fin.elim0 Fin.elim0

/-- Example. The curve system made of one circle with centre `c` and radius `ρ`, run
anticlockwise when `w = 2π` and clockwise when `w = -2π`. -/
noncomputable def circleSystem (c : ℂ) (ρ w : ℝ) (hρ : 0 < ρ) (hw : w = 2 * π ∨ w = -(2 * π)) :
    CurveSystem where
  m := 0
  l := 1
  curve := fun _ => circleArc c ρ 0 w
  smooth := fun _ => contDiff_circleArc c ρ 0 w
  regular := fun _ => deriv_circleArc_ne_zero c 0 hρ.ne' (by
    rcases hw with h | h <;> rw [h] <;> simp [Real.pi_ne_zero])
  injOn_arc := fun a => a.elim0
  periodic := fun _ => by
    rcases hw with h | h <;> rw [h]
    · exact circleArc_periodic c ρ 0
    · exact circleArc_periodic_neg c ρ 0
  injOn_loop := fun _ => injOn_circleArc_Ico c 0 hρ.ne' (by
    rcases hw with h | h <;> rw [h] <;> simp [Real.pi_ne_zero]) (by
    rcases hw with h | h <;> rw [h] <;> simp [abs_of_pos Real.pi_pos])
  disjoint := by
    rintro (a | a) (a' | a') h
    · exact a.elim0
    · exact a.elim0
    · exact a'.elim0
    · exact absurd (congrArg Sum.inr (Subsingleton.elim a a')) h

/-- Example. The curve system made of one arc, from `(1, 1)` to `(1, 0)` around the circle of
radius `1` with centre `(1 - √3/2, 1/2)`. -/
noncomputable def arcSystem : CurveSystem where
  m := 1
  l := 0
  curve := fun _ => boxArc
  smooth := fun _ => contDiff_circleArc _ _ _ _
  regular := fun _ => deriv_circleArc_ne_zero _ _ one_ne_zero (by positivity)
  injOn_arc := fun _ => injOn_circleArc_Icc _ _ one_ne_zero (by positivity) (by
    rw [abs_of_pos (by positivity)]
    nlinarith [Real.pi_pos])
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := by
    rintro (a | a) (a' | a') h
    · exact absurd (congrArg Sum.inl (Subsingleton.elim a a')) h
    · exact a'.elim0
    · exact a.elim0
    · exact a.elim0

/-- Value. The curves of a circle system cover exactly the circle. -/
theorem support_circleSystem (c : ℂ) (ρ w : ℝ) (hρ : 0 < ρ) (hw : w = 2 * π ∨ w = -(2 * π)) :
    (circleSystem c ρ w hρ hw).support = sphere c ρ := by
  have hs : (circleSystem c ρ w hρ hw).support = circleArc c ρ 0 w '' Icc 0 1 := by
    apply Subset.antisymm
    · exact iUnion_subset fun _ => Subset.rfl
    · exact subset_iUnion (fun _ : Fin 0 ⊕ Fin 1 => circleArc c ρ 0 w '' Icc 0 1) (Sum.inr 0)
  rw [hs]
  rcases hw with rfl | rfl
  · exact image_circleArc_Icc c 0 hρ.le
  · exact image_circleArc_neg_Icc c 0 hρ.le

/-- Example. For every circle there is a curve system made of one closed curve that covers
exactly that circle. -/
theorem exists_curveSystem_circle (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : CurveSystem, C.m = 0 ∧ C.l = 1 ∧ C.support = sphere c ρ :=
  ⟨circleSystem c ρ (2 * π) hρ (Or.inl rfl), rfl, rfl, support_circleSystem c ρ _ hρ _⟩

/-- Not a curve system: a closed curve is traced once over a period.  The circle of radius
`1 / 2` run twice is not a closed curve of any curve system. -/
theorem not_exists_curveSystem_double_cover :
    ¬∃ (C : CurveSystem) (c : Fin C.l), C.curve (.inr c) = circleArc 0 (1 / 2) 0 (4 * π) := by
  rintro ⟨C, c, h⟩
  have hinj := C.injOn_loop c
  rw [h] at hinj
  have h0 : (0 : ℝ) = 1 / 2 := hinj ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
    ((circleArc_eq_iff 0 0 (by norm_num)).2 ⟨-1, by push_cast; ring⟩)
  norm_num at h0

/-- Value. The curve system without curves covers nothing. -/
theorem support_emptySystem : emptySystem.support = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨s, -⟩ := mem_iUnion.1 hz
  exact s.elim Fin.elim0 Fin.elim0

/-- Value. The arc of the arc system starts at `(1, 1)` and ends at `(1, 0)`. -/
theorem endpoint_arcSystem (a : Fin arcSystem.m) :
    arcSystem.endpoint (a, false) = ⟨1, 1⟩ ∧ arcSystem.endpoint (a, true) = ⟨1, 0⟩ :=
  ⟨boxArc_zero, boxArc_one⟩


/-- Example. The curve system made of one arc from `(1, 1)` to `(1, 0)` along the circle of
radius `1` around `(1 - √3/2, 1/2)`: the arc starts at the parameter `0` and ends at `1`. -/
theorem exists_curveSystem_boxArc :
    ∃ C : CurveSystem, C.m = 1 ∧ (C.curve = fun _ => boxArc) ∧
      ∀ a, C.endpoint (a, false) = ⟨1, 1⟩ ∧ C.endpoint (a, true) = ⟨1, 0⟩ :=
  ⟨arcSystem, rfl, rfl, fun _ => ⟨boxArc_zero, boxArc_one⟩⟩

/-! ### Planar networks -/

/-- The standard box is closed. -/
theorem isClosed_standardBox (k : ℕ) : IsClosed (standardBox k) :=
  (isCompact_standardBox k).isClosed

/-- Value. The union of the boxes of a network with one box, placed by the identity, is the
standard box. -/
theorem boxUnion_refl (k : ℕ) :
    boxUnion (fun _ : Fin 1 => k) (fun _ => Homeomorph.refl ℂ) = standardBox k := by
  apply Subset.antisymm
  · refine iUnion_subset fun _ => ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  · intro z hz
    exact mem_iUnion.2 ⟨0, z, hz, rfl⟩

/-- The unit square lies inside the circle of radius `2` around its centre. -/
theorem standardBox_zero_subset_ball : standardBox 0 ⊆ ball (⟨1 / 2, 1 / 2⟩ : ℂ) 2 := by
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩
  rw [Nat.cast_zero, zero_add] at h2
  rw [mem_ball, dist_eq_norm]
  have h := Complex.norm_le_abs_re_add_abs_im (z - ⟨1 / 2, 1 / 2⟩)
  have hre : |(z - (⟨1 / 2, 1 / 2⟩ : ℂ)).re| ≤ 1 / 2 := by
    rw [sub_re, abs_le]
    constructor <;> linarith
  have him : |(z - (⟨1 / 2, 1 / 2⟩ : ℂ)).im| ≤ 1 / 2 := by
    rw [sub_im, abs_le]
    constructor <;> linarith
  linarith

/-- An anticlockwise circle around a closed set: the orientation whose positive part is the
inside of the circle, without the closed set, is coherent. -/
theorem isCoherent_circleSystem_inside (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) {B : Set ℂ}
    (hB : IsClosed B) (hBs : B ⊆ ball c ρ) :
    (circleSystem c ρ (2 * π) hρ (Or.inl rfl)).IsCoherent B (ball c ρ \ B) := by
  have hsupp := support_circleSystem c ρ (2 * π) hρ (Or.inl rfl)
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨hz, hzB⟩ (h | h)
    · rw [hsupp] at h
      exact (mem_ball.1 hz).ne (mem_sphere.1 h)
    · exact hzB h
  · intro x hx y hy
    refine ⟨connectedComponentIn_subset_ball (K := _ ∪ B) ?_ hx.1 hy, fun hyB => ?_⟩
    · rw [hsupp]
      exact subset_union_left
    · exact connectedComponentIn_subset _ _ hy (Or.inr hyB)
  · rintro (a | a) t - -
    · exact a.elim0
    · have hnot : circleArc c ρ 0 (2 * π) t ∉ B := fun h => by
        have h1 := mem_ball.1 (hBs h)
        have h2 := circleArc_mem_sphere c ρ 0 (2 * π) t
        rw [abs_of_pos hρ, mem_sphere] at h2
        exact h1.ne h2
      filter_upwards [eventually_circleArc_sides c 0 hρ Real.two_pi_pos hB hnot] with r hr
      refine ⟨hr.1, ?_, fun h => hr.2.1 (ball_subset_closedBall h.1)⟩
      rintro (h | h)
      · rw [hsupp] at h
        exact hr.2.1 (sphere_subset_closedBall h)
      · exact hr.2.2 h

/-- A clockwise circle around a closed set: the orientation whose positive part is the outside
of the circle is coherent. -/
theorem isCoherent_circleSystem_outside (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) {B : Set ℂ}
    (hB : IsClosed B) (hBs : B ⊆ ball c ρ) :
    (circleSystem c ρ (-(2 * π)) hρ (Or.inr rfl)).IsCoherent B (closedBall c ρ)ᶜ := by
  have hsupp := support_circleSystem c ρ (-(2 * π)) hρ (Or.inr rfl)
  refine ⟨?_, ?_, ?_⟩
  · rintro z hz (h | h)
    · rw [hsupp] at h
      exact hz (sphere_subset_closedBall h)
    · exact hz (ball_subset_closedBall (hBs h))
  · intro x hx
    refine connectedComponentIn_subset_compl_closedBall (K := _ ∪ B) ?_ hx
    rw [hsupp]
    exact subset_union_left
  · rintro (a | a) t - -
    · exact a.elim0
    · have hnot : circleArc c ρ 0 (-(2 * π)) t ∉ B := fun h => by
        have h1 := mem_ball.1 (hBs h)
        have h2 := circleArc_mem_sphere c ρ 0 (-(2 * π)) t
        rw [abs_of_pos hρ, mem_sphere] at h2
        exact h1.ne h2
      filter_upwards [eventually_circleArc_sides_neg c 0 hρ
        (neg_neg_of_pos Real.two_pi_pos) hB hnot] with r hr
      refine ⟨hr.1.1, ?_, fun h => h (ball_subset_closedBall hr.2.1)⟩
      rintro (h | h)
      · rw [hsupp] at h
        exact (mem_ball.1 hr.2.1).ne (mem_sphere.1 h)
      · exact hr.2.2 h

/-- Example. The network of the source: the unit square, a box without marked points, inside
the circle of radius `2` around its centre, run anticlockwise when `w = 2π`; and the same
picture with the circle run clockwise when `w = -2π`. -/
noncomputable def circleNetwork (w : ℝ) (hw : w = 2 * π ∨ w = -(2 * π)) : PlanarNetwork where
  b := 1
  size := fun _ => 0
  chart := fun _ => Homeomorph.refl ℂ
  chart_diffeo := fun _ => isOrientedDiffeo_refl
  disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  curves := circleSystem ⟨1 / 2, 1 / 2⟩ 2 w two_pos hw
  interior := by
    rw [boxUnion_refl, Set.disjoint_left]
    rintro z ⟨hz, -⟩ hzB
    rw [support_circleSystem] at hz
    exact (mem_ball.1 (standardBox_zero_subset_ball hzB)).ne (mem_sphere.1 hz)
  transversal := fun x => x.1.elim0
  ends := ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun _ ⟨_, j, _⟩ => j.elim0⟩
  exits := fun a => a.elim0
  coherent := by
    rw [boxUnion_refl]
    rcases hw with rfl | rfl
    · exact ⟨_, isCoherent_circleSystem_inside _ _ two_pos (isClosed_standardBox 0)
        standardBox_zero_subset_ball⟩
    · exact ⟨_, isCoherent_circleSystem_outside _ _ two_pos (isClosed_standardBox 0)
        standardBox_zero_subset_ball⟩

/-- Example. The source's example is a planar network: one box without marked points, the unit
square, inside an anticlockwise circle; the orientation whose positive region is the bounded
one, between the square and the circle, is coherent. -/
theorem exists_planarNetwork_circle :
    ∃ N : PlanarNetwork, N.b = 1 ∧ (∀ i, N.size i = 0) ∧ (∀ i, N.chart i = Homeomorph.refl ℂ) ∧
      N.curves.m = 0 ∧ N.curves.l = 1 ∧
      (∀ c, N.curves.curve (.inr c) = circleArc ⟨1 / 2, 1 / 2⟩ 2 0 (2 * π)) ∧
      N.curves.IsCoherent (boxUnion N.size N.chart) (ball ⟨1 / 2, 1 / 2⟩ 2 \ standardBox 0) := by
  refine ⟨circleNetwork (2 * π) (Or.inl rfl), rfl, fun _ => rfl, fun _ => rfl, rfl, rfl,
    fun _ => rfl, ?_⟩
  show (circleSystem ⟨1 / 2, 1 / 2⟩ 2 (2 * π) two_pos (Or.inl rfl)).IsCoherent
    (boxUnion (fun _ : Fin 1 => 0) fun _ => Homeomorph.refl ℂ) _
  rw [boxUnion_refl]
  exact isCoherent_circleSystem_inside _ _ two_pos (isClosed_standardBox 0)
    standardBox_zero_subset_ball

/-- Value. The standard `1`-box is the rectangle `[0, 2] × [0, 1]`. -/
theorem standardBox_one_eq :
    standardBox 1 = {z : ℂ | z.re ∈ Icc (0 : ℝ) 2 ∧ z.im ∈ Icc (0 : ℝ) 1} := by
  unfold standardBox
  norm_num

/-- Value. The support of the arc system is the arc. -/
theorem support_arcSystem : arcSystem.support = boxArc '' Icc 0 1 := by
  apply Subset.antisymm
  · exact iUnion_subset fun _ => Subset.rfl
  · exact subset_iUnion (fun _ : Fin 1 ⊕ Fin 0 => boxArc '' Icc 0 1) (Sum.inl 0)

/-- The arc meets the standard `1`-box exactly at its two end points. -/
theorem boxArc_mem_standardBox {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : boxArc t ∈ standardBox 1) :
    t = 0 ∨ t = 1 := by
  rw [standardBox_one_eq] at h
  exact eq_zero_or_eq_one_of_boxArc_mem ht h.1.1 h.2

/-- The points of the arc lie on the circle of radius `1` around `boxArcCentre`. -/
theorem boxArc_mem_sphere (t : ℝ) : boxArc t ∈ sphere boxArcCentre 1 := by
  have h := circleArc_mem_sphere boxArcCentre 1 (π / 6) (5 * π / 3) t
  rwa [abs_one] at h

/-- The arc around the standard `1`-box: the orientation whose positive part is the inside of
the circle of the arc, without the box, is coherent. -/
theorem isCoherent_arcSystem :
    arcSystem.IsCoherent (standardBox 1) (ball boxArcCentre 1 \ standardBox 1) := by
  have hK : sphere boxArcCentre 1 ⊆ arcSystem.support ∪ standardBox 1 := by
    rw [support_arcSystem, standardBox_one_eq]
    exact sphere_subset_boxArc_union
  have hsupp : arcSystem.support ⊆ sphere boxArcCentre 1 := by
    rw [support_arcSystem]
    rintro _ ⟨t, -, rfl⟩
    exact boxArc_mem_sphere t
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨hz, hzB⟩ (h | h)
    · exact (mem_ball.1 hz).ne (mem_sphere.1 (hsupp h))
    · exact hzB h
  · intro x hx y hy
    exact ⟨connectedComponentIn_subset_ball hK hx.1 hy, fun hyB =>
      connectedComponentIn_subset _ _ hy (Or.inr hyB)⟩
  · rintro (a | a) t ht hne
    · have hnot : boxArc t ∉ standardBox 1 := fun h => by
        rcases boxArc_mem_standardBox ht h with rfl | rfl
        · exact hne ⟨(a, false), rfl⟩
        · exact hne ⟨(a, true), rfl⟩
      filter_upwards [eventually_circleArc_sides boxArcCentre (π / 6) one_pos
        (by positivity : (0 : ℝ) < 5 * π / 3) (isClosed_standardBox 1) hnot] with r hr
      refine ⟨hr.1, ?_, fun h => hr.2.1 (ball_subset_closedBall h.1)⟩
      rintro (h | h)
      · exact hr.2.1 (sphere_subset_closedBall (hsupp h))
      · exact hr.2.2 h
    · exact a.elim0

/-- Example. The standard `1`-box with one arc, which leaves the box at its first marked point
`(1, 1)`, turns anticlockwise around the circle of radius `1` with centre `(1 - √3/2, 1/2)` and
comes back to the box at its second marked point `(1, 0)`. -/
noncomputable def arcNetwork : PlanarNetwork where
  b := 1
  size := fun _ => 1
  chart := fun _ => Homeomorph.refl ℂ
  chart_diffeo := fun _ => isOrientedDiffeo_refl
  disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  curves := arcSystem
  interior := by
    rw [boxUnion_refl, Set.disjoint_left]
    rintro z ⟨hz, hne⟩ hzB
    rw [support_arcSystem] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rcases boxArc_mem_standardBox ht hzB with rfl | rfl
    · exact hne ⟨(⟨0, Nat.one_pos⟩, false), rfl⟩
    · exact hne ⟨(⟨0, Nat.one_pos⟩, true), rfl⟩
  transversal := by
    rintro ⟨a, b⟩ i j -
    rw [fderiv_refl_symm_apply]
    cases b
    · exact deriv_boxArc_zero_im
    · exact deriv_boxArc_one_im
  ends := by
    refine ⟨?_, (curveSystem_endpoint_injective arcSystem).injOn, ?_⟩
    · rintro ⟨a, b⟩ -
      cases b
      · exact ⟨0, 0, standardBoxMark_one.1.trans boxArc_zero.symm⟩
      · exact ⟨0, 1, standardBoxMark_one.2.trans boxArc_one.symm⟩
    · rintro p ⟨i, ⟨j, hj⟩, rfl⟩
      have hj' : j < 2 := hj
      interval_cases j
      · exact ⟨(⟨0, Nat.one_pos⟩, false), mem_univ _,
          boxArc_zero.trans standardBoxMark_one.1.symm⟩
      · exact ⟨(⟨0, Nat.one_pos⟩, true), mem_univ _,
          boxArc_one.trans standardBoxMark_one.2.symm⟩
  exits := by
    rintro a i ⟨j, hj⟩ hjeven h
    have hj' : j < 2 := hj
    have h1 : arcSystem.endpoint (a, true) = ⟨1, 0⟩ := boxArc_one
    interval_cases j
    · have h2 : arcSystem.endpoint (a, true) = standardBoxMark 1 0 := h
      rw [h1, standardBoxMark_one.1] at h2
      have h3 := congrArg im h2
      norm_num at h3
    · exact absurd hjeven (by simp)
  coherent := ⟨_, by rw [boxUnion_refl]; exact isCoherent_arcSystem⟩

/-- Example. There is a planar network made of the standard `1`-box and one arc from its first
marked point `(1, 1)` to its second marked point `(1, 0)`. -/
theorem exists_planarNetwork_arc :
    ∃ N : PlanarNetwork, N.b = 1 ∧ (∀ i, N.size i = 1) ∧ (∀ i, N.chart i = Homeomorph.refl ℂ) ∧
      N.curves.m = 1 ∧ N.curves.l = 0 ∧ ∀ a, N.curves.curve (.inl a) = boxArc :=
  ⟨arcNetwork, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩

/-- Example. The networks without curves: `b` boxes without marked points, placed side by side
at distance `2` from each other. -/
noncomputable def squaresNetwork (b : ℕ) : PlanarNetwork where
  b := b
  size := fun _ => 0
  chart := fun i => Homeomorph.addRight ((2 * (i : ℕ) : ℝ) : ℂ)
  chart_diffeo := fun _ => isOrientedDiffeo_addRight _
  disjoint := by
    intro i j h
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨⟨hz1, hz2⟩, -⟩, rfl⟩ ⟨z', ⟨⟨hz1', hz2'⟩, -⟩, h'⟩
    rw [Nat.cast_zero, zero_add] at hz2 hz2'
    have hre := congrArg re h'
    simp only [Homeomorph.coe_addRight, add_re, ofReal_re] at hre
    have hij : (i : ℕ) ≠ j := fun hij => h (Fin.ext hij)
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      linarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
      linarith
  curves := emptySystem
  interior := by
    rw [support_emptySystem, empty_sdiff]
    exact empty_disjoint _
  transversal := fun x => x.1.elim0
  ends := ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun _ ⟨_, j, _⟩ => j.elim0⟩
  exits := fun a => a.elim0
  coherent := ⟨∅, empty_subset _, fun _ h => h.elim, fun s => s.elim Fin.elim0 Fin.elim0⟩

/-- Example. The empty picture is a planar network, and so is a single box without marked
points and without curves. -/
theorem exists_planarNetwork_squares (b : ℕ) :
    ∃ N : PlanarNetwork, N.b = b ∧ (∀ i, N.size i = 0) ∧ N.curves.m = 0 ∧ N.curves.l = 0 :=
  ⟨squaresNetwork b, rfl, fun _ => rfl, rfl, rfl⟩

/-- Non-example. A box with marked points and no arcs is not a planar network: in a network
without arcs every box has size `0`. -/
theorem planarNetwork_size_eq_zero_of_no_arcs (N : PlanarNetwork) (hm : N.curves.m = 0)
    (i : Fin N.b) : N.size i = 0 := by
  by_contra h
  have hj : 0 < 2 * N.size i := by omega
  obtain ⟨x, -, -⟩ := N.ends.surjOn ⟨i, ⟨0, hj⟩, rfl⟩
  exact (hm ▸ x.1).elim0

/-- Non-example. At the first marked point of a box the arc leaves the box: in a network with
a box of size `1` placed by the identity, an arc starts at `(1, 1)` and no arc ends there. -/
theorem planarNetwork_first_mark (N : PlanarNetwork) (i : Fin N.b) (hs : N.size i = 1)
    (hc : N.chart i = Homeomorph.refl ℂ) :
    (∃ a, N.curves.endpoint (a, false) = ⟨1, 1⟩) ∧ ∀ a, N.curves.endpoint (a, true) ≠ ⟨1, 1⟩ := by
  have hj : 0 < 2 * N.size i := by omega
  have hmark : N.chart i (standardBoxMark (N.size i) ⟨0, hj⟩) = ⟨1, 1⟩ := by
    rw [hc]
    simp [standardBoxMark, hs]
  have hend : ∀ a, N.curves.endpoint (a, true) ≠ ⟨1, 1⟩ := fun a h =>
    N.exits a i ⟨0, hj⟩ (by simp) (h.trans hmark.symm)
  refine ⟨?_, hend⟩
  obtain ⟨⟨a, b⟩, -, hx⟩ := N.ends.surjOn ⟨i, ⟨0, hj⟩, rfl⟩
  cases b
  · exact ⟨a, hx.trans hmark⟩
  · exact absurd (hx.trans hmark) (hend a)

/-- Property. The marked points of the boxes of a network are pairwise distinct points of the
plane. -/
theorem planarNetwork_mark_injective (N : PlanarNetwork) :
    Function.Injective fun p : Σ i : Fin N.b, Fin (2 * N.size i) =>
      N.chart p.1 (standardBoxMark (N.size p.1) p.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hmem : ∀ (i : Fin N.b) (j : Fin (2 * N.size i)),
      N.chart i (standardBoxMark (N.size i) j) ∈ N.chart i '' standardBox (N.size i) :=
    fun i j => ⟨_, frontier_subset_closure (standardBoxMark_mem_frontier _ j) |>
      (isClosed_standardBox _).closure_subset, rfl⟩
  have h' : N.chart i (standardBoxMark (N.size i) j) =
      N.chart i' (standardBoxMark (N.size i') j') := h
  by_cases hi : i = i'
  · subst hi
    rw [standardBoxMark_injective _ ((N.chart i).injective h')]
  · exact (disjoint_left.1 (N.disjoint hi) (hmem i j) (h' ▸ hmem i' j')).elim

/-- Property. A network with `m` arcs has `2 m` marked points in all: twice the number of arcs
is the sum of the numbers of marked points of the boxes. -/
theorem planarNetwork_two_mul_arcs (N : PlanarNetwork) :
    2 * N.curves.m = ∑ i, 2 * N.size i := by
  have h1 : Nat.card (range N.curves.endpoint) = 2 * N.curves.m := by
    rw [Nat.card_range_of_injective (curveSystem_endpoint_injective N.curves)]
    simp [mul_comm]
  have h2 : range N.curves.endpoint = range fun p : Σ i : Fin N.b, Fin (2 * N.size i) =>
      N.chart p.1 (standardBoxMark (N.size p.1) p.2) := by
    rw [← image_univ, N.ends.image_eq]
    ext p
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨⟨i, j⟩, rfl⟩
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨i, j, rfl⟩
  rw [← h1, h2, Nat.card_range_of_injective (planarNetwork_mark_injective N)]
  simp

/-- Non-example. No curve of a network passes through a box without marked points. -/
theorem planarNetwork_curve_notMem_zero_box (N : PlanarNetwork) (i : Fin N.b)
    (hs : N.size i = 0) (s : Fin N.curves.m ⊕ Fin N.curves.l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    N.curves.curve s t ∉ N.chart i '' standardBox 0 := by
  intro h
  have hbox' : N.curves.curve s t ∈ N.chart i '' standardBox (N.size i) := by
    rw [hs]
    exact h
  have hbox : N.curves.curve s t ∈ boxUnion N.size N.chart := mem_iUnion.2 ⟨i, hbox'⟩
  have hsupp : N.curves.curve s t ∈ N.curves.support := mem_iUnion.2 ⟨s, t, ht, rfl⟩
  by_cases he : N.curves.curve s t ∈ range N.curves.endpoint
  · obtain ⟨x, hx⟩ := he
    obtain ⟨i', j', hj'⟩ := N.ends.mapsTo (mem_univ x)
    have hmem' : N.curves.endpoint x ∈ N.chart i' '' standardBox (N.size i') := by
      rw [← hj']
      exact ⟨_, (isClosed_standardBox _).closure_subset
        (frontier_subset_closure (standardBoxMark_mem_frontier _ j')), rfl⟩
    by_cases hii : i' = i
    · subst hii
      have h0 : 2 * N.size i' = 0 := by omega
      exact (Fin.cast h0 j').elim0
    · exact disjoint_left.1 (N.disjoint hii) hmem' (hx ▸ hbox')
  · exact disjoint_left.1 N.interior ⟨hsupp, he⟩ hbox

/-- Property. A planar network is a compact subset of the plane. -/
theorem planarNetwork_isCompact (N : PlanarNetwork) :
    IsCompact (N.curves.support ∪ boxUnion N.size N.chart) :=
  (isCompact_support N.curves).union
    (isCompact_iUnion fun i => (isCompact_standardBox _).image (N.chart i).continuous)

/-! ### Positive and negative networks -/

/-- Example. The source's example, the square inside an anticlockwise circle, is a negative
network: for every coherent orientation the unbounded region is negatively oriented, so the
network is positive for no orientation. -/
theorem not_isPositive_circle (N : PlanarNetwork) (hs : ∀ i, N.size i = 0)
    (hc : ∀ i, N.chart i = Homeomorph.refl ℂ) (hm : N.curves.m = 0) (hl : N.curves.l = 1)
    (hcurve : ∀ c, N.curves.curve (.inr c) = circleArc ⟨1 / 2, 1 / 2⟩ 2 0 (2 * π))
    (P : Set ℂ) : ¬N.IsPositive P := by
  rintro ⟨⟨-, hP2, hP3⟩, R, hR⟩
  have hK : N.curves.support ∪ boxUnion N.size N.chart ⊆ closedBall ⟨1 / 2, 1 / 2⟩ 2 := by
    rintro z (hz | hz)
    · obtain ⟨s, t, -, rfl⟩ := mem_iUnion.1 hz
      rcases s with a | c
      · exact (hm ▸ a).elim0
      · rw [hcurve]
        have h := circleArc_mem_sphere ⟨1 / 2, 1 / 2⟩ 2 0 (2 * π) t
        rw [abs_two] at h
        exact sphere_subset_closedBall h
    · obtain ⟨i, hz⟩ := mem_iUnion.1 hz
      rw [hc, hs] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ball_subset_closedBall (standardBox_zero_subset_ball hw)
  have hne : N.curves.curve (.inr ⟨0, by omega⟩) 0 ∉ range N.curves.endpoint := by
    rintro ⟨x, -⟩
    exact (hm ▸ x.1).elim0
  have hev := hP3 (.inr ⟨0, by omega⟩) 0 (left_mem_Icc.2 zero_le_one) hne
  rw [hcurve] at hev
  obtain ⟨r, hr, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr0' : 0 < r := hr0
  have hq : circleArc ⟨1 / 2, 1 / 2⟩ 2 0 (2 * π) 0 -
      r * I * deriv (circleArc ⟨1 / 2, 1 / 2⟩ 2 0 (2 * π)) 0 ∉ closedBall ⟨1 / 2, 1 / 2⟩ 2 := by
    rw [mem_closedBall, dist_circleArc_sub_normal, not_le, abs_of_pos (by positivity)]
    nlinarith [Real.pi_pos]
  obtain ⟨z₀, hz₀, hz₀'⟩ := exists_norm_gt_notMem_closedBall R ⟨1 / 2, 1 / 2⟩ 2
  exact hr.2.2 (hP2 z₀ (hR z₀ hz₀)
    (compl_closedBall_subset_connectedComponentIn zero_le_two hK hz₀' hq))

/-- Example. The square inside a clockwise circle is a positive network: with the outside of
the circle as positive region the orientation is coherent and the unbounded region is
positively oriented. -/
theorem exists_isPositive_clockwise :
    ∃ (N : PlanarNetwork) (P : Set ℂ), N.b = 1 ∧ (∀ i, N.size i = 0) ∧
      (∀ i, N.chart i = Homeomorph.refl ℂ) ∧ N.curves.m = 0 ∧ N.curves.l = 1 ∧
      (∀ c, N.curves.curve (.inr c) = circleArc ⟨1 / 2, 1 / 2⟩ 2 0 (-(2 * π))) ∧
      N.IsPositive P := by
  refine ⟨circleNetwork (-(2 * π)) (Or.inr rfl), (closedBall ⟨1 / 2, 1 / 2⟩ 2)ᶜ, rfl,
    fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, ?_, ‖(⟨1 / 2, 1 / 2⟩ : ℂ)‖ + 2,
    fun z hz => ?_⟩
  · show (circleSystem ⟨1 / 2, 1 / 2⟩ 2 (-(2 * π)) two_pos (Or.inr rfl)).IsCoherent
      (boxUnion (fun _ : Fin 1 => 0) fun _ => Homeomorph.refl ℂ) _
    rw [boxUnion_refl]
    exact isCoherent_circleSystem_outside _ _ two_pos (isClosed_standardBox 0)
      standardBox_zero_subset_ball
  · rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm]
    have h := norm_sub_norm_le z ⟨1 / 2, 1 / 2⟩
    linarith

/-- Property. Where curves pass, the orientation is forced: every coherent orientation of the
square inside a clockwise circle makes the network positive. -/
theorem isPositive_clockwise (N : PlanarNetwork) (hs : ∀ i, N.size i = 0)
    (hc : ∀ i, N.chart i = Homeomorph.refl ℂ) (hm : N.curves.m = 0) (hl : N.curves.l = 1)
    (hcurve : ∀ c, N.curves.curve (.inr c) = circleArc ⟨1 / 2, 1 / 2⟩ 2 0 (-(2 * π)))
    (P : Set ℂ) (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P) : N.IsPositive P := by
  refine ⟨hP, ‖(⟨1 / 2, 1 / 2⟩ : ℂ)‖ + 2, fun z hz => ?_⟩
  obtain ⟨-, hP2, hP3⟩ := hP
  have hK : N.curves.support ∪ boxUnion N.size N.chart ⊆ closedBall ⟨1 / 2, 1 / 2⟩ 2 := by
    rintro z (hz | hz)
    · obtain ⟨s, t, -, rfl⟩ := mem_iUnion.1 hz
      rcases s with a | c
      · exact (hm ▸ a).elim0
      · rw [hcurve]
        have h := circleArc_mem_sphere ⟨1 / 2, 1 / 2⟩ 2 0 (-(2 * π)) t
        rw [abs_two] at h
        exact sphere_subset_closedBall h
    · obtain ⟨i, hz⟩ := mem_iUnion.1 hz
      rw [hc, hs] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ball_subset_closedBall (standardBox_zero_subset_ball hw)
  have hne : N.curves.curve (.inr ⟨0, by omega⟩) 0 ∉ range N.curves.endpoint := by
    rintro ⟨x, -⟩
    exact (hm ▸ x.1).elim0
  have hev := hP3 (.inr ⟨0, by omega⟩) 0 (left_mem_Icc.2 zero_le_one) hne
  rw [hcurve] at hev
  obtain ⟨r, hr, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr0' : 0 < r := hr0
  have hq : circleArc ⟨1 / 2, 1 / 2⟩ 2 0 (-(2 * π)) 0 +
      r * I * deriv (circleArc ⟨1 / 2, 1 / 2⟩ 2 0 (-(2 * π))) 0 ∉
        closedBall ⟨1 / 2, 1 / 2⟩ 2 := by
    have hpos : (0 : ℝ) < 2 * (1 - r * -(2 * π)) := by nlinarith [Real.pi_pos]
    rw [mem_closedBall, dist_circleArc_add_normal, not_le, abs_of_pos hpos]
    nlinarith [Real.pi_pos]
  have hz' : z ∉ closedBall (⟨1 / 2, 1 / 2⟩ : ℂ) 2 := by
    rw [mem_closedBall, not_le, dist_eq_norm]
    have h := norm_sub_norm_le z ⟨1 / 2, 1 / 2⟩
    linarith
  exact hP2 _ hr.1 (compl_closedBall_subset_connectedComponentIn zero_le_two hK hq hz')

/-- Example. Where no curve passes, the orientation is a choice: the empty network is positive
when the whole plane is positively oriented and it is not positive when the plane is negatively
oriented. -/
theorem isPositive_univ_of_empty (N : PlanarNetwork) (hb : N.b = 0) (hm : N.curves.m = 0)
    (hl : N.curves.l = 0) : N.IsPositive univ ∧ ¬N.IsPositive ∅ := by
  constructor
  · refine ⟨⟨?_, fun _ _ => subset_univ _, ?_⟩, 0, fun z _ => mem_univ z⟩
    · rintro z - (hz | hz)
      · obtain ⟨s, -⟩ := mem_iUnion.1 hz
        exact s.elim (fun a => (hm ▸ a).elim0) fun c => (hl ▸ c).elim0
      · obtain ⟨i, -⟩ := mem_iUnion.1 hz
        exact (hb ▸ i).elim0
    · intro s
      exact s.elim (fun a => (hm ▸ a).elim0) fun c => (hl ▸ c).elim0
  · rintro ⟨-, R, hR⟩
    obtain ⟨z, hz, -⟩ := exists_norm_gt_notMem_closedBall R 0 0
    exact hR z hz

/-- Example. There is a network with a coherent orientation for which it is not positive: the
orientation is a datum beside the network, and the two kinds occur. -/
theorem exists_coherent_not_isPositive :
    ∃ (N : PlanarNetwork) (P : Set ℂ), N.curves.IsCoherent (boxUnion N.size N.chart) P ∧
      ¬N.IsPositive P :=
  ⟨squaresNetwork 0, ∅, ⟨empty_subset _, fun _ h => h.elim, fun s => s.elim Fin.elim0 Fin.elim0⟩,
    (isPositive_univ_of_empty (squaresNetwork 0) rfl rfl rfl).2⟩

/-- Property. A network with a coherent orientation is of exactly one of two kinds: it is
positive, or it is negative, that is, no point far from the origin is positively oriented. -/
theorem isPositive_or_negative (N : PlanarNetwork) (P : Set ℂ)
    (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P) :
    (N.IsPositive P ∨ ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → z ∉ P) ∧
      ¬(N.IsPositive P ∧ ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → z ∉ P) := by
  constructor
  · obtain ⟨R, h | h⟩ :=
      forall_mem_or_forall_notMem_of_isBounded (planarNetwork_isCompact N).isBounded hP.2.1
    · exact Or.inl ⟨hP, R, h⟩
    · exact Or.inr ⟨R, h⟩
  · rintro ⟨⟨-, R, hR⟩, R', hR'⟩
    obtain ⟨z, hz, -⟩ := exists_norm_gt_notMem_closedBall (max R R') 0 0
    exact hR' z ((le_max_right R R').trans_lt hz) (hR z ((le_max_left R R').trans_lt hz))

/-- Property. For a positive network, the positively oriented part avoids the curves and the
boxes: in a network with a box, the whole plane is not an orientation. -/
theorem not_isPositive_univ (N : PlanarNetwork) (hb : 0 < N.b) : ¬N.IsPositive univ := by
  rintro ⟨⟨h, -, -⟩, -⟩
  exact h (mem_univ (N.chart ⟨0, hb⟩ 0))
    (Or.inr (mem_iUnion.2 ⟨⟨0, hb⟩, 0, (corners_mem_standardBox _).1, rfl⟩))

/-- Property. Every planar network has an orientation for which it is positive or negative. -/
theorem exists_isPositive_or_negative (N : PlanarNetwork) :
    ∃ P : Set ℂ, N.IsPositive P ∨ (N.curves.IsCoherent (boxUnion N.size N.chart) P ∧
      ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → z ∉ P) := by
  obtain ⟨P, hP⟩ := N.coherent
  rcases (isPositive_or_negative N P hP).1 with h | h
  · exact ⟨P, Or.inl h⟩
  · exact ⟨P, Or.inr ⟨hP, h⟩⟩

/-- The orientation is forced where a curve passes: a network with a curve has only one
coherent orientation of its regions, so whether it is positive does not depend on the
orientation. -/
theorem isPositive_of_isCoherent {N : PlanarNetwork} (hc : 0 < N.curves.m + N.curves.l)
    {P P' : Set ℂ} (h : N.IsPositive P)
    (hP' : N.curves.IsCoherent (boxUnion N.size N.chart) P') : P' = P ∧ N.IsPositive P' := by
  rw [N.isCoherent_unique hc hP' h.1]
  exact ⟨rfl, h⟩

/-! ### Labelled planar networks -/

/-- Example. The standard `1`-box with its arc, the box being labelled by `x` from the set
`L 1` of labels of the boxes of size `1`. -/
noncomputable def labelledArcNetwork {L : ℕ → Type} (x : L 1) : LabelledPlanarNetwork L :=
  { arcNetwork with label := fun _ _ => x }

/-- Value. The label of the box of the labelled arc network is the given one. -/
theorem label_labelledArcNetwork {L : ℕ → Type} (x : L 1) (i : Fin 1) (h : Nonempty (L 1)) :
    (labelledArcNetwork x).label i h = x :=
  rfl

/-- Example. A labelling matters: on the standard `1`-box with its arc, the two labels of a
set `L 1` with two elements give two different labelled networks with the same underlying
network. -/
theorem exists_two_labellings :
    ∃ N N' : LabelledPlanarNetwork (fun _ => Bool),
      N.toPlanarNetwork = N'.toPlanarNetwork ∧ N ≠ N' := by
  refine ⟨labelledArcNetwork true, labelledArcNetwork false, rfl, fun h => ?_⟩
  have h1 := congrArg (fun N : LabelledPlanarNetwork fun _ => Bool =>
    ∀ i h', N.label i h' = true) h
  have h2 : ∀ (i : Fin 1) (h' : Nonempty Bool),
      (labelledArcNetwork (L := fun _ => Bool) false).label i h' = true :=
    h1.mp fun _ _ => rfl
  exact Bool.noConfusion (h2 0 ⟨true⟩)

/-- Example. The circle network with its `0`-box labelled from `L 0 = {x, y}`: for each of
the two labels exactly one labelled network on the circle network has it on that box, and
there are no other labelled networks on the circle network. -/
theorem labelledPlanarNetwork_circle (w : ℝ) (hw : w = 2 * π ∨ w = -(2 * π)) :
    (∀ x : Bool, ∃! N : LabelledPlanarNetwork (fun _ => Bool),
      N.toPlanarNetwork = circleNetwork w hw ∧ ∀ i h, N.label i h = x) ∧
    ∀ N : LabelledPlanarNetwork (fun _ => Bool), N.toPlanarNetwork = circleNetwork w hw →
      ∃ x : Bool, ∀ i h, N.label i h = x := by
  refine ⟨fun x => ⟨⟨circleNetwork w hw, fun _ _ => x⟩, ⟨rfl, fun _ _ => rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨A, l⟩ ⟨hA, hl⟩
    obtain rfl : A = circleNetwork w hw := hA
    congr 1
    funext i h
    exact hl i h
  · rintro ⟨A, l⟩ hA
    obtain rfl : A = circleNetwork w hw := hA
    refine ⟨l (0 : Fin 1) ⟨true⟩, fun i h => ?_⟩
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    rfl

/-- The source's notion. When `L 0` is empty, a labelled network is a network together with a
label in `L k` on each of its boxes of size `k ≥ 1` with `L k` nonempty. -/
theorem labelledPlanarNetwork_bijective_of_isEmpty_zero {L : ℕ → Type} [IsEmpty (L 0)] :
    Function.Bijective fun N : LabelledPlanarNetwork L =>
      (⟨N.toPlanarNetwork, fun i _ h => N.label i h⟩ :
        Σ A : PlanarNetwork, ∀ i, 0 < A.size i → Nonempty (L (A.size i)) → L (A.size i)) := by
  have hpos : ∀ (A : PlanarNetwork) (i : Fin A.b), Nonempty (L (A.size i)) → 0 < A.size i := by
    intro A i h
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at h
    exact h.elim isEmptyElim
  constructor
  · rintro ⟨A, l⟩ ⟨A', l'⟩ h
    obtain rfl : A = A' := congrArg Sigma.fst h
    congr 1
    funext i hne
    exact congrFun (congrFun (congrFun (eq_of_heq (Sigma.mk.inj h).2) i) (hpos A i hne)) hne
  · rintro ⟨A, l⟩
    exact ⟨⟨A, fun i h => l i (hpos A i h) h⟩, rfl⟩

/-- Property. When `L 0` is empty, boxes without marked points carry no label: a network all
of whose boxes have size `0` has exactly one labelling. -/
theorem labelledPlanarNetwork_eq_of_size_zero {L : ℕ → Type} [IsEmpty (L 0)]
    (N N' : LabelledPlanarNetwork L) (h : N.toPlanarNetwork = N'.toPlanarNetwork)
    (hs : ∀ i, N.size i = 0) : N = N' := by
  obtain ⟨A, l⟩ := N
  obtain ⟨A', l'⟩ := N'
  have h' : A = A' := h
  subst h'
  congr 1
  funext i hne
  have h0 : A.size i = 0 := hs i
  rw [h0] at hne
  exact hne.elim isEmptyElim

/-- Property. Boxes whose set of labels is empty carry no label: when all the sets of labels
are empty, every planar network is a labelled network in exactly one way. -/
theorem labelledPlanarNetwork_bijective_of_isEmpty {L : ℕ → Type} (hL : ∀ k, IsEmpty (L k)) :
    Function.Bijective (LabelledPlanarNetwork.toPlanarNetwork (L := L)) := by
  constructor
  · rintro ⟨A, l⟩ ⟨A', l'⟩ h
    have h' : A = A' := h
    subst h'
    congr 1
    funext i hne
    exact ((hL _).false hne.some).elim
  · intro A
    exact ⟨⟨A, fun _ hne => Classical.choice hne⟩, rfl⟩

/-- Property. Every planar network can be labelled, whatever the sets of labels are. -/
theorem labelledPlanarNetwork_surjective (L : ℕ → Type) :
    Function.Surjective (LabelledPlanarNetwork.toPlanarNetwork (L := L)) := fun A =>
  ⟨⟨A, fun _ hne => Classical.choice hne⟩, rfl⟩

/-- Property. A labelling is the choice of a label for each box of size `k` with `L k`
nonempty: two labelled networks with the same network and the same labels are equal. -/
theorem labelledPlanarNetwork_ext {L : ℕ → Type} (N N' : LabelledPlanarNetwork L)
    (h : N.toPlanarNetwork = N'.toPlanarNetwork)
    (hl : ∀ i h₁ h₁', N.label i h₁ ≍ N'.label (Fin.cast (by rw [h]) i) h₁') :
    N = N' := by
  obtain ⟨A, l⟩ := N
  obtain ⟨A', l'⟩ := N'
  have h' : A = A' := h
  subst h'
  congr 1
  funext i hne
  exact eq_of_heq (hl i hne hne)

end Networks

/-! ### Sets of labels -/

section Labels

/-- Each set `L k` of the family embeds into the set of labels, as its component of index `k`. -/
theorem labelSet_mk_injective (L : ℕ+ → Type) (k : ℕ+) :
    Function.Injective fun x : L k => (⟨k, x⟩ : LabelSet L) :=
  sigma_mk_injective

/-- The union is disjoint: labels from components of different indices are different. -/
theorem labelSet_mk_ne (L : ℕ+ → Type) {j k : ℕ+} (h : j ≠ k) (x : L j) (y : L k) :
    (⟨j, x⟩ : LabelSet L) ≠ ⟨k, y⟩ :=
  fun e => h (congrArg Sigma.fst e)

/-- Every label lies in exactly one component. -/
theorem labelSet_existsUnique (L : ℕ+ → Type) (a : LabelSet L) :
    ∃! k : ℕ+, ∃ x : L k, a = ⟨k, x⟩ :=
  ⟨a.1, ⟨a.2, rfl⟩, fun _ ⟨_, h⟩ => (congrArg Sigma.fst h).symm⟩

/-- There is a label exactly when one of the sets of the family is not empty. -/
theorem nonempty_labelSet_iff (L : ℕ+ → Type) : Nonempty (LabelSet L) ↔ ∃ k, Nonempty (L k) :=
  ⟨fun ⟨a⟩ => ⟨a.1, ⟨a.2⟩⟩, fun ⟨k, ⟨x⟩⟩ => ⟨⟨k, x⟩⟩⟩

/-- Without sets of labels there is no label. -/
theorem isEmpty_labelSet (L : ℕ+ → Type) (h : ∀ k, IsEmpty (L k)) : IsEmpty (LabelSet L) :=
  ⟨fun a => (h a.1).false a.2⟩

/-- A map from the set of labels is the same as a family of maps, one from each component. -/
theorem labelSet_hom_ext (L : ℕ+ → Type) {X : Type} (f g : LabelSet L → X)
    (h : ∀ (k : ℕ+) (x : L k), f ⟨k, x⟩ = g ⟨k, x⟩) : f = g :=
  funext fun ⟨k, x⟩ => h k x

/-- Every family of maps from the components comes from one map from the set of labels. -/
theorem labelSet_exists_lift (L : ℕ+ → Type) {X : Type} (f : ∀ k, L k → X) :
    ∃ F : LabelSet L → X, ∀ (k : ℕ+) (x : L k), F ⟨k, x⟩ = f k x :=
  ⟨fun a => f a.1 a.2, fun _ _ => rfl⟩

/-- Example. With `L_1 = {x, y}` and the other `L_i` empty, as for the planar algebra of one
`1`-box, the set of labels has exactly two elements. -/
theorem card_labelSet_two :
    Nat.card (LabelSet fun k : ℕ+ => {_b : Bool // k = 1}) = 2 := by
  have e : LabelSet (fun k : ℕ+ => {_b : Bool // k = 1}) ≃ Bool :=
    { toFun := fun a => a.2.1
      invFun := fun b => ⟨1, b, rfl⟩
      left_inv := by
        rintro ⟨k, b, rfl⟩
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp

/-- Example. Equal sets at different indices give different labels: with `L_1 = L_2` a point
and the other `L_i` empty, the set of labels has two elements, not one. -/
theorem card_labelSet_point_point :
    Nat.card (LabelSet fun k : ℕ+ => {_u : Unit // k = 1 ∨ k = 2}) = 2 := by
  have e : LabelSet (fun k : ℕ+ => {_u : Unit // k = 1 ∨ k = 2}) ≃ Bool :=
    { toFun := fun a => decide (a.1 = 2)
      invFun := fun b => if b then ⟨2, (), Or.inr rfl⟩ else ⟨1, (), Or.inl rfl⟩
      left_inv := by
        rintro ⟨k, u, rfl | rfl⟩
        · rfl
        · rfl
      right_inv := by
        intro b
        cases b <;> simp }
  rw [Nat.card_congr e]
  simp

/-- The set of labels of finitely many finite sets has as many elements as all of them
together. -/
theorem card_labelSet_fin (n : ℕ) (L : Fin n → Type) [∀ i, Fintype (L i)] :
    Nat.card (LabelSet L) = ∑ i, Fintype.card (L i) := by
  have h : Nat.card (Σ i, L i) = ∑ i, Fintype.card (L i) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact h

/-- The labels of the tangles are indexed by all natural numbers, the sizes of the boxes.  When
no label is given for the boxes of size `0`, they are the labels of the family restricted to
the positive integers, which is the family of the source. -/
theorem labelSet_restrict_bijective (L : ℕ → Type) (h0 : IsEmpty (L 0)) :
    Function.Bijective
      fun a : LabelSet (fun k : ℕ+ => L k) => (⟨(a.1 : ℕ), a.2⟩ : LabelSet L) := by
  constructor
  · rintro ⟨j, x⟩ ⟨k, y⟩ h
    have hjk : (j : ℕ) = k := congrArg Sigma.fst h
    obtain rfl : j = k := PNat.eq hjk
    have hxy : x = y := eq_of_heq (Sigma.mk.inj h).2
    rw [hxy]
  · rintro ⟨k, x⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (h0.false x).elim
    · exact ⟨⟨⟨k, hk⟩, x⟩, rfl⟩

end Labels

/-! ### Shadings -/

section Shading

open Metric

/-- A diagram without strings and without internal discs has one region, the open unit disc. -/
theorem complement_eq_ball (D : PlanarDiagram) (hn : D.n = 0) (hs : D.curves.support = ∅) :
    D.complement = ball 0 1 := by
  have hd : (⋃ i : Fin D.n, D.disc i.succ) = ∅ :=
    iUnion_eq_empty.2 fun i => (Fin.cast hn i).elim0
  rw [PlanarDiagram.complement, hs, hd, union_empty, sdiff_empty]

/-- The shading of a tangle lies in the open unit disc. -/
theorem black_subset_ball (T : PlanarTangle) : T.black ⊆ ball 0 1 :=
  T.black_sub.trans (isOpen_complement T.diagram).2

/-- A region of a tangle is entirely black or entirely white. -/
theorem mem_black_iff_of_mem_region (T : PlanarTangle) {x y : ℂ} (hx : x ∈ T.diagram.complement)
    (hy : y ∈ connectedComponentIn T.diagram.complement x) : x ∈ T.black ↔ y ∈ T.black := by
  refine ⟨fun h => T.black_union x h hy, fun h => ?_⟩
  have he := connectedComponentIn_eq hy
  exact T.black_union y h (he ▸ mem_connectedComponentIn hx)

/-- The source's two kinds of `0`-tangle: a tangle without strings and without internal discs
is entirely white or entirely black. -/
theorem black_eq_empty_or_ball (T : PlanarTangle) (hn : T.diagram.n = 0)
    (hs : T.diagram.curves.support = ∅) : T.black = ∅ ∨ T.black = ball 0 1 := by
  have hc := complement_eq_ball T.diagram hn hs
  rcases T.black.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · have hxb : x ∈ ball (0 : ℂ) 1 := black_subset_ball T hx
    have h1 := T.black_union x hx
    rw [hc, (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn hxb] at h1
    exact Or.inr (Subset.antisymm (black_subset_ball T) h1)

/-- Both kinds of `0`-tangle without strings and internal discs occur: the black one and the
white one. -/
theorem exists_black_eq_ball_and_empty :
    (∃ T : PlanarTangle, T.diagram.n = 0 ∧ T.diagram.curves.support = ∅ ∧ T.black = ball 0 1) ∧
      ∃ T : PlanarTangle, T.diagram.n = 0 ∧ T.diagram.curves.support = ∅ ∧ T.black = ∅ :=
  ⟨⟨ExamplesSanity.emptyTangle true, rfl, ExamplesSanity.emptyCurves_support,
      by simp [ExamplesSanity.emptyTangle]⟩,
    ⟨ExamplesSanity.emptyTangle false, rfl, ExamplesSanity.emptyCurves_support, rfl⟩⟩

/-- The complement of a diagram without internal discs whose strings make up the vertical
diameter: the two open half discs. -/
theorem complement_eq_of_support_eq_segment (D : PlanarDiagram) (hn : D.n = 0)
    (hs : D.curves.support = segment ℝ (-I) I) : D.complement = ball 0 1 ∩ {z | z.re ≠ 0} := by
  have hd : (⋃ i : Fin D.n, D.disc i.succ) = ∅ :=
    iUnion_eq_empty.2 fun i => (Fin.cast hn i).elim0
  rw [PlanarDiagram.complement, hs, hd, union_empty]
  ext z
  simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
  intro hz
  rw [not_iff_not, segment_eq_image]
  constructor
  · rintro ⟨t, -, rfl⟩
    simp
  · intro h0
    have hz' := (DiamCross.mem_ball_iff_sq z 0 zero_le_one).1 hz
    simp only [Complex.zero_re, Complex.zero_im, sub_zero, h0] at hz'
    refine ⟨(z.im + 1) / 2, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    apply Complex.ext
    · simp [h0]
    · simp; ring

/-- Adjacent regions have different shadings: in a tangle without internal discs whose strings
make up the vertical diameter, exactly one of the two open half discs is black. -/
theorem black_eq_of_support_eq_segment (T : PlanarTangle) (hn : T.diagram.n = 0)
    (hs : T.diagram.curves.support = segment ℝ (-I) I) :
    T.black = ball 0 1 ∩ {z | 0 < z.re} ∨ T.black = ball 0 1 ∩ {z | z.re < 0} := by
  have hc := complement_eq_of_support_eq_segment T.diagram hn hs
  have hre : ∀ z ∈ T.diagram.complement, z.re ≠ 0 := fun z hz => by rw [hc] at hz; exact hz.2
  have eR : T.diagram.complement ∩ {z | 0 < z.re} = ball 0 1 ∩ {z | 0 < z.re} := by
    rw [hc, inter_assoc]
    congr 1
    ext z
    exact ⟨fun h => h.2, fun h => ⟨(ne_of_gt h : z.re ≠ 0), h⟩⟩
  have eL : T.diagram.complement ∩ {z | 0 < -z.re} = ball 0 1 ∩ {z | z.re < 0} := by
    rw [hc, inter_assoc]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, neg_pos]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  have hR : ∀ x ∈ T.diagram.complement, 0 < x.re →
      connectedComponentIn T.diagram.complement x = ball 0 1 ∩ {z | 0 < z.re} := fun x hx h => by
    rw [← eR]
    exact DiamCross.connectedComponentIn_eq_pos Complex.continuous_re hre
      (by rw [eR]; exact ((convex_ball 0 1).inter (convex_halfSpace_re_gt 0)).isPreconnected) hx h
  have hL : ∀ x ∈ T.diagram.complement, x.re < 0 →
      connectedComponentIn T.diagram.complement x = ball 0 1 ∩ {z | z.re < 0} := fun x hx h => by
    rw [← eL]
    exact DiamCross.connectedComponentIn_eq_pos (g := fun z : ℂ => -z.re)
      Complex.continuous_re.neg (fun z hz => neg_ne_zero.2 (hre z hz))
      (by rw [eL]; exact ((convex_ball 0 1).inter (convex_halfSpace_re_lt 0)).isPreconnected) hx
      (neg_pos.2 h)
  have hp : (1 / 2 : ℂ) ∈ T.diagram.complement := by
    rw [hc]; exact ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩
  have hm : (-1 / 2 : ℂ) ∈ T.diagram.complement := by
    rw [hc]; exact ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩
  have hp0 : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hm0 : (-1 / 2 : ℂ).re < 0 := by norm_num
  have h0R : (0 : ℂ) ∈ closure (ball (0 : ℂ) 1 ∩ {z | 0 < z.re}) :=
    DiamCross.mem_closure_of_ray 0 1 one_pos fun e he =>
      ⟨by rw [mem_ball_zero_iff]; simpa [abs_of_pos he.1] using he.2, by simpa using he.1⟩
  have h0L : (0 : ℂ) ∈ closure (ball (0 : ℂ) 1 ∩ {z | z.re < 0}) :=
    DiamCross.mem_closure_of_ray 0 (-1) one_pos fun e he =>
      ⟨by rw [mem_ball_zero_iff]; simpa [abs_of_pos he.1] using he.2, by simpa using he.1⟩
  have halt := T.alternate _ hp _ hm
    (by
      rw [hR _ hp hp0, hL _ hm hm0]
      intro h
      have : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∩ {z | z.re < 0} :=
        h ▸ ⟨by rw [mem_ball_zero_iff]; norm_num, hp0⟩
      exact absurd this.2 (by norm_num))
    (by rw [hR _ hp hp0, hL _ hm hm0]; exact ⟨0, h0R, h0L⟩)
  have hsub : T.black ⊆ T.diagram.complement := T.black_sub
  by_cases hb : (1 / 2 : ℂ) ∈ T.black
  · left
    have hw : (-1 / 2 : ℂ) ∉ T.black := halt.1 hb
    refine Subset.antisymm (fun z hz => ?_) ?_
    · have hzc := hsub hz
      rcases (hre z hzc).lt_or_gt with h | h
      · have : z ∈ connectedComponentIn T.diagram.complement (-1 / 2) := by
          rw [hL _ hm hm0]; exact ⟨(hc ▸ hzc : z ∈ ball 0 1 ∩ {z | z.re ≠ 0}).1, h⟩
        exact absurd ((mem_black_iff_of_mem_region T hm this).2 hz) hw
      · exact ⟨(hc ▸ hzc : z ∈ ball 0 1 ∩ {z | z.re ≠ 0}).1, h⟩
    · rw [← hR _ hp hp0]; exact T.black_union _ hb
  · right
    have hw : (-1 / 2 : ℂ) ∈ T.black := by
      by_contra h; exact hb (halt.2 h)
    refine Subset.antisymm (fun z hz => ?_) ?_
    · have hzc := hsub hz
      rcases (hre z hzc).lt_or_gt with h | h
      · exact ⟨(hc ▸ hzc : z ∈ ball 0 1 ∩ {z | z.re ≠ 0}).1, h⟩
      · have : z ∈ connectedComponentIn T.diagram.complement (1 / 2) := by
          rw [hR _ hp hp0]; exact ⟨(hc ▸ hzc : z ∈ ball 0 1 ∩ {z | z.re ≠ 0}).1, h⟩
        exact absurd ((mem_black_iff_of_mem_region T hp this).2 hz) hb
    · rw [← hL _ hm hm0]; exact T.black_union _ hw

/-- The support of the diameter tangle: the vertical diameter. -/
theorem support_diamTangle :
    DiamCross.diamTangle.diagram.curves.support = segment ℝ (-I) I := by
  rw [← iUnion_strings, ← strings_diamTangle]
  refine Subset.antisymm (iUnion_subset fun s => ?_) (subset_iUnion _ _)
  rcases s with a | c
  · have ha : a = ⟨0, one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 a.isLt)
    rw [ha]
  · exact c.elim0

/-- The diameter tangle shaded black on the right: its string is the vertical diameter, the
right open half disc is black, and the star of the outer disc is on the left, at the white
region: the point `-1` lies on the starred interval and the point `1` does not. -/
theorem exists_black_right :
    ∃ T : PlanarTangle, T.diagram.n = 0 ∧ T.diagram.curves.support = segment ℝ (-I) I ∧
      T.black = ball 0 1 ∩ {z | 0 < z.re} ∧ (-1 : ℂ) ∈ T.star 0 ∧ (1 : ℂ) ∉ T.star 0 := by
  refine ⟨DiamCross.diamTangle, rfl, support_diamTangle, ?_, ?_, ?_⟩
  · show DiamCross.diamDiagram.complement ∩ {z | 0 < z.re} = _
    rw [DiamCross.diamDiagram_complement, inter_assoc]
    congr 1
    ext z
    exact ⟨fun h => h.2, fun h => ⟨(ne_of_gt h : z.re ≠ 0), h⟩⟩
  · show (-1 : ℂ) ∈ (if (1 : ℕ) = 0 then (∅ : Set ℂ) else sphere 0 1 ∩ {z | z.re < 0})
    rw [if_neg one_ne_zero]
    exact ⟨by simp, by simp⟩
  · show (1 : ℂ) ∉ (if (1 : ℕ) = 0 then (∅ : Set ℂ) else sphere 0 1 ∩ {z | z.re < 0})
    rw [if_neg one_ne_zero]
    exact fun h => absurd h.2 (by simp)

/-- The star of a disc of nonzero colour is a nonempty part of the boundary circle of the disc
which contains no marked point; a disc of colour `0` has no star. -/
theorem star_subset (T : PlanarTangle) (i : Fin (T.diagram.n + 1)) :
    T.star i ⊆ frontier (T.diagram.disc i) \ ↑(T.diagram.marks i) ∧
      (T.diagram.colour i ≠ 0 → (T.star i).Nonempty) ∧ (T.diagram.colour i = 0 → T.star i = ∅) := by
  have hf : frontier (T.diagram.disc i) = T.diagram.chart i '' sphere 0 1 := by
    rw [PlanarDiagram.disc, ← (T.diagram.chart i).image_frontier,
      frontier_closedBall (0 : ℂ) one_ne_zero]
  by_cases h0 : T.diagram.colour i = 0
  · exact ⟨by rw [T.star_zero i h0]; exact empty_subset _, fun h => absurd h0 h,
      fun _ => T.star_zero i h0⟩
  · obtain ⟨⟨z, hz, hs⟩, -⟩ := T.star_spec i h0
    refine ⟨?_, fun _ => ⟨z, ?_⟩, fun h => absurd h h0⟩
    · rw [hs, hf]; exact connectedComponentIn_subset _ _
    · rw [hs]; exact mem_connectedComponentIn hz

/-- The star marks a white region: in a tangle without internal discs whose strings make up
the vertical diameter and whose right half disc is black, the star of the outer disc lies on
the left half of the unit circle. -/
theorem star_subset_of_black_right (T : PlanarTangle) (hn : T.diagram.n = 0)
    (hs : T.diagram.curves.support = segment ℝ (-I) I)
    (hb : T.black = ball 0 1 ∩ {z | 0 < z.re}) : T.star 0 ⊆ sphere 0 1 ∩ {z | z.re ≤ 0} := by
  have hc := complement_eq_of_support_eq_segment T.diagram hn hs
  by_cases h0 : T.diagram.colour 0 = 0
  · rw [T.star_zero 0 h0]; exact empty_subset _
  have h1 := (star_subset T 0).1
  obtain ⟨-, x, hx, hsub⟩ := T.star_spec 0 h0
  have hxre : x.re < 0 := by
    have hx1 : x ∈ ball (0 : ℂ) 1 ∩ {z | z.re ≠ 0} := hc ▸ hx.1
    rcases hx1.2.lt_or_gt with h | h
    · exact h
    · exact absurd (hb ▸ (⟨hx1.1, h⟩ : x ∈ ball (0 : ℂ) 1 ∩ {z | 0 < z.re})) hx.2
  have hcomp : connectedComponentIn T.diagram.complement x ⊆ {z | z.re ≤ 0} := by
    intro y hy
    by_contra hy0
    have hy0' : 0 < y.re := not_le.1 hy0
    obtain ⟨w, hw, hw0⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hx.1) hy Complex.continuous_re.continuousOn ⟨hxre.le, hy0'.le⟩
    have hwc : w ∈ ball (0 : ℂ) 1 ∩ {z | z.re ≠ 0} := hc ▸ connectedComponentIn_subset _ _ hw
    exact hwc.2 hw0
  intro z hz
  refine ⟨?_, ?_⟩
  · have := (h1 hz).1
    rwa [disc_zero, frontier_closedBall (0 : ℂ) one_ne_zero] at this
  · exact closure_minimal hcomp (isClosed_le Complex.continuous_re continuous_const) (hsub hz)

end Shading

/-! ### Diagrams of discs, marked points and strings -/

section Diagrams

open Metric
open scoped ContDiff

/-- The marked points of a disc lie on its boundary circle. -/
theorem marks_subset_frontier (D : PlanarDiagram) (i : Fin (D.n + 1)) :
    ↑(D.marks i) ⊆ frontier (D.disc i) := by
  rw [PlanarDiagram.disc, ← (D.chart i).image_frontier, frontier_closedBall (0 : ℂ) one_ne_zero]
  exact D.marks_sub i

/-- Different discs have no marked point in common. -/
theorem disjoint_marks (D : PlanarDiagram) {i j : Fin (D.n + 1)} (h : i ≠ j) :
    Disjoint (D.marks i) (D.marks j) := by
  have hsub : ∀ k : Fin (D.n + 1), ↑(D.marks k) ⊆ D.disc k := fun k =>
    (D.marks_sub k).trans (image_mono sphere_subset_closedBall)
  have h0 : ∀ k : Fin D.n, Disjoint (D.marks 0) (D.marks k.succ) := by
    intro k
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h1 : p ∈ sphere (0 : ℂ) 1 := by
      have := D.marks_sub 0 hp
      rwa [D.chart_zero, show ⇑(Homeomorph.refl ℂ) = id from rfl, image_id] at this
    have h2 : p ∈ ball (0 : ℂ) 1 := D.inside k (hsub k.succ hp')
    rw [mem_sphere_zero_iff_norm] at h1
    rw [mem_ball_zero_iff, h1] at h2
    exact lt_irrefl _ h2
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
  · exact absurd rfl h
  · exact h0 b
  · exact (h0 a).symm
  · rw [Finset.disjoint_left]
    intro p hp hp'
    exact Set.disjoint_left.1 (D.disjoint (fun hab => h (by rw [hab]))) (hsub _ hp) (hsub _ hp')

/-- Every string has two ends and every marked point is the end of one string: the number of
arcs of a diagram is the sum of the colours of its discs. -/
theorem card_arcs_eq_sum_colour (D : PlanarDiagram) : D.curves.m = ∑ i, D.colour i := by
  classical
  have himg : Finset.univ.image D.curves.endpoint = Finset.univ.biUnion D.marks := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, rfl⟩
      exact D.ends.mapsTo (mem_univ x)
    · rintro ⟨i, hi⟩
      obtain ⟨x, -, hx⟩ := D.ends.surjOn ⟨i, hi⟩
      exact ⟨x, hx⟩
  have h1 : (Finset.univ.image D.curves.endpoint).card = 2 * D.curves.m := by
    rw [Finset.card_image_of_injective _ (curveSystem_endpoint_injective D.curves),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have h2 : (Finset.univ.biUnion D.marks).card = ∑ i, 2 * D.colour i := by
    rw [Finset.card_biUnion fun i _ j _ hij => disjoint_marks D hij]
    exact Finset.sum_congr rfl fun i _ => D.card_marks i
  rw [himg, h2, ← Finset.mul_sum] at h1
  omega

/-- The diagram of the vertical diameter: no internal disc, an outer disc of colour `1` and
one arc, whose two end points are the two marked points. -/
theorem exists_diagram_diameter :
    ∃ D : PlanarDiagram, D.n = 0 ∧ D.colour 0 = 1 ∧ D.curves.m = 1 ∧
      D.curves.support = segment ℝ (-I) I :=
  ⟨DiamCross.diamDiagram, rfl, rfl, rfl, support_diamTangle⟩

/-- The strings of a diagram lie in the closed unit disc. -/
theorem support_subset_closedBall (D : PlanarDiagram) : D.curves.support ⊆ closedBall 0 1 := by
  intro z hz
  by_cases he : z ∈ range D.curves.endpoint
  · obtain ⟨x, rfl⟩ := he
    obtain ⟨i, hi⟩ := D.ends.mapsTo (mem_univ x)
    have h1 := (D.marks_sub i).trans (image_mono sphere_subset_closedBall) hi
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rwa [D.chart_zero, show ⇑(Homeomorph.refl ℂ) = id from rfl, image_id] at h1
    · exact ball_subset_closedBall (D.inside j h1)
  · exact ball_subset_closedBall (D.interior ⟨hz, he⟩).1

/-- A string that ends on the unit circle crosses it: its velocity there is not tangent to the
circle. -/
theorem transversal_outer (D : PlanarDiagram) (x : Fin D.curves.m × Bool)
    (hx : ‖D.curves.endpoint x‖ = 1) :
    (starRingEnd ℂ (D.curves.endpoint x) *
      deriv (D.curves.curve (.inl x.1)) (bif x.2 then 1 else 0)).re ≠ 0 := by
  have h := D.transversal x 0
    (by rw [D.chart_zero]; exact ⟨_, mem_sphere_zero_iff_norm.2 hx, rfl⟩)
  have hf : ∀ p : ℂ, fderiv ℝ (⇑(Homeomorph.refl ℂ)) p = ContinuousLinearMap.id ℝ ℂ :=
    fun p => fderiv_id
  rw [D.chart_zero, show (Homeomorph.refl ℂ).symm = Homeomorph.refl ℂ from rfl, hf] at h
  exact h

/-- The unit circle, traced once anticlockwise by `t ↦ exp (2 π i t)` for `0 ≤ t ≤ 1`. -/
theorem image_two_mul_loopCurve :
    (fun t => 2 * ExamplesSanity.loopCurve t) '' Icc (0 : ℝ) 1 = sphere (0 : ℂ) 1 := by
  have h1 : ExamplesSanity.loopCurve '' Icc (0 : ℝ) 1 = sphere (0 : ℂ) (1 / 2) := strings_loopTangle
  rw [← image_image (fun z : ℂ => 2 * z), h1]
  ext w
  simp only [mem_image, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [norm_mul, hz]; norm_num
  · intro hw
    exact ⟨w / 2, by rw [norm_div, hw]; norm_num, by ring⟩

/-- The discs of a diagram are smooth discs, without corners: the boundary of every disc is a
smooth simple closed curve with nowhere vanishing velocity. -/
theorem exists_smooth_frontier (D : PlanarDiagram) (i : Fin (D.n + 1)) :
    ∃ γ : ℝ → ℂ, ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧ Function.Periodic γ 1 ∧
      InjOn γ (Ico 0 1) ∧ γ '' Icc 0 1 = frontier (D.disc i) := by
  obtain ⟨h1, -, h3⟩ := D.chart_diffeo i
  have he : ContDiff ℝ ∞ fun t => 2 * ExamplesSanity.loopCurve t :=
    contDiff_const.mul (ExamplesSanity.loopCurves.smooth (.inr ⟨0, one_pos⟩))
  have hed : ∀ t, HasDerivAt (fun t => 2 * ExamplesSanity.loopCurve t)
      (2 * deriv ExamplesSanity.loopCurve t) t := fun t =>
    (ExamplesSanity.hasDerivAt_loopCurve t).differentiableAt.hasDerivAt.const_mul 2
  refine ⟨fun t => D.chart i (2 * ExamplesSanity.loopCurve t), h1.comp he, fun t => ?_,
    fun t => ?_, ?_, ?_⟩
  · have hc : HasDerivAt (fun t => D.chart i (2 * ExamplesSanity.loopCurve t))
        (fderiv ℝ (D.chart i) (2 * ExamplesSanity.loopCurve t)
          (2 * deriv ExamplesSanity.loopCurve t)) t :=
      (h1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hed t)
    rw [hc.deriv]
    intro h0
    have hv : (2 : ℂ) * deriv ExamplesSanity.loopCurve t ≠ 0 :=
      mul_ne_zero two_ne_zero (ExamplesSanity.loopCurves.regular (.inr ⟨0, one_pos⟩) t)
    have hker : LinearMap.ker
        (fderiv ℝ (D.chart i) (2 * ExamplesSanity.loopCurve t) : ℂ →ₗ[ℝ] ℂ) ≠ ⊥ := by
      intro hb
      have hm : (2 : ℂ) * deriv ExamplesSanity.loopCurve t ∈ LinearMap.ker
          (fderiv ℝ (D.chart i) (2 * ExamplesSanity.loopCurve t) : ℂ →ₗ[ℝ] ℂ) := h0
      rw [hb] at hm
      exact hv hm
    exact (h3 _).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hker)
  · show D.chart i (2 * ExamplesSanity.loopCurve (t + 1)) = _
    rw [ExamplesSanity.loopCurve_add_one]
  · intro s hs t ht h
    exact ExamplesSanity.loopCurves.injOn_loop ⟨0, one_pos⟩ hs ht
      (mul_left_cancel₀ two_ne_zero ((D.chart i).injective h))
  · rw [PlanarDiagram.disc, ← (D.chart i).image_frontier, frontier_closedBall (0 : ℂ) one_ne_zero,
      ← image_two_mul_loopCurve, image_image]

end Diagrams

/-! ### The shading next to the outer boundary -/

section OuterBlack

open Metric

/-- The open annulus between the circles of radii `r ≥ 0` and `1` is connected. -/
theorem isPreconnected_annulus {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
  have h : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo r 1 ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(‖z‖, Complex.arg z), ⟨⟨h1, h2⟩, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have hρ : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact Complex.norm_of_nonneg (by linarith)
      exact ⟨by rw [hρ]; exact h1, by rw [hρ]; exact h2⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- The black tangle without strings and internal discs is black next to the outer boundary. -/
theorem exists_isOuterBlack :
    ∃ T : PlanarTangle, T.diagram.n = 0 ∧ T.diagram.curves.support = ∅ ∧ T.IsOuterBlack :=
  ⟨ExamplesSanity.emptyTangle true, rfl, ExamplesSanity.emptyCurves_support,
    ExamplesSanity.zeroTangle_two_kinds.1⟩

/-- The white tangle without strings and internal discs is not black next to the outer
boundary. -/
theorem exists_not_isOuterBlack :
    ∃ T : PlanarTangle, T.diagram.n = 0 ∧ T.diagram.curves.support = ∅ ∧ ¬T.IsOuterBlack :=
  ⟨ExamplesSanity.emptyTangle false, rfl, ExamplesSanity.emptyCurves_support,
    ExamplesSanity.zeroTangle_two_kinds.2⟩

/-- Only the region next to the outer boundary counts: the tangle with one internal disc of
radius `1 / 2` and a black annulus around it is black next to the boundary, although the
centre of the disc is not black. -/
theorem exists_isOuterBlack_hole :
    ∃ T : PlanarTangle, T.diagram.n = 1 ∧ T.IsOuterBlack ∧ (0 : ℂ) ∉ T.black := by
  refine ⟨ExamplesSanity.holeTangle true, rfl, ⟨1 / 2, by norm_num, fun z hz => ?_⟩, ?_⟩
  · simpa [ExamplesSanity.holeTangle] using hz
  · simp [ExamplesSanity.holeTangle]

/-- The round loop tangle, black inside the loop of radius `1 / 2`, is white next to the outer
boundary: being black somewhere is not enough. -/
theorem exists_not_isOuterBlack_loop :
    ∃ T : PlanarTangle, T.black = ball 0 (1 / 2) ∧ ¬T.IsOuterBlack :=
  ⟨ExamplesSanity.loopTangle, rfl, ExamplesSanity.not_isOuterBlack_loopTangle⟩

/-- For a tangle without strings and internal discs, being black next to the outer boundary
means being black. -/
theorem isOuterBlack_iff_black_eq_ball (T : PlanarTangle) (hn : T.diagram.n = 0)
    (hs : T.diagram.curves.support = ∅) : T.IsOuterBlack ↔ T.black = ball 0 1 := by
  constructor
  · rintro ⟨r, hr, h⟩
    rcases black_eq_empty_or_ball T hn hs with he | he
    · have hmax : max r 0 < 1 := max_lt hr zero_lt_one
      have ht0 : 0 ≤ (max r 0 + 1) / 2 := by linarith [le_max_right r 0]
      have hnorm : ‖(((max r 0 + 1) / 2 : ℝ) : ℂ)‖ = (max r 0 + 1) / 2 :=
        Complex.norm_of_nonneg ht0
      have := h ⟨by rw [hnorm]; linarith [le_max_left r 0], by rw [hnorm]; linarith⟩
      rw [he] at this
      exact absurd this (notMem_empty _)
    · exact he
  · intro he
    exact ⟨0, zero_lt_one, fun z hz => by rw [he, mem_ball_zero_iff]; exact hz.2⟩

/-- The strings and the internal discs of a tangle whose outer disc has colour `0` stay away
from the unit circle: an open annulus along the circle lies in one region. -/
theorem exists_annulus_subset_complement (T : PlanarTangle) (h0 : T.diagram.colour 0 = 0) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} ⊆ T.diagram.complement := by
  set K : Set ℂ := T.diagram.curves.support ∪ ⋃ i : Fin T.diagram.n, T.diagram.disc i.succ with hK
  have hm0 : T.diagram.marks 0 = ∅ := by
    rw [← Finset.card_eq_zero, T.diagram.card_marks, h0]
  have hKc : IsCompact K :=
    (isCompact_support _).union (isCompact_iUnion fun i => (isCompact_disc T.diagram i.succ).1)
  have hKb : K ⊆ ball 0 1 := by
    rintro z (hz | hz)
    · by_cases he : z ∈ range T.diagram.curves.endpoint
      · obtain ⟨x, rfl⟩ := he
        obtain ⟨i, hi⟩ := T.diagram.ends.mapsTo (mem_univ x)
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rw [hm0] at hi; exact absurd hi (Finset.notMem_empty _)
        · obtain ⟨w, hw, hwe⟩ := T.diagram.marks_sub _ hi
          exact T.diagram.inside j ⟨w, sphere_subset_closedBall hw, hwe⟩
      · exact (T.diagram.interior ⟨hz, he⟩).1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact T.diagram.inside i hi
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ z ∈ K, ‖z‖ ≤ r := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, zero_lt_one, fun z hz => by rw [he] at hz; exact absurd hz (notMem_empty _)⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖z₀‖, norm_nonneg _, mem_ball_zero_iff.1 (hKb hz₀), fun z hz => hmax hz⟩
  refine ⟨r, hr0, hr1, fun z hz => ⟨mem_ball_zero_iff.2 hz.2, fun hzK => ?_⟩⟩
  exact absurd (hr z hzK) (not_le.2 hz.1)

/-- The source's two kinds of `0`-tangle: when the outer disc has colour `0`, the region next
to the outer boundary is either black or white. -/
theorem isOuterBlack_or_white (T : PlanarTangle) (h0 : T.diagram.colour 0 = 0) :
    T.IsOuterBlack ∨
      ∃ r < 1, {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} ⊆ T.diagram.complement \ T.black := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_annulus_subset_complement T h0
  by_cases hb : ∃ x, (r < ‖x‖ ∧ ‖x‖ < 1) ∧ x ∈ T.black
  · obtain ⟨x, hx, hxb⟩ := hb
    exact Or.inl ⟨r, hr1, fun z hz => T.black_union x hxb
      ((isPreconnected_annulus hr0).subset_connectedComponentIn hx hr hz)⟩
  · exact Or.inr ⟨r, hr1, fun z hz => ⟨hr hz, fun hzb => hb ⟨z, hz, hzb⟩⟩⟩

/-- A tangle is not both black and white next to its outer boundary. -/
theorem not_isOuterBlack_of_white (T : PlanarTangle) {r : ℝ} (hr : r < 1)
    (h : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} ⊆ T.diagram.complement \ T.black) : ¬T.IsOuterBlack := by
  rintro ⟨r', hr', h'⟩
  have hmax : max (max r r') 0 < 1 := max_lt (max_lt hr hr') zero_lt_one
  set t : ℝ := (max (max r r') 0 + 1) / 2 with ht
  have ht0 : 0 ≤ t := by have := le_max_right (max r r') 0; rw [ht]; linarith
  have hnorm : ‖((t : ℝ) : ℂ)‖ = t := Complex.norm_of_nonneg ht0
  have h1 : r < t := by
    have := (le_max_left r r').trans (le_max_left (max r r') 0); rw [ht]; linarith
  have h2 : r' < t := by
    have := (le_max_right r r').trans (le_max_left (max r r') 0); rw [ht]; linarith
  have h3 : t < 1 := by rw [ht]; linarith
  exact (h ⟨by rw [hnorm]; exact h1, by rw [hnorm]; exact h3⟩).2
    (h' ⟨by rw [hnorm]; exact h2, by rw [hnorm]; exact h3⟩)

end OuterBlack

/-! ### Diffeomorphic tangles -/

section Diffeomorphic

open Metric

/-- The inverse of a homeomorphism undoes its images. -/
theorem symm_image_image (φ : ℂ ≃ₜ ℂ) (s : Set ℂ) : φ.symm '' (φ '' s) = s := by
  rw [← image_comp, φ.symm_comp_self, image_id]

/-- Every tangle is diffeomorphic to itself. -/
theorem equiv_refl (T : PlanarTangle) : T.Equiv T :=
  ExamplesSanity.equiv_refl T

/-- Being diffeomorphic is symmetric: the inverse diffeomorphism carries the second tangle onto
the first. -/
theorem equiv_symm {T S : PlanarTangle} (h : T.Equiv S) : S.Equiv T := by
  obtain ⟨φ, hφ, hB, hn, hd, hs, hb⟩ := h
  refine ⟨φ.symm, isOrientedDiffeo_symm hφ, ?_, hn.symm, fun i j hij => ?_, ?_, ?_⟩
  · rw [← hB, symm_image_image, hB]
  · obtain ⟨h1, h2, h3, h4⟩ := hd j i hij.symm
    exact ⟨by rw [← h1, symm_image_image], h2.symm, by rw [← h3, symm_image_image],
      by rw [← h4, symm_image_image]⟩
  · rw [← hs, symm_image_image]
  · rw [← hb, symm_image_image]

/-- Being diffeomorphic is transitive: diffeomorphisms compose. -/
theorem equiv_trans {T S R : PlanarTangle} (h : T.Equiv S) (h' : S.Equiv R) : T.Equiv R := by
  obtain ⟨φ, hφ, hB, hn, hd, hs, hb⟩ := h
  obtain ⟨ψ, hψ, hB', hn', hd', hs', hb'⟩ := h'
  have hc : ∀ s : Set ℂ, (φ.trans ψ) '' s = ψ '' (φ '' s) := fun s => by
    rw [← image_comp]; rfl
  refine ⟨φ.trans ψ, isOrientedDiffeo_trans hφ hψ, ?_, hn.trans hn', fun i k hik => ?_, ?_, ?_⟩
  · rw [hc, hB, hB']
  · obtain ⟨h1, h2, h3, h4⟩ := hd i ⟨i, by have := i.isLt; omega⟩ rfl
    obtain ⟨h1', h2', h3', h4'⟩ := hd' ⟨i, by have := i.isLt; omega⟩ k hik
    exact ⟨by rw [hc, h1, h1'], h2.trans h2', by rw [hc, h3, h3'], by rw [hc, h4, h4']⟩
  · rw [hc, hs, hs']
  · rw [hc, hb, hb']

/-- The relation of being diffeomorphic is an equivalence relation on tangles. -/
theorem equivalence_equiv : Equivalence PlanarTangle.Equiv :=
  ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- Diffeomorphic tangles have the same number of internal discs, and their discs have the
same colours in the same order. -/
theorem colour_eq_of_equiv {T S : PlanarTangle} (h : T.Equiv S) :
    T.diagram.n = S.diagram.n ∧ ∀ (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1)),
      (i : ℕ) = j → T.diagram.colour i = S.diagram.colour j := by
  obtain ⟨φ, -, -, hn, hd, -, -⟩ := h
  exact ⟨hn, fun i j hij => (hd i j hij).2.1⟩

/-- A diffeomorphism of tangles carries the strings onto the strings and the black regions onto
the black regions: of two diffeomorphic tangles both have strings or none has, and both have
black regions or none has. -/
theorem support_eq_empty_iff_of_equiv {T S : PlanarTangle} (h : T.Equiv S) :
    (T.diagram.curves.support = ∅ ↔ S.diagram.curves.support = ∅) ∧
      (T.black = ∅ ↔ S.black = ∅) := by
  obtain ⟨φ, -, -, -, -, hs, hb⟩ := h
  exact ⟨by rw [← hs, image_eq_empty], by rw [← hb, image_eq_empty]⟩

/-- The source's two kinds of `0`-tangle are not diffeomorphic: two tangles with the same discs,
marked points and strings, all of colour `0`, which differ in their shading. -/
theorem exists_same_diagram_not_equiv :
    ∃ T S : PlanarTangle, T.diagram = S.diagram ∧ (∀ i, T.diagram.colour i = 0) ∧ ¬T.Equiv S := by
  refine ⟨ExamplesSanity.emptyTangle true, ExamplesSanity.emptyTangle false, rfl, fun _ => rfl,
    fun h => ?_⟩
  have h1 := (support_eq_empty_iff_of_equiv h).2.2 rfl
  have h2 : (0 : ℂ) ∈ (ExamplesSanity.emptyTangle true).black :=
    ExamplesSanity.emptyTangle_black_mem
  rw [h1] at h2
  exact h2

/-- The number of internal discs is an invariant: a white tangle without strings which has one
internal disc is not diffeomorphic to a white tangle without strings and without internal
discs. -/
theorem exists_not_equiv_of_n :
    ∃ T S : PlanarTangle, T.diagram.n = 1 ∧ S.diagram.n = 0 ∧ T.black = ∅ ∧ S.black = ∅ ∧
      T.diagram.curves.support = ∅ ∧ S.diagram.curves.support = ∅ ∧ ¬T.Equiv S :=
  ⟨ExamplesSanity.holeTangle false, ExamplesSanity.emptyTangle false, rfl, rfl, rfl, rfl,
    ExamplesSanity.emptyCurves_support, ExamplesSanity.emptyCurves_support,
    fun h => absurd (colour_eq_of_equiv h).1 one_ne_zero⟩

/-- A diffeomorphism of the plane which preserves the closed unit disc preserves the open unit
disc. -/
theorem image_ball_of_image_closedBall {φ : ℂ ≃ₜ ℂ} (h : φ '' closedBall 0 1 = closedBall 0 1) :
    φ '' ball 0 1 = ball 0 1 := by
  rw [← interior_closedBall (0 : ℂ) one_ne_zero, φ.image_interior, h]

/-- Being black next to the outer boundary is an invariant of diffeomorphic tangles. -/
theorem isOuterBlack_of_equiv {T S : PlanarTangle} (h : T.Equiv S) (hT : T.IsOuterBlack) :
    S.IsOuterBlack := by
  obtain ⟨φ, -, hB, -, -, -, hb⟩ := h
  obtain ⟨r, hr, hsub⟩ := hT
  set ρ : ℝ := max r 0 with hρ
  have hρ1 : ρ < 1 := max_lt hr zero_lt_one
  have hKb : φ '' closedBall 0 ρ ⊆ ball 0 1 := by
    rw [← image_ball_of_image_closedBall hB]
    exact image_mono (closedBall_subset_ball hρ1)
  have hKc : IsCompact (φ '' closedBall 0 ρ) := (isCompact_closedBall 0 ρ).image φ.continuous
  obtain ⟨z₀, hz₀, hmax⟩ := hKc.exists_isMaxOn
    ⟨φ 0, 0, mem_closedBall_self (le_max_right r 0), rfl⟩ continuous_norm.continuousOn
  refine ⟨‖z₀‖, mem_ball_zero_iff.1 (hKb hz₀), fun z hz => ?_⟩
  have hzb : z ∈ φ '' ball 0 1 := by
    rw [image_ball_of_image_closedBall hB, mem_ball_zero_iff]; exact hz.2
  obtain ⟨w, hw, rfl⟩ := hzb
  rw [← hb]
  refine ⟨w, hsub ⟨?_, mem_ball_zero_iff.1 hw⟩, rfl⟩
  by_contra hle
  have hwK : φ w ∈ φ '' closedBall 0 ρ :=
    ⟨w, mem_closedBall_zero_iff.2 ((not_lt.1 hle).trans (le_max_left r 0)), rfl⟩
  exact absurd (hmax hwK) (not_le.2 hz.1)

end Diffeomorphic

/-! ### Rotated tangles -/

section Rotation

open Metric
open scoped ContDiff

/-- Multiplication by a complex number `c` of norm `1`: the rotation of the plane about the
origin through the argument of `c`. -/
noncomputable def rotation (c : ℂ) (hc : ‖c‖ = 1) : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ c fun h => by rw [h, norm_zero] at hc; exact zero_ne_one hc

theorem rotation_apply (c : ℂ) (hc : ‖c‖ = 1) (z : ℂ) : rotation c hc z = c * z := rfl

theorem norm_rotation (c : ℂ) (hc : ‖c‖ = 1) (z : ℂ) : ‖rotation c hc z‖ = ‖z‖ := by
  rw [rotation_apply, norm_mul, hc, one_mul]

theorem isOrientedDiffeo_rotation (c : ℂ) (hc : ‖c‖ = 1) : IsOrientedDiffeo (rotation c hc) :=
  isOrientedDiffeo_mulLeft₀ c _

/-- A rotation preserves every set described by the distance to the origin. -/
theorem rotation_image_norm (c : ℂ) (hc : ‖c‖ = 1) (P : ℝ → Prop) :
    rotation c hc '' {z | P ‖z‖} = {z | P ‖z‖} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    show P ‖rotation c hc z‖
    rw [norm_rotation]; exact hz
  · intro hw
    refine ⟨(rotation c hc).symm w, ?_, (rotation c hc).apply_symm_apply w⟩
    show P ‖(rotation c hc).symm w‖
    rw [← norm_rotation c hc, (rotation c hc).apply_symm_apply]; exact hw

theorem rotation_image_closedBall (c : ℂ) (hc : ‖c‖ = 1) :
    rotation c hc '' closedBall 0 1 = closedBall 0 1 := by
  have h : closedBall (0 : ℂ) 1 = {z | ‖z‖ ≤ 1} := by ext; simp
  rw [h]; exact rotation_image_norm c hc (· ≤ 1)

theorem rotation_image_ball (c : ℂ) (hc : ‖c‖ = 1) : rotation c hc '' ball 0 1 = ball 0 1 := by
  have h : ball (0 : ℂ) 1 = {z | ‖z‖ < 1} := by ext; simp
  rw [h]; exact rotation_image_norm c hc (· < 1)

theorem rotation_image_sphere (c : ℂ) (hc : ‖c‖ = 1) :
    rotation c hc '' sphere 0 1 = sphere 0 1 := by
  have h : sphere (0 : ℂ) 1 = {z | ‖z‖ = 1} := by ext; simp
  rw [h]; exact rotation_image_norm c hc (· = 1)

/-- The rotated curve system. -/
noncomputable def rotateCurves (c : ℂ) (hc : ‖c‖ = 1) (C : CurveSystem) : CurveSystem where
  m := C.m
  l := C.l
  curve := fun s t => rotation c hc (C.curve s t)
  smooth := fun s => contDiff_const.mul (C.smooth s)
  regular := fun s t => by
    have hd : HasDerivAt (fun t => c * C.curve s t) (c * deriv (C.curve s) t) t :=
      ((C.smooth s).differentiable (by simp) t).hasDerivAt.const_mul c
    have he : deriv (fun t => rotation c hc (C.curve s t)) t = c * deriv (C.curve s) t := hd.deriv
    rw [he]
    exact mul_ne_zero (fun h => by rw [h, norm_zero] at hc; exact zero_ne_one hc) (C.regular s t)
  injOn_arc := fun a t ht t' ht' h => C.injOn_arc a ht ht' ((rotation c hc).injective h)
  periodic := fun k t => congrArg (rotation c hc) (C.periodic k t)
  injOn_loop := fun k t ht t' ht' h => C.injOn_loop k ht ht' ((rotation c hc).injective h)
  disjoint := fun s s' h => by
    have hi : ∀ s, (fun t => rotation c hc (C.curve s t)) '' Icc (0 : ℝ) 1 =
        rotation c hc '' (C.curve s '' Icc 0 1) :=
      fun s => (image_image (rotation c hc) (C.curve s) _).symm
    show Disjoint ((fun t => rotation c hc (C.curve s t)) '' Icc (0 : ℝ) 1)
      ((fun t => rotation c hc (C.curve s' t)) '' Icc (0 : ℝ) 1)
    rw [hi, hi]
    exact (disjoint_image_iff (rotation c hc).injective).2 (C.disjoint h)

theorem deriv_rotateCurves (c : ℂ) (hc : ‖c‖ = 1) (C : CurveSystem) (s : Fin C.m ⊕ Fin C.l)
    (t : ℝ) : deriv ((rotateCurves c hc C).curve s) t = c * deriv (C.curve s) t :=
  (((C.smooth s).differentiable (by simp) t).hasDerivAt.const_mul c).deriv

theorem support_rotateCurves (c : ℂ) (hc : ‖c‖ = 1) (C : CurveSystem) :
    (rotateCurves c hc C).support = rotation c hc '' C.support := by
  rw [CurveSystem.support, CurveSystem.support, image_iUnion]
  exact iUnion_congr fun s => (image_image (rotation c hc) (C.curve s) _).symm

theorem range_endpoint_rotateCurves (c : ℂ) (hc : ‖c‖ = 1) (C : CurveSystem) :
    range (rotateCurves c hc C).endpoint = rotation c hc '' range C.endpoint :=
  range_comp (rotation c hc) C.endpoint

/-- The charts of the rotated diagram: the outer disc keeps the identity, the internal discs
are rotated. -/
noncomputable def rotateChart (c : ℂ) (hc : ‖c‖ = 1) (D : PlanarDiagram) (i : Fin (D.n + 1)) :
    ℂ ≃ₜ ℂ :=
  if i = 0 then Homeomorph.refl ℂ else (D.chart i).trans (rotation c hc)

theorem rotateChart_image (c : ℂ) (hc : ‖c‖ = 1) (D : PlanarDiagram) (i : Fin (D.n + 1))
    (P : ℝ → Prop) :
    rotateChart c hc D i '' {z | P ‖z‖} = rotation c hc '' (D.chart i '' {z | P ‖z‖}) := by
  by_cases h : i = 0
  · subst h
    have e : ∀ s : Set ℂ, (Homeomorph.refl ℂ) '' s = s := fun s => image_id s
    rw [rotateChart, if_pos rfl, D.chart_zero, e, rotation_image_norm]
  · rw [rotateChart, if_neg h]
    exact image_comp (rotation c hc) (D.chart i) _

theorem rotateChart_image_closedBall (c : ℂ) (hc : ‖c‖ = 1) (D : PlanarDiagram)
    (i : Fin (D.n + 1)) :
    rotateChart c hc D i '' closedBall 0 1 = rotation c hc '' (D.chart i '' closedBall 0 1) := by
  have h : closedBall (0 : ℂ) 1 = {z | ‖z‖ ≤ 1} := by ext; simp
  rw [h]; exact rotateChart_image c hc D i (· ≤ 1)

theorem rotateChart_image_sphere (c : ℂ) (hc : ‖c‖ = 1) (D : PlanarDiagram)
    (i : Fin (D.n + 1)) :
    rotateChart c hc D i '' sphere 0 1 = rotation c hc '' (D.chart i '' sphere 0 1) := by
  have h : sphere (0 : ℂ) 1 = {z | ‖z‖ = 1} := by ext; simp
  rw [h]; exact rotateChart_image c hc D i (· = 1)

/-- A rotation does not change whether a vector at a point of the unit circle is tangent to
the circle. -/
theorem conj_rotation_mul (c : ℂ) (hc : ‖c‖ = 1) (p v : ℂ) :
    starRingEnd ℂ (c * p) * (c * v) = starRingEnd ℂ p * v := by
  have h1 : starRingEnd ℂ c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]; simp
  rw [map_mul]
  calc starRingEnd ℂ c * starRingEnd ℂ p * (c * v)
      = (starRingEnd ℂ c * c) * (starRingEnd ℂ p * v) := by ring
    _ = starRingEnd ℂ p * v := by rw [h1, one_mul]

/-- The rotated diagram: the internal discs, the marked points and the strings of a diagram are
turned about the origin. -/
noncomputable def rotateDiagram (c : ℂ) (hc : ‖c‖ = 1) (D : PlanarDiagram) : PlanarDiagram where
  n := D.n
  chart := rotateChart c hc D
  chart_diffeo := fun i => by
    unfold rotateChart
    split_ifs
    · exact isOrientedDiffeo_refl
    · exact isOrientedDiffeo_trans (D.chart_diffeo i) (isOrientedDiffeo_rotation c hc)
  chart_zero := if_pos rfl
  inside := fun i => by
    rw [rotateChart_image_closedBall, ← rotation_image_ball c hc]
    exact image_mono (D.inside i)
  disjoint := fun i j h => by
    show Disjoint (rotateChart c hc D i.succ '' closedBall 0 1)
      (rotateChart c hc D j.succ '' closedBall 0 1)
    rw [rotateChart_image_closedBall, rotateChart_image_closedBall]
    exact (disjoint_image_iff (rotation c hc).injective).2 (D.disjoint h)
  colour := D.colour
  marks := fun i => (D.marks i).map ⟨rotation c hc, (rotation c hc).injective⟩
  card_marks := fun i => by rw [Finset.card_map, D.card_marks]
  marks_sub := fun i => by
    rw [Finset.coe_map, rotateChart_image_sphere]
    exact image_mono (D.marks_sub i)
  curves := rotateCurves c hc D.curves
  interior := by
    rw [support_rotateCurves, range_endpoint_rotateCurves, ← image_sdiff (rotation c hc).injective]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := D.interior hz
    refine ⟨?_, fun h => ?_⟩
    · rw [← rotation_image_ball c hc]; exact ⟨z, h1, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      rw [rotateChart_image_closedBall] at hi
      obtain ⟨w, hw, hwz⟩ := hi
      rw [(rotation c hc).injective hwz] at hw
      exact h2 (mem_iUnion.2 ⟨i, hw⟩)
  transversal := fun x i hx => by
    have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc; exact zero_ne_one hc
    have hx' : D.curves.endpoint x ∈ D.chart i '' sphere 0 1 := by
      rw [rotateChart_image_sphere] at hx
      obtain ⟨w, hw, hwz⟩ := hx
      have hwe : w = D.curves.endpoint x := (rotation c hc).injective hwz
      rw [← hwe]; exact hw
    have hD := D.transversal x i hx'
    have hder : deriv ((rotateCurves c hc D.curves).curve (Sum.inl x.1)) (bif x.2 then 1 else 0) =
        c * deriv (D.curves.curve (Sum.inl x.1)) (bif x.2 then 1 else 0) :=
      deriv_rotateCurves c hc D.curves _ _
    rw [hder]
    show (starRingEnd ℂ ((rotateChart c hc D i).symm (c * D.curves.endpoint x)) *
      fderiv ℝ (rotateChart c hc D i).symm (c * D.curves.endpoint x)
        (c * deriv (D.curves.curve (.inl x.1)) (bif x.2 then 1 else 0))).re ≠ 0
    by_cases h : i = 0
    · subst h
      have hf : ∀ p : ℂ, fderiv ℝ (⇑(Homeomorph.refl ℂ)) p = ContinuousLinearMap.id ℝ ℂ :=
        fun p => fderiv_id
      have e1 : (rotateChart c hc D 0).symm = Homeomorph.refl ℂ := by
        rw [rotateChart, if_pos rfl]; rfl
      rw [D.chart_zero, show (Homeomorph.refl ℂ).symm = Homeomorph.refl ℂ from rfl, hf] at hD
      rw [e1, hf]
      show (starRingEnd ℂ (c * D.curves.endpoint x) *
        (c * deriv (D.curves.curve (.inl x.1)) (bif x.2 then 1 else 0))).re ≠ 0
      rw [conj_rotation_mul c hc]
      exact hD
    · have e1 : (rotateChart c hc D i).symm = (rotation c hc).symm.trans (D.chart i).symm := by
        rw [rotateChart, if_neg h]; rfl
      have hs : (rotation c hc).symm (c * D.curves.endpoint x) = D.curves.endpoint x :=
        (rotation c hc).symm_apply_apply _
      have hL : HasFDerivAt (⇑(rotation c hc).symm) (ContinuousLinearMap.mul ℝ ℂ c⁻¹)
          (c * D.curves.endpoint x) := (ContinuousLinearMap.mul ℝ ℂ c⁻¹).hasFDerivAt
      have hg : HasFDerivAt (⇑(D.chart i).symm)
          (fderiv ℝ (D.chart i).symm (D.curves.endpoint x))
          ((rotation c hc).symm (c * D.curves.endpoint x)) := by
        rw [hs]
        exact ((D.chart_diffeo i).2.1.differentiable (by simp) _).hasFDerivAt
      have hcomp := (hg.comp (c * D.curves.endpoint x) hL).fderiv
      rw [e1]
      show (starRingEnd ℂ ((D.chart i).symm ((rotation c hc).symm (c * D.curves.endpoint x))) *
        fderiv ℝ (⇑(D.chart i).symm ∘ ⇑(rotation c hc).symm) (c * D.curves.endpoint x)
          (c * deriv (D.curves.curve (.inl x.1)) (bif x.2 then 1 else 0))).re ≠ 0
      rw [hcomp, hs]
      show (starRingEnd ℂ ((D.chart i).symm (D.curves.endpoint x)) *
        fderiv ℝ (D.chart i).symm (D.curves.endpoint x)
          (c⁻¹ * (c * deriv (D.curves.curve (.inl x.1)) (bif x.2 then 1 else 0)))).re ≠ 0
      rw [inv_mul_cancel_left₀ hc0]
      exact hD
  ends := by
    have hset : {p | ∃ i, p ∈ (D.marks i).map ⟨rotation c hc, (rotation c hc).injective⟩} =
        rotation c hc '' {p | ∃ i, p ∈ D.marks i} := by
      ext p
      simp only [mem_ofPred_eq, Finset.mem_map, Function.Embedding.coeFn_mk, mem_image]
      constructor
      · rintro ⟨i, q, hq, rfl⟩; exact ⟨q, ⟨i, hq⟩, rfl⟩
      · rintro ⟨q, ⟨i, hq⟩, rfl⟩; exact ⟨i, q, hq, rfl⟩
    rw [hset]
    exact ((rotation c hc).injective.injOn.bijOn_image).comp D.ends

theorem complement_rotateDiagram (c : ℂ) (hc : ‖c‖ = 1) (D : PlanarDiagram) :
    (rotateDiagram c hc D).complement = rotation c hc '' D.complement := by
  have hdisc : ∀ i : Fin D.n, (rotateDiagram c hc D).disc i.succ =
      rotation c hc '' D.disc i.succ := fun i => rotateChart_image_closedBall c hc D i.succ
  show ball 0 1 \ ((rotateCurves c hc D.curves).support ∪
    ⋃ i : Fin D.n, (rotateDiagram c hc D).disc i.succ) = _
  rw [support_rotateCurves, iUnion_congr hdisc, ← image_iUnion, ← image_union,
    PlanarDiagram.complement, image_sdiff (rotation c hc).injective, rotation_image_ball]

/-- The rotated tangle: a tangle turned about the origin, with its shading and its stars. -/
noncomputable def rotateTangle (c : ℂ) (hc : ‖c‖ = 1) (T : PlanarTangle) : PlanarTangle where
  diagram := rotateDiagram c hc T.diagram
  black := rotation c hc '' T.black
  black_sub := by rw [complement_rotateDiagram]; exact image_mono T.black_sub
  black_union := by
    rintro _ ⟨w, hw, rfl⟩
    rw [complement_rotateDiagram, ← (rotation c hc).image_connectedComponentIn (T.black_sub hw)]
    exact image_mono (T.black_union w hw)
  alternate := by
    rw [complement_rotateDiagram]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hmeet
    rw [← (rotation c hc).image_connectedComponentIn hx,
      ← (rotation c hc).image_connectedComponentIn hy] at hne hmeet
    rw [← (rotation c hc).image_closure, ← (rotation c hc).image_closure,
      ← image_inter (rotation c hc).injective, image_nonempty] at hmeet
    rw [(rotation c hc).injective.mem_set_image, (rotation c hc).injective.mem_set_image]
    exact T.alternate x hx y hy (fun h => hne (by rw [h])) hmeet
  star := fun i => rotation c hc '' T.star i
  star_zero := fun i h => by rw [T.star_zero i h, image_empty]
  star_spec := fun i h => by
    obtain ⟨⟨z, hz, hs⟩, x, hx, hsub⟩ := T.star_spec i h
    have hset : (rotateDiagram c hc T.diagram).chart i '' sphere 0 1 \
        ↑((rotateDiagram c hc T.diagram).marks i) =
        rotation c hc '' (T.diagram.chart i '' sphere 0 1 \ ↑(T.diagram.marks i)) := by
      rw [image_sdiff (rotation c hc).injective]
      congr 1
      · exact rotateChart_image_sphere c hc T.diagram i
      · exact Finset.coe_map _ _
    refine ⟨⟨rotation c hc z, ?_, ?_⟩, rotation c hc x, ?_, ?_⟩
    · rw [hset]; exact ⟨z, hz, rfl⟩
    · rw [hset, ← (rotation c hc).image_connectedComponentIn hz, hs]
    · rw [complement_rotateDiagram, ← image_sdiff (rotation c hc).injective]
      exact ⟨x, hx, rfl⟩
    · rw [complement_rotateDiagram, ← (rotation c hc).image_connectedComponentIn hx.1,
        ← (rotation c hc).image_closure]
      exact image_mono hsub

/-- A tangle is diffeomorphic to each of its rotations about the centre of the disc. -/
theorem equiv_rotateTangle (c : ℂ) (hc : ‖c‖ = 1) (T : PlanarTangle) :
    T.Equiv (rotateTangle c hc T) := by
  refine ⟨rotation c hc, isOrientedDiffeo_rotation c hc, rotation_image_closedBall c hc, rfl,
    fun i j hij => ?_, (support_rotateCurves c hc _).symm, rfl⟩
  obtain rfl : i = j := Fin.ext hij
  exact ⟨(rotateChart_image_closedBall c hc T.diagram i).symm, rfl,
    (Finset.coe_map ⟨rotation c hc, (rotation c hc).injective⟩ (T.diagram.marks i)).symm, rfl⟩

theorem rotation_image_segment (c : ℂ) (hc : ‖c‖ = 1) (a b : ℂ) :
    rotation c hc '' segment ℝ a b = segment ℝ (c * a) (c * b) := by
  rw [segment_eq_image, segment_eq_image, image_image]
  refine image_congr fun t _ => ?_
  show c * ((1 - t) • a + t • b) = (1 - t) • (c * a) + t • (c * b)
  simp only [Complex.real_smul]
  ring

/-- A quarter turn: the tangle of the vertical diameter, black on the right, is diffeomorphic
to a tangle of the horizontal diameter, black below. -/
theorem exists_equiv_quarter_turn :
    ∃ T S : PlanarTangle, T.diagram.curves.support = segment ℝ (-I) I ∧
      S.diagram.curves.support = segment ℝ (-1) 1 ∧ T.black = ball 0 1 ∩ {z | 0 < z.re} ∧
      S.black = ball 0 1 ∩ {z | z.im < 0} ∧ T.Equiv S := by
  have hc : ‖(-I : ℂ)‖ = 1 := by simp
  obtain ⟨T, -, hs, hb, -, -⟩ := exists_black_right
  refine ⟨T, rotateTangle (-I) hc T, hs, ?_, hb, ?_, equiv_rotateTangle (-I) hc T⟩
  · show (rotateCurves (-I) hc T.diagram.curves).support = _
    rw [support_rotateCurves, hs, rotation_image_segment]
    congr 1 <;> simp
  · show rotation (-I) hc '' T.black = _
    rw [hb]
    ext w
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_rotation]; exact mem_ball_zero_iff.1 hz1
      · show (-I * z).im < 0
        simpa using hz2
    · rintro ⟨hw1, hw2⟩
      refine ⟨I * w, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul]; exact mem_ball_zero_iff.1 hw1
      · show 0 < (I * w).re
        simpa using hw2
      · show -I * (I * w) = w
        rw [← mul_assoc]; simp

/-- A labelled tangle and the tangle rotated with its labels have one class in `T_k(L)`. -/
theorem tangleClass_rotate {L : ℕ → Type} {k : ℕ} (c : ℂ) (hc : ‖c‖ = 1)
    (T : LabelledPlanarTangle L) (h : T.diagram.colour 0 = k ∧ (k = 0 → ¬T.IsOuterBlack))
    (h' : (rotateTangle c hc T.toPlanarTangle).diagram.colour 0 = k ∧
      (k = 0 → ¬(rotateTangle c hc T.toPlanarTangle).IsOuterBlack)) :
    (Quot.mk _ ⟨T, h⟩ : TangleClasses L k) =
      Quot.mk _ ⟨⟨rotateTangle c hc T.toPlanarTangle, T.label⟩, h'⟩ := by
  obtain ⟨φ, hφ, hB, -, hd, hs, hb⟩ := equiv_rotateTangle c hc T.toPlanarTangle
  refine Quot.sound ⟨Equiv.refl _, ⟨φ, hφ, hB, fun i j hij => hd i j ?_, hs, hb⟩, fun i => rfl⟩
  rcases hij with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩ <;> rfl

/-- Two different pictures, a vertical and a horizontal diameter, are one element of `T_1(L)`,
whatever the labels. -/
theorem tangleClass_quarter_turn (L : ℕ → Type) :
    ∃ T S : {T : LabelledPlanarTangle L //
        T.diagram.colour 0 = 1 ∧ ((1 : ℕ) = 0 → ¬T.IsOuterBlack)},
      T.1.diagram.curves.support = segment ℝ (-I) I ∧
      S.1.diagram.curves.support = segment ℝ (-1) 1 ∧
      (Quot.mk _ T : TangleClasses L 1) = Quot.mk _ S := by
  have hc : ‖(-I : ℂ)‖ = 1 := by simp
  let T : LabelledPlanarTangle L := ⟨DiamCross.diamTangle, fun i => i.elim0⟩
  have h : T.diagram.colour 0 = 1 ∧ ((1 : ℕ) = 0 → ¬T.IsOuterBlack) :=
    ⟨rfl, fun h => absurd h one_ne_zero⟩
  have h' : (rotateTangle (-I) hc T.toPlanarTangle).diagram.colour 0 = 1 ∧
      ((1 : ℕ) = 0 → ¬(rotateTangle (-I) hc T.toPlanarTangle).IsOuterBlack) :=
    ⟨rfl, fun h => absurd h one_ne_zero⟩
  refine ⟨⟨T, h⟩, ⟨⟨rotateTangle (-I) hc T.toPlanarTangle, T.label⟩, h'⟩, support_diamTangle,
    ?_, tangleClass_rotate (-I) hc T h h'⟩
  show (rotateCurves (-I) hc DiamCross.diamTangle.diagram.curves).support = _
  rw [support_rotateCurves, support_diamTangle, rotation_image_segment]
  congr 1 <;> simp

end Rotation

/-! ### Composition of tangles -/

section Composition

open Metric

/-- A tangle is inserted into an internal disc: the index of the disc is at least `1` and at
most the number of internal discs of the first tangle. -/
theorem isComposite_index {T S R : PlanarTangle} {i : ℕ} (h : T.IsComposite i S R) :
    1 ≤ i ∧ i ≤ T.diagram.n := by
  obtain ⟨T', S', ψ, t, hT, -, -, hti, ht0, -⟩ := h
  have hn := (colour_eq_of_equiv hT).1
  have hlt := t.isLt
  have h0 : (t : ℕ) ≠ 0 := fun h => ht0 (Fin.ext h)
  omega

/-- The disc into which a tangle is inserted disappears, and the internal discs of the inserted
tangle are added: the composite has `n + n' - 1` internal discs. -/
theorem isComposite_n {T S R : PlanarTangle} {i : ℕ} (h : T.IsComposite i S R) :
    R.diagram.n + 1 = T.diagram.n + S.diagram.n := by
  obtain ⟨T', S', ψ, t, hT, hS, -, -, -, -, -, -, hn, -⟩ := h
  rw [hn, (colour_eq_of_equiv hT).1, (colour_eq_of_equiv hS).1]

/-- The composite `T ∘_i S` is allowed only when the colour of the disc `D_i` of `T` is the
colour of the outer disc of `S`, and the composite has the colour of `T`. -/
theorem isComposite_colour {T S R : PlanarTangle} {i : ℕ} (h : T.IsComposite i S R) :
    (∃ t : Fin (T.diagram.n + 1), (t : ℕ) = i ∧ T.diagram.colour t = S.diagram.colour 0) ∧
      R.diagram.colour 0 = T.diagram.colour 0 := by
  obtain ⟨T', S', ψ, t, hT, hS, -, hti, ht0, -, hm, -, -, hj, -⟩ := h
  have hn := (colour_eq_of_equiv hT).1
  have hpos : 0 < i := by
    have h0 : (t : ℕ) ≠ 0 := fun h => ht0 (Fin.ext h)
    omega
  have hc : S'.diagram.colour 0 = T'.diagram.colour t := by
    have h1 : (ψ '' ↑(S'.diagram.marks 0)).ncard = (S'.diagram.marks 0).card := by
      rw [ncard_image_of_injective _ ψ.injective, ncard_coe_finset]
    rw [hm, ncard_coe_finset, T'.diagram.card_marks, S'.diagram.card_marks] at h1
    omega
  refine ⟨⟨⟨i, by have := t.isLt; omega⟩, rfl, ?_⟩, ?_⟩
  · rw [(colour_eq_of_equiv hT).2 ⟨i, by have := t.isLt; omega⟩ t hti.symm, ← hc]
    exact ((colour_eq_of_equiv hS).2 0 0 rfl).symm
  · rw [(hj 0 0 (fun h => ht0 h.symm) (by simp [hpos])).2.1]
    exact ((colour_eq_of_equiv hT).2 0 0 rfl).symm

/-- Composites are computed on any tangles of the classes: diffeomorphic tangles have the same
composites. -/
theorem isComposite_of_equiv {T T₁ S S₁ R : PlanarTangle} {i : ℕ} (hT : T₁.Equiv T)
    (hS : S₁.Equiv S) (h : T.IsComposite i S R) : T₁.IsComposite i S₁ R := by
  obtain ⟨T', S', ψ, t, hT', hS', rest⟩ := h
  exact ⟨T', S', ψ, t, equiv_trans hT hT', equiv_trans hS hS', rest⟩

/-- Filling a hole: the tangle with one internal disc of radius `1 / 2` and no strings, composed
at that disc with the tangle without discs and strings of the same shading, gives the tangle
without discs and strings of that shading.  The inserted tangle is scaled by `1 / 2`. -/
theorem isComposite_holeTangle (b : Bool) :
    (ExamplesSanity.holeTangle b).IsComposite 1 (ExamplesSanity.emptyTangle b)
      (ExamplesSanity.emptyTangle b) := by
  have hd : (ExamplesSanity.roundDiagram 1 le_rfl).disc 1 =
      ExamplesSanity.half '' closedBall 0 1 := by
    simp [PlanarDiagram.disc, ExamplesSanity.roundDiagram]
  refine ⟨ExamplesSanity.holeTangle b, ExamplesSanity.emptyTangle b, ExamplesSanity.half,
    (1 : Fin (1 + 1)), equiv_refl _, equiv_refl _, ExamplesSanity.isOrientedDiffeo_half, rfl,
    fun h => absurd (congrArg Fin.val h) one_ne_zero, hd.symm, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ExamplesSanity.emptyTangle, ExamplesSanity.holeTangle, ExamplesSanity.roundDiagram]
  · simp [ExamplesSanity.emptyTangle, ExamplesSanity.holeTangle]
  · intro j r hj hr
    have hr0 : r = 0 := Fin.ext (Nat.lt_one_iff.1 r.isLt)
    have hj0 : j = 0 := by
      have hj2 : (j : ℕ) < 1 + 1 := j.isLt
      have hj1 : (j : ℕ) ≠ 1 := fun h => hj (Fin.ext h)
      exact Fin.ext (show (j : ℕ) = 0 by omega)
    subst hr0 hj0
    exact ⟨by rw [disc_zero, disc_zero], rfl, rfl, rfl⟩
  · intro j r hj
    exact absurd (Fin.ext (Nat.lt_one_iff.1 j.isLt)) hj
  · show ExamplesSanity.emptyCurves.support =
      ExamplesSanity.emptyCurves.support ∪ ExamplesSanity.half '' ExamplesSanity.emptyCurves.support
    rw [ExamplesSanity.emptyCurves_support, image_empty, union_empty]
  · cases b
    · simp [ExamplesSanity.emptyTangle, ExamplesSanity.holeTangle]
    · have hT : (ExamplesSanity.holeTangle true).black = {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} := by
        simp [ExamplesSanity.holeTangle]
      have hS : (ExamplesSanity.emptyTangle true).black = ball 0 1 := by
        simp [ExamplesSanity.emptyTangle]
      rw [hT, hS]
      rintro z (hz | ⟨w, hw, rfl⟩)
      · exact mem_ball_zero_iff.2 hz.2
      · have h1 : ExamplesSanity.half w ∈ ExamplesSanity.half '' closedBall 0 1 :=
          ⟨w, ball_subset_closedBall hw, rfl⟩
        rw [ExamplesSanity.mem_half_image_iff] at h1
        rw [mem_ball_zero_iff]; linarith
  · cases b
    · simp [ExamplesSanity.emptyTangle, ExamplesSanity.holeTangle]
    · have hT : (ExamplesSanity.holeTangle true).black = {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} := by
        simp [ExamplesSanity.holeTangle]
      have hS : (ExamplesSanity.emptyTangle true).black = ball 0 1 := by
        simp [ExamplesSanity.emptyTangle]
      rw [hT, hS]
      intro z hz
      rw [mem_ball_zero_iff] at hz
      rcases lt_or_ge (1 / 2) ‖z‖ with h | h
      · exact Or.inl ⟨h, hz⟩
      · right
        have h1 : z ∈ ExamplesSanity.half '' closedBall 0 1 :=
          (ExamplesSanity.mem_half_image_iff z).2 h
        rwa [← ball_union_sphere] at h1

/-- The source's rule for colour `0`: the hole of a tangle with one internal disc and no strings
can be filled by a tangle without discs and strings only when the two have the same shading,
and then the composite has that shading. -/
theorem isComposite_black_iff {T S R : PlanarTangle} (hTn : T.diagram.n = 1)
    (hSn : S.diagram.n = 0) (hT : T.diagram.curves.support = ∅)
    (hS : S.diagram.curves.support = ∅) (h : T.IsComposite 1 S R) :
    (T.black = ∅ ↔ S.black = ∅) ∧ (R.black = ∅ ↔ T.black = ∅) := by
  obtain ⟨T', S', ψ, t, hTe, hSe, -, -, ht0, hdisc, -, -, hn, -, -, hsupp, hb1, hb2⟩ := h
  have hTn' : T'.diagram.n = 1 := by rw [← (colour_eq_of_equiv hTe).1, hTn]
  have hSn' : S'.diagram.n = 0 := by rw [← (colour_eq_of_equiv hSe).1, hSn]
  have hT' : T'.diagram.curves.support = ∅ := (support_eq_empty_iff_of_equiv hTe).1.1 hT
  have hS' : S'.diagram.curves.support = ∅ := (support_eq_empty_iff_of_equiv hSe).1.1 hS
  have hR := black_eq_empty_or_ball R (by omega)
    (by rw [hsupp, hT', hS', image_empty, union_empty])
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 ht0
  have hDb : T'.diagram.disc j.succ ⊆ ball 0 1 := T'.diagram.inside j
  have hTb : ∀ z ∈ T'.black, z ∉ T'.diagram.disc j.succ := fun z hz hzd =>
    (T'.black_sub hz).2 (Or.inr (mem_iUnion.2 ⟨j, hzd⟩))
  have hψ0 : ψ 0 ∈ T'.diagram.disc j.succ := by
    rw [← hdisc]; exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  have h0 : ψ 0 ∉ ψ '' sphere 0 1 := by
    rintro ⟨w, hw, hw0⟩
    rw [ψ.injective hw0] at hw
    simp at hw
  have hA : T'.black.Nonempty → S'.black.Nonempty := by
    rintro ⟨x, hx⟩
    have hRb : R.black = ball 0 1 := hR.resolve_left fun he => by
      have := hb1 (Or.inl hx); rw [he] at this; exact this
    have h1 : ψ 0 ∈ R.black := hRb ▸ hDb hψ0
    rcases hb2 h1 with h2 | ⟨w, hw, hw0⟩
    · exact absurd hψ0 (hTb _ h2)
    · rw [ψ.injective hw0] at hw
      rcases hw with hw | hw
      · exact ⟨0, hw⟩
      · simp at hw
  have hB : S'.black.Nonempty → T'.black.Nonempty := by
    rintro ⟨x, hx⟩
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hRb : R.black = ball 0 1 := hR.resolve_left fun he => by
      have := hb1 (Or.inr ⟨x, hx, rfl⟩); rw [he] at this; exact this
    have hsub : ball (0 : ℂ) 1 ⊆ T'.diagram.disc j.succ := by
      rw [← hRb, ← hdisc]
      refine hb2.trans ?_
      rw [hne, empty_union]
      exact image_mono (union_subset ((black_subset_ball S').trans ball_subset_closedBall)
        sphere_subset_closedBall)
    have heq : T'.diagram.disc j.succ = ball 0 1 := Subset.antisymm hDb hsub
    have hcl : IsClosed (ball (0 : ℂ) 1) := heq ▸ (isCompact_disc T'.diagram j.succ).1.isClosed
    have h1 : (1 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [← hcl.closure_eq, closure_ball (0 : ℂ) one_ne_zero]; simp
    simp at h1
  have hC : R.black = ∅ ↔ T'.black = ∅ := by
    constructor
    · intro he
      exact subset_empty_iff.1 (he ▸ subset_union_left.trans hb1)
    · intro he
      have hSe' : S'.black = ∅ := by
        by_contra hne
        exact (hB (nonempty_iff_ne_empty.2 hne)).ne_empty he
      rcases hR with hR | hR
      · exact hR
      · have h1 : ψ 0 ∈ R.black := hR ▸ hDb hψ0
        have h2 := hb2 h1
        rw [he, hSe', empty_union, empty_union] at h2
        exact absurd h2 h0
  have hTT := (support_eq_empty_iff_of_equiv hTe).2
  have hSS := (support_eq_empty_iff_of_equiv hSe).2
  refine ⟨?_, hC.trans hTT.symm⟩
  rw [hTT, hSS]
  constructor
  · intro he
    by_contra hne
    exact (hB (nonempty_iff_ne_empty.2 hne)).ne_empty he
  · intro he
    by_contra hne
    exact (hA (nonempty_iff_ne_empty.2 hne)).ne_empty he

/-- The black annulus around the internal disc of radius `1 / 2` is black next to the outer
boundary. -/
theorem isOuterBlack_holeTangle : (ExamplesSanity.holeTangle true).IsOuterBlack :=
  ⟨1 / 2, by norm_num, fun z hz => by simpa [ExamplesSanity.holeTangle] using hz⟩

/-- A composite exists: a black tangle with one internal disc and no strings, composed at its
disc with the black tangle without discs and strings, gives a black tangle without discs. -/
theorem exists_isComposite :
    ∃ T S R : PlanarTangle, T.diagram.n = 1 ∧ S.diagram.n = 0 ∧ R.diagram.n = 0 ∧
      T.diagram.curves.support = ∅ ∧ S.diagram.curves.support = ∅ ∧
      T.IsOuterBlack ∧ S.IsOuterBlack ∧ R.IsOuterBlack ∧ T.IsComposite 1 S R :=
  ⟨ExamplesSanity.holeTangle true, ExamplesSanity.emptyTangle true,
    ExamplesSanity.emptyTangle true, rfl, rfl, rfl, ExamplesSanity.emptyCurves_support,
    ExamplesSanity.emptyCurves_support, isOuterBlack_holeTangle,
    ExamplesSanity.zeroTangle_two_kinds.1, ExamplesSanity.zeroTangle_two_kinds.1,
    isComposite_holeTangle true⟩

/-- A composite that does not exist although the colours of the discs agree: a black tangle
with one internal disc of colour `0` cannot be filled by the white tangle without discs and
strings. -/
theorem exists_not_isComposite :
    ∃ T S : PlanarTangle, T.diagram.n = 1 ∧ S.diagram.n = 0 ∧ (∀ i, T.diagram.colour i = 0) ∧
      (∀ i, S.diagram.colour i = 0) ∧ ∀ R, ¬T.IsComposite 1 S R := by
  refine ⟨ExamplesSanity.holeTangle true, ExamplesSanity.emptyTangle false, rfl, rfl,
    fun _ => rfl, fun _ => rfl, fun R h => ?_⟩
  have he := (isComposite_black_iff rfl rfl ExamplesSanity.emptyCurves_support
    ExamplesSanity.emptyCurves_support h).1.2 rfl
  have h1 : ((3 / 4 : ℝ) : ℂ) ∈ (ExamplesSanity.holeTangle true).black := by
    have hn : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := Complex.norm_of_nonneg (by norm_num)
    simp only [ExamplesSanity.holeTangle, if_true, mem_ofPred_eq, hn]
    norm_num
  rw [he] at h1
  exact h1

end Composition

/-! ### The composition of the planar operad -/

section Operad

open Metric

/-- Tangles with the same class in the planar operad are diffeomorphic. -/
theorem equiv_of_mk_eq {T S : PlanarTangle}
    (h : (Quot.mk _ T : PlanarOperad) = Quot.mk _ S) : T.Equiv S :=
  equivalence_equiv.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- Two tangles of colour `0` without internal discs and strings that have the same black set
are diffeomorphic: with `exists_same_diagram_not_equiv`, the source's two kinds of `0`-tangle
without strings are two elements of the planar operad. -/
theorem equiv_of_empty {T S : PlanarTangle} (hTn : T.diagram.n = 0) (hSn : S.diagram.n = 0)
    (hTc : T.diagram.colour 0 = 0) (hSc : S.diagram.colour 0 = 0)
    (hTs : T.diagram.curves.support = ∅) (hSs : S.diagram.curves.support = ∅)
    (hb : T.black = S.black) : T.Equiv S := by
  have hzero : ∀ R : PlanarTangle, R.diagram.n = 0 → ∀ i : Fin (R.diagram.n + 1), i = 0 :=
    fun R hn i => Fin.ext (by have := i.isLt; simp; omega)
  have hmarks : ∀ R : PlanarTangle, R.diagram.colour 0 = 0 → R.diagram.marks 0 = ∅ :=
    fun R h => Finset.card_eq_zero.1 (by rw [R.diagram.card_marks, h])
  have hdisc : ∀ R : PlanarTangle, R.diagram.disc 0 = closedBall 0 1 := fun R => by
    rw [PlanarDiagram.disc, R.diagram.chart_zero]
    exact image_id _
  refine ⟨Homeomorph.refl ℂ, isOrientedDiffeo_refl, image_id _, hTn.trans hSn.symm,
    fun i j _ => ?_, ?_, (image_id _).trans hb⟩
  · obtain rfl := hzero T hTn i
    obtain rfl := hzero S hSn j
    refine ⟨?_, hTc.trans hSc.symm, ?_, ?_⟩
    · rw [hdisc, hdisc]
      exact image_id _
    · rw [hmarks T hTc, hmarks S hSc]
      simp
    · rw [T.star_zero 0 hTc, S.star_zero 0 hSc, image_empty]
  · rw [hTs, hSs, image_empty]

end Operad

/-! ### The laws of a diagram -/

section DiagramLaws

open Metric PlanarCurve
open scoped Real

/-- Example. A diagram with one internal disc, of colour `0` and radius `1 / 2`, and no
string. -/
theorem exists_diagram_hole :
    ∃ D : PlanarDiagram, D.n = 1 ∧ D.colour 1 = 0 ∧ D.disc 1 = closedBall 0 (1 / 2) ∧
      D.curves.m = 0 ∧ D.curves.l = 0 :=
  ⟨ExamplesSanity.roundDiagram 1 le_rfl, rfl, rfl, disc_roundDiagram_one, rfl, rfl⟩

/-- Example. A diagram with an internal disc of colour `1`: the outer disc has no marked point,
and one arc joins the two marked points `1 / 2` and `-1 / 2` of the internal disc. -/
theorem exists_diagram_bead :
    ∃ D : PlanarDiagram, D.n = 1 ∧ D.colour 0 = 0 ∧ D.colour 1 = 1 ∧ D.curves.m = 1 ∧
      D.marks 1 = {1 / 2, -1 / 2} :=
  ⟨ExamplesSanity.beadDiagram, rfl, rfl, rfl, rfl, rfl⟩

/-- Every end point of an arc is a marked point, and every marked point is the end point of
exactly one arc, at one of its two ends. -/
theorem mark_endpoint (D : PlanarDiagram) :
    (∀ x, ∃ i, D.curves.endpoint x ∈ D.marks i) ∧
      ∀ i, ∀ p ∈ D.marks i, ∃! x, D.curves.endpoint x = p := by
  refine ⟨fun x => D.ends.mapsTo (mem_univ x), fun i p hp => ?_⟩
  obtain ⟨x, -, hx⟩ := D.ends.surjOn ⟨i, hp⟩
  exact ⟨x, hx, fun y hy => D.ends.injOn (mem_univ y) (mem_univ x) (hy.trans hx.symm)⟩

/-- Without arcs there are no marked points: every disc has colour `0`. -/
theorem colour_eq_zero_of_no_arcs (D : PlanarDiagram) (hm : D.curves.m = 0)
    (i : Fin (D.n + 1)) : D.colour i = 0 := by
  have h := card_arcs_eq_sum_colour D
  rw [hm] at h
  exact Finset.sum_eq_zero_iff.1 h.symm i (Finset.mem_univ i)

/-- Not a diagram: the number of marked points of a disc is even; no diagram has exactly one
marked point on its outer disc. -/
theorem not_exists_diagram_one_mark : ¬∃ D : PlanarDiagram, (D.marks 0).card = 1 := by
  rintro ⟨D, h⟩
  have := D.card_marks 0
  omega

/-- No closed string of a diagram meets an internal disc. -/
theorem loop_notMem_disc (D : PlanarDiagram) (c : Fin D.curves.l) (t : ℝ) (i : Fin D.n) :
    D.curves.curve (.inr c) t ∉ D.disc i.succ := by
  intro h
  obtain ⟨u, hu, hut⟩ : ∃ u ∈ Icc (0 : ℝ) 1, D.curves.curve (.inr c) u =
      D.curves.curve (.inr c) t := by
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have hp := (D.curves.periodic c).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at hp
    exact hp
  have hs : D.curves.curve (.inr c) t ∈ D.curves.support :=
    mem_iUnion.2 ⟨.inr c, u, hu, hut⟩
  have hne : D.curves.curve (.inr c) t ∉ range D.curves.endpoint := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hd := D.curves.disjoint (show (Sum.inl a : Fin D.curves.m ⊕ Fin D.curves.l) ≠
      Sum.inr c from Sum.inl_ne_inr)
    refine disjoint_left.1 hd ⟨bif b then 1 else 0, ?_, rfl⟩ ⟨u, hu, hut.trans hab.symm⟩
    cases b <;> simp
  exact (D.interior ⟨hs, hne⟩).2 (mem_iUnion.2 ⟨i, h⟩)

/-- Not a diagram: an internal disc may not touch the outer circle.  The closed disc of radius
`1 / 2` about the point `1 / 2`, which contains the point `1`, is not an internal disc of any
diagram. -/
theorem not_exists_diagram_disc_touching :
    ¬∃ (D : PlanarDiagram) (i : Fin D.n), D.disc i.succ = closedBall (1 / 2) (1 / 2) := by
  rintro ⟨D, i, h⟩
  have h1 : (1 : ℂ) ∈ D.disc i.succ := by
    rw [h, mem_closedBall, dist_eq_norm]
    norm_num
  have h2 := D.inside i h1
  simp at h2

/-- The velocity of the curve `t ↦ (t, 1 - t ^ 2)`. -/
theorem hasDerivAt_parabolaArc (t : ℝ) :
    HasDerivAt (fun t : ℝ => (⟨t, 1 - t ^ 2⟩ : ℂ)) ⟨1, -(2 * t)⟩ t := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id' t
  have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
    have := (hasDerivAt_pow 2 t).const_sub 1
    simpa using this
  have h3 : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ) + ((1 - t ^ 2 : ℝ) : ℂ) * I)
      (((1 : ℝ) : ℂ) + ((-(2 * t) : ℝ) : ℂ) * I) t :=
    h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)
  have e : (fun t : ℝ => (⟨t, 1 - t ^ 2⟩ : ℂ)) =
      fun t : ℝ => ((t : ℝ) : ℂ) + ((1 - t ^ 2 : ℝ) : ℂ) * I := by
    funext t
    apply Complex.ext <;> simp [-Complex.ofReal_pow]
  rw [e]
  exact h3.congr_deriv (by apply Complex.ext <;> simp)

/-- Not a diagram: a string may not be tangent to the outer circle.  The arc `t ↦ (t, 1 - t ^ 2)`
of a parabola runs from `i` to `1` inside the unit disc, and it leaves the point `i` along the
tangent of the unit circle: it is not a string of any diagram. -/
theorem not_exists_diagram_tangent :
    ¬∃ (D : PlanarDiagram) (a : Fin D.curves.m),
      D.curves.curve (.inl a) = fun t : ℝ => (⟨t, 1 - t ^ 2⟩ : ℂ) := by
  rintro ⟨D, a, h⟩
  have h0 : D.curves.endpoint (a, false) = I := by
    show D.curves.curve (.inl a) 0 = I
    rw [h]
    apply Complex.ext <;> simp
  have ht := transversal_outer D (a, false) (by rw [h0, norm_I])
  rw [h0] at ht
  simp only [cond_false] at ht
  rw [h, (hasDerivAt_parabolaArc 0).deriv] at ht
  simp at ht

/-- Not a diagram: a string may not end inside the picture.  The segment from `0` to `1 / 2` is
not an arc of a diagram without internal discs: its end points are not on the unit circle, where
the marked points of the outer disc lie. -/
theorem not_exists_diagram_radius :
    ¬∃ (D : PlanarDiagram) (a : Fin D.curves.m), D.n = 0 ∧
      D.curves.curve (.inl a) = fun t : ℝ => (t : ℂ) * (1 / 2) := by
  rintro ⟨D, a, hn, h⟩
  have h0 : D.curves.endpoint (a, false) = 0 := by
    show D.curves.curve (.inl a) 0 = 0
    rw [h]
    simp
  obtain ⟨i, hi⟩ := D.ends.1 (mem_univ (a, false))
  have hi0 : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
  rw [h0, hi0] at hi
  have h1 := marks_subset_frontier D 0 hi
  rw [disc_zero, frontier_closedBall (0 : ℂ) one_ne_zero] at h1
  simp at h1

/-- Not a diagram: an internal disc may not be taken twice.  No diagram has two internal discs
in the same place. -/
theorem not_exists_diagram_disc_twice :
    ¬∃ (D : PlanarDiagram) (i j : Fin D.n), i ≠ j ∧ D.disc i.succ = D.disc j.succ := by
  rintro ⟨D, i, j, hij, h⟩
  have h0 : D.chart i.succ 0 ∈ D.disc i.succ := ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  exact Set.disjoint_left.1 (pairwise_disjoint_disc_succ D hij) h0 (h ▸ h0)

/-- Not a diagram: a closed string may not lie inside an internal disc.  The circle of radius
`1 / 4` around the origin is not a string of a diagram that has the disc of radius `1 / 2`
around the origin as an internal disc. -/
theorem not_exists_diagram_loop_in_disc :
    ¬∃ (D : PlanarDiagram) (i : Fin D.n) (c : Fin D.curves.l),
      D.disc i.succ = closedBall 0 (1 / 2) ∧
      D.curves.curve (.inr c) = circleArc 0 (1 / 4) 0 (2 * π) := by
  rintro ⟨D, i, c, hd, h⟩
  have h0 := loop_notMem_disc D c 0 i
  rw [hd, h, mem_closedBall, dist_zero_right] at h0
  have hn := norm_circleArc_sub 0 (1 / 4) 0 (2 * π) 0
  rw [sub_zero, abs_of_pos (by norm_num)] at hn
  rw [hn] at h0
  norm_num at h0

/-- Not a diagram: the outer disc is the unit disc.  The disc of radius `1 / 2` around the
origin is not the outer disc of any diagram. -/
theorem not_exists_diagram_small_outer :
    ¬∃ D : PlanarDiagram, D.disc 0 = closedBall 0 (1 / 2) := by
  rintro ⟨D, h⟩
  have h1 : (1 : ℂ) ∈ D.disc 0 := by
    rw [disc_zero]
    simp
  rw [h, mem_closedBall, dist_zero_right, norm_one] at h1
  norm_num at h1

end DiagramLaws

/-! ### The laws of a network -/

section NetworkLaws

open Metric Filter Topology PlanarCurve
open scoped ContDiff Real

/-- The first coordinate of a point of a circle arc. -/
theorem circleArc_re (c : ℂ) (ρ θ w t : ℝ) :
    (circleArc c ρ θ w t).re = c.re + ρ * Real.cos (θ + w * t) := by
  unfold circleArc
  rw [add_re, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- The second coordinate of a point of a circle arc. -/
theorem circleArc_im (c : ℂ) (ρ θ w t : ℝ) :
    (circleArc c ρ θ w t).im = c.im + ρ * Real.sin (θ + w * t) := by
  unfold circleArc
  rw [add_im, im_ofReal_mul, exp_ofReal_mul_I_im]

/-- The horizontal component of the velocity of a circle arc. -/
theorem deriv_circleArc_re (c : ℂ) (ρ θ w t : ℝ) :
    (deriv (circleArc c ρ θ w) t).re = -(ρ * w * Real.sin (θ + w * t)) := by
  rw [deriv_circleArc]
  have h : (ρ : ℂ) * ((w : ℂ) * I) * exp (((θ + w * t : ℝ) : ℂ) * I) =
      ((ρ * w : ℝ) : ℂ) * (I * exp (((θ + w * t : ℝ) : ℂ) * I)) := by
    push_cast
    ring
  rw [h, re_ofReal_mul, mul_re, I_re, I_im, exp_ofReal_mul_I_im, zero_mul, one_mul, zero_sub]
  ring

/-- The vertical component of the velocity of a circle arc. -/
theorem deriv_circleArc_im (c : ℂ) (ρ θ w t : ℝ) :
    (deriv (circleArc c ρ θ w) t).im = ρ * w * Real.cos (θ + w * t) := by
  rw [deriv_circleArc]
  have h : (ρ : ℂ) * ((w : ℂ) * I) * exp (((θ + w * t : ℝ) : ℂ) * I) =
      ((ρ * w : ℝ) : ℂ) * (I * exp (((θ + w * t : ℝ) : ℂ) * I)) := by
    push_cast
    ring
  rw [h, im_ofReal_mul, mul_im, I_re, I_im, exp_ofReal_mul_I_re, zero_mul, one_mul, zero_add]

/-- The upper cap: the half circle of radius `1 / 2` above the point `(3/2, 1)`, run clockwise
from `(1, 1)` to `(2, 1)`. -/
noncomputable def topCap : ℝ → ℂ := circleArc ⟨3 / 2, 1⟩ (1 / 2) π (-π)

/-- The lower cap: the half circle of radius `1 / 2` below the point `(3/2, 0)`, run clockwise
from `(2, 0)` to `(1, 0)`. -/
noncomputable def bottomCap : ℝ → ℂ := circleArc ⟨3 / 2, 0⟩ (1 / 2) 0 (-π)

/-- The coordinates of the points of the upper cap. -/
theorem topCap_apply (t : ℝ) :
    topCap t = ⟨3 / 2 - 1 / 2 * Real.cos (π * t), 1 + 1 / 2 * Real.sin (π * t)⟩ := by
  apply Complex.ext
  · rw [topCap, circleArc_re, show π + -π * t = π - π * t by ring, Real.cos_pi_sub]
    ring
  · rw [topCap, circleArc_im, show π + -π * t = π - π * t by ring, Real.sin_pi_sub]

/-- The coordinates of the points of the lower cap. -/
theorem bottomCap_apply (t : ℝ) :
    bottomCap t = ⟨3 / 2 + 1 / 2 * Real.cos (π * t), -(1 / 2 * Real.sin (π * t))⟩ := by
  apply Complex.ext
  · rw [bottomCap, circleArc_re, show 0 + -π * t = -(π * t) by ring, Real.cos_neg]
  · rw [bottomCap, circleArc_im, show 0 + -π * t = -(π * t) by ring, Real.sin_neg]
    ring

/-- Value. The upper cap runs from `(1, 1)` to `(2, 1)` and the lower cap from `(2, 0)` to
`(1, 0)`. -/
theorem cap_ends : topCap 0 = ⟨1, 1⟩ ∧ topCap 1 = ⟨2, 1⟩ ∧ bottomCap 0 = ⟨2, 0⟩ ∧
    bottomCap 1 = ⟨1, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [topCap_apply, mul_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  · rw [topCap_apply, mul_one, Real.cos_pi, Real.sin_pi]
    norm_num
  · rw [bottomCap_apply, mul_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  · rw [bottomCap_apply, mul_one, Real.cos_pi, Real.sin_pi]
    norm_num

/-- Between its end points a cap is away from the edge of the box: `sin (π t)` is positive for
`0 < t < 1`, and it vanishes on `[0, 1]` only at the ends. -/
theorem eq_zero_or_eq_one_of_sin_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : Real.sin (π * t) ≤ 0) : t = 0 ∨ t = 1 := by
  by_contra hne
  rw [not_or] at hne
  have h0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne.1)
  have h1 : t < 1 := lt_of_le_of_ne ht.2 hne.2
  have hpos : 0 < Real.sin (π * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  linarith

/-- Value. The velocity of the upper cap is vertical at both ends: it leaves `(1, 1)` upwards
and reaches `(2, 1)` downwards. -/
theorem deriv_topCap :
    deriv topCap 0 = ⟨0, π / 2⟩ ∧ deriv topCap 1 = ⟨0, -(π / 2)⟩ := by
  constructor
  · apply Complex.ext
    · rw [topCap, deriv_circleArc_re, mul_zero, add_zero, Real.sin_pi]
      ring
    · rw [topCap, deriv_circleArc_im, mul_zero, add_zero, Real.cos_pi]
      ring
  · apply Complex.ext
    · rw [topCap, deriv_circleArc_re, show π + -π * 1 = 0 by ring, Real.sin_zero]
      ring
    · rw [topCap, deriv_circleArc_im, show π + -π * 1 = 0 by ring, Real.cos_zero]
      ring

/-- Value. The velocity of the lower cap is vertical at both ends: it leaves `(2, 0)` downwards
and reaches `(1, 0)` upwards. -/
theorem deriv_bottomCap :
    deriv bottomCap 0 = ⟨0, -(π / 2)⟩ ∧ deriv bottomCap 1 = ⟨0, π / 2⟩ := by
  constructor
  · apply Complex.ext
    · rw [bottomCap, deriv_circleArc_re, mul_zero, add_zero, Real.sin_zero]
      ring
    · rw [bottomCap, deriv_circleArc_im, mul_zero, add_zero, Real.cos_zero]
      ring
  · apply Complex.ext
    · rw [bottomCap, deriv_circleArc_re, show 0 + -π * 1 = -π by ring, Real.sin_neg, Real.sin_pi]
      ring
    · rw [bottomCap, deriv_circleArc_im, show 0 + -π * 1 = -π by ring, Real.cos_neg, Real.cos_pi]
      ring

/-- Example. The curve system made of the two caps. -/
noncomputable def capSystem : CurveSystem where
  m := 2
  l := 0
  curve := Sum.elim (fun a : Fin 2 => if a = 0 then topCap else bottomCap) fun c => c.elim0
  smooth := by
    rintro (a | c)
    · simp only [Sum.elim_inl]
      split_ifs
      exacts [contDiff_circleArc _ _ _ _, contDiff_circleArc _ _ _ _]
    · exact c.elim0
  regular := by
    rintro (a | c) t
    · simp only [Sum.elim_inl]
      split_ifs
      · exact deriv_circleArc_ne_zero _ _ (by norm_num) (neg_ne_zero.2 Real.pi_ne_zero) t
      · exact deriv_circleArc_ne_zero _ _ (by norm_num) (neg_ne_zero.2 Real.pi_ne_zero) t
    · exact c.elim0
  injOn_arc := by
    intro a
    have hw : |(-π)| < 2 * π := by
      rw [abs_neg, abs_of_pos Real.pi_pos]
      linarith [Real.pi_pos]
    simp only [Sum.elim_inl]
    split_ifs
    · exact injOn_circleArc_Icc _ _ (by norm_num) (neg_ne_zero.2 Real.pi_ne_zero) hw
    · exact injOn_circleArc_Icc _ _ (by norm_num) (neg_ne_zero.2 Real.pi_ne_zero) hw
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := by
    have key : Disjoint (topCap '' Icc 0 1) (bottomCap '' Icc 0 1) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, h⟩
      have him := congrArg im h
      rw [bottomCap_apply, topCap_apply] at him
      simp only at him
      have h1 : 0 ≤ Real.sin (π * t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
          (by nlinarith [Real.pi_pos, ht.2])
      have h2 : 0 ≤ Real.sin (π * u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1)
          (by nlinarith [Real.pi_pos, hu.2])
      linarith
    rintro (a | c) (b | d) h
    · simp only [Sum.elim_inl]
      have hab : a ≠ b := fun e => h (congrArg Sum.inl e)
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hab
      · exact key
      · exact key.symm
      · exact absurd (by omega) hab
    · exact d.elim0
    · exact c.elim0
    · exact c.elim0

/-- Value. The support of the cap system is made of the two caps. -/
theorem support_capSystem : capSystem.support = topCap '' Icc 0 1 ∪ bottomCap '' Icc 0 1 := by
  apply Subset.antisymm
  · have key : ∀ a : Fin 2, (if a = 0 then topCap else bottomCap) '' Icc 0 1 ⊆
        topCap '' Icc 0 1 ∪ bottomCap '' Icc 0 1 := by
      intro a
      split_ifs
      · exact subset_union_left
      · exact subset_union_right
    refine iUnion_subset fun s => ?_
    rcases s with a | c
    · exact key a
    · exact c.elim0
  · exact union_subset
      (subset_iUnion (fun s : Fin 2 ⊕ Fin 0 => capSystem.curve s '' Icc 0 1)
        (Sum.inl (0 : Fin 2)))
      (subset_iUnion (fun s : Fin 2 ⊕ Fin 0 => capSystem.curve s '' Icc 0 1)
        (Sum.inl (1 : Fin 2)))

/-- Value. The standard `2`-box is the rectangle `[0, 3] × [0, 1]`. -/
theorem standardBox_two_eq :
    standardBox 2 = {z : ℂ | z.re ∈ Icc (0 : ℝ) 3 ∧ z.im ∈ Icc (0 : ℝ) 1} := by
  unfold standardBox
  norm_num

/-- The caps lie on the circles of radius `1 / 2` about `(3/2, 1)` and `(3/2, 0)`. -/
theorem cap_mem_sphere (t : ℝ) :
    topCap t ∈ sphere (⟨3 / 2, 1⟩ : ℂ) (1 / 2) ∧ bottomCap t ∈ sphere (⟨3 / 2, 0⟩ : ℂ) (1 / 2) := by
  have h1 := circleArc_mem_sphere ⟨3 / 2, 1⟩ (1 / 2) π (-π) t
  have h2 := circleArc_mem_sphere ⟨3 / 2, 0⟩ (1 / 2) 0 (-π) t
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1 h2
  exact ⟨h1, h2⟩

/-- A point of a closed disc of radius `1 / 2` has coordinates within `1 / 2` of those of the
centre. -/
theorem abs_sub_le_of_mem_closedBall {c z : ℂ} (hz : z ∈ closedBall c (1 / 2)) :
    |z.re - c.re| ≤ 1 / 2 ∧ |z.im - c.im| ≤ 1 / 2 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  exact ⟨(abs_re_le_norm (z - c)).trans hz, (abs_im_le_norm (z - c)).trans hz⟩

/-- The circle of the upper cap is covered by the cap and the box. -/
theorem sphere_subset_topCap_union :
    sphere (⟨3 / 2, 1⟩ : ℂ) (1 / 2) ⊆ topCap '' Icc 0 1 ∪ standardBox 2 := by
  intro z hz
  have hpi := Real.pi_pos
  have hz' := exists_angle_of_mem_sphere hz
  have hb := abs_sub_le_of_mem_closedBall (sphere_subset_closedBall hz)
  simp only at hb
  rw [abs_le, abs_le] at hb
  by_cases him : 1 ≤ z.im
  · left
    have h0 : 0 ≤ arg (z - ⟨3 / 2, 1⟩) := by
      rw [arg_nonneg_iff, sub_im]
      linarith
    have h1 : arg (z - ⟨3 / 2, 1⟩) ≤ π := arg_le_pi _
    refine ⟨1 - arg (z - ⟨3 / 2, 1⟩) / π, ⟨?_, ?_⟩, ?_⟩
    · rw [sub_nonneg, div_le_one hpi]
      exact h1
    · linarith [div_nonneg h0 hpi.le]
    · have h4 : π + -π * (1 - arg (z - ⟨3 / 2, 1⟩) / π) = arg (z - ⟨3 / 2, 1⟩) := by
        field_simp
        ring
      have h5 : topCap (1 - arg (z - ⟨3 / 2, 1⟩) / π) =
          ⟨3 / 2, 1⟩ + ((1 / 2 : ℝ) : ℂ) * exp ((arg (z - ⟨3 / 2, 1⟩) : ℂ) * I) := by
        unfold topCap circleArc
        rw [h4]
      exact h5.trans hz'.symm
  · right
    rw [not_le] at him
    rw [standardBox_two_eq]
    exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩, by linarith [hb.2.1], him.le⟩

/-- The circle of the lower cap is covered by the cap and the box. -/
theorem sphere_subset_bottomCap_union :
    sphere (⟨3 / 2, 0⟩ : ℂ) (1 / 2) ⊆ bottomCap '' Icc 0 1 ∪ standardBox 2 := by
  intro z hz
  have hpi := Real.pi_pos
  have hz' := exists_angle_of_mem_sphere hz
  have hb := abs_sub_le_of_mem_closedBall (sphere_subset_closedBall hz)
  simp only at hb
  rw [abs_le, abs_le] at hb
  by_cases him : z.im ≤ 0
  · left
    by_cases hπ : arg (z - ⟨3 / 2, 0⟩) = π
    · refine ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
      rw [hz', hπ, cap_ends.2.2.2, exp_pi_mul_I]
      apply Complex.ext
      · simp
        norm_num
      · simp
    · have h1 : arg (z - ⟨3 / 2, 0⟩) < π := lt_of_le_of_ne (arg_le_pi _) hπ
      have h0 : arg (z - ⟨3 / 2, 0⟩) ≤ 0 := by
        by_contra h
        rw [not_le] at h
        have hs := Real.sin_pos_of_pos_of_lt_pi h h1
        rw [Complex.sin_arg, sub_im] at hs
        have hn : 0 < ‖z - ⟨3 / 2, 0⟩‖ := by
          have := mem_sphere_iff_norm.1 hz
          rw [this]
          norm_num
        have := (div_pos_iff_of_pos_right hn).1 hs
        simp only at this
        linarith
      have h2 : -π < arg (z - ⟨3 / 2, 0⟩) := neg_pi_lt_arg _
      refine ⟨-arg (z - ⟨3 / 2, 0⟩) / π, ⟨div_nonneg (by linarith) hpi.le, ?_⟩, ?_⟩
      · rw [div_le_one hpi]
        linarith
      · have h4 : 0 + -π * (-arg (z - ⟨3 / 2, 0⟩) / π) = arg (z - ⟨3 / 2, 0⟩) := by
          field_simp
          ring
        have h5 : bottomCap (-arg (z - ⟨3 / 2, 0⟩) / π) =
            ⟨3 / 2, 0⟩ + ((1 / 2 : ℝ) : ℂ) * exp ((arg (z - ⟨3 / 2, 0⟩) : ℂ) * I) := by
          unfold bottomCap circleArc
          rw [h4]
        exact h5.trans hz'.symm
  · right
    rw [not_le] at him
    rw [standardBox_two_eq]
    exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩, him.le, by linarith [hb.2.2]⟩

/-- Between its end points the upper cap is above the box and away from the disc of the lower
cap, and the lower cap is below the box and away from the disc of the upper cap. -/
theorem cap_notMem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    topCap t ∉ standardBox 2 ∪ closedBall (⟨3 / 2, 0⟩ : ℂ) (1 / 2) ∧
      bottomCap t ∉ standardBox 2 ∪ closedBall (⟨3 / 2, 1⟩ : ℂ) (1 / 2) := by
  have hs : 0 < Real.sin (π * t) := by
    by_contra h
    rcases eq_zero_or_eq_one_of_sin_le ht (not_lt.1 h) with h | h
    exacts [h0 h, h1 h]
  constructor
  · rintro (h | h)
    · rw [standardBox_two_eq, topCap_apply] at h
      have := h.2.2
      simp only at this
      linarith
    · have := (abs_le.1 (abs_sub_le_of_mem_closedBall h).2).2
      rw [topCap_apply] at this
      simp only at this
      linarith
  · rintro (h | h)
    · rw [standardBox_two_eq, bottomCap_apply] at h
      have := h.2.1
      simp only at this
      linarith
    · have := (abs_le.1 (abs_sub_le_of_mem_closedBall h).2).1
      rw [bottomCap_apply] at this
      simp only at this
      linarith

/-- The two caps on the standard `2`-box: the orientation whose positive part is the outside of
the box and of the two half discs is coherent. -/
theorem isCoherent_capSystem :
    capSystem.IsCoherent (standardBox 2)
      (standardBox 2 ∪ closedBall (⟨3 / 2, 1⟩ : ℂ) (1 / 2) ∪
        closedBall (⟨3 / 2, 0⟩ : ℂ) (1 / 2))ᶜ := by
  have hsupp : capSystem.support ⊆
      sphere (⟨3 / 2, 1⟩ : ℂ) (1 / 2) ∪ sphere (⟨3 / 2, 0⟩ : ℂ) (1 / 2) := by
    rw [support_capSystem]
    rintro _ (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩)
    · exact Or.inl (cap_mem_sphere t).1
    · exact Or.inr (cap_mem_sphere t).2
  have hball : ∀ {c z : ℂ}, z ∈ ball c (1 / 2) → z ∉ sphere c (1 / 2) := fun hz hs =>
    (mem_ball.1 hz).ne (mem_sphere.1 hs)
  refine ⟨?_, ?_, ?_⟩
  · rintro z hz (h | h)
    · rcases hsupp h with h' | h'
      · exact hz (Or.inl (Or.inr (sphere_subset_closedBall h')))
      · exact hz (Or.inr (sphere_subset_closedBall h'))
    · exact hz (Or.inl (Or.inl h))
  · intro x hx
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (v := (ball (⟨3 / 2, 1⟩ : ℂ) (1 / 2) ∪ ball (⟨3 / 2, 0⟩ : ℂ) (1 / 2)) \ standardBox 2)
      (((isClosed_standardBox 2).union isClosed_closedBall).union
        isClosed_closedBall).isOpen_compl
      ((isOpen_ball.union isOpen_ball).sdiff (isClosed_standardBox 2)) ?_ ?_ ?_
    · rw [Set.disjoint_left]
      rintro z hz ⟨h | h, -⟩
      · exact hz (Or.inl (Or.inr (ball_subset_closedBall h)))
      · exact hz (Or.inr (ball_subset_closedBall h))
    · intro y hy
      have hyK : y ∉ capSystem.support ∪ standardBox 2 := connectedComponentIn_subset _ _ hy
      have hyB : y ∉ standardBox 2 := fun h => hyK (Or.inr h)
      have hyS : y ∉ capSystem.support := fun h => hyK (Or.inl h)
      rw [support_capSystem] at hyS
      by_cases h1 : y ∈ closedBall (⟨3 / 2, 1⟩ : ℂ) (1 / 2)
      · refine Or.inr ⟨Or.inl ?_, hyB⟩
        rcases (mem_closedBall.1 h1).lt_or_eq with h | h
        · exact h
        · rcases sphere_subset_topCap_union (mem_sphere.2 h) with h' | h'
          · exact absurd (Or.inl h') hyS
          · exact absurd h' hyB
      · by_cases h2 : y ∈ closedBall (⟨3 / 2, 0⟩ : ℂ) (1 / 2)
        · refine Or.inr ⟨Or.inr ?_, hyB⟩
          rcases (mem_closedBall.1 h2).lt_or_eq with h | h
          · exact h
          · rcases sphere_subset_bottomCap_union (mem_sphere.2 h) with h' | h'
            · exact absurd (Or.inr h') hyS
            · exact absurd h' hyB
        · refine Or.inl ?_
          rintro ((h | h) | h)
          exacts [hyB h, h1 h, h2 h]
    · have hxK : x ∈ (capSystem.support ∪ standardBox 2)ᶜ := by
        rintro (h | h)
        · rcases hsupp h with h' | h'
          · exact hx (Or.inl (Or.inr (sphere_subset_closedBall h')))
          · exact hx (Or.inr (sphere_subset_closedBall h'))
        · exact hx (Or.inl (Or.inl h))
      exact ⟨x, mem_connectedComponentIn hxK, hx⟩
  · have hcases : ∀ (a : Fin 2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        (if a = 0 then topCap else bottomCap) t ∉ range capSystem.endpoint → t ≠ 0 ∧ t ≠ 1 := by
      intro a t _ hne
      exact ⟨fun h => hne ⟨(a, false), by rw [h]; rfl⟩, fun h => hne ⟨(a, true), by rw [h]; rfl⟩⟩
    rintro (a | c) t ht hne
    · have ht' : t ≠ 0 ∧ t ≠ 1 := hcases a t ht hne
      have key : ∀ b : Fin 2, ∀ᶠ r : ℝ in 𝓝[>] 0,
          (if b = 0 then topCap else bottomCap) t + r * Complex.I *
            deriv (if b = 0 then topCap else bottomCap) t ∈
            (standardBox 2 ∪ closedBall (⟨3 / 2, 1⟩ : ℂ) (1 / 2) ∪
              closedBall (⟨3 / 2, 0⟩ : ℂ) (1 / 2))ᶜ ∧
          (if b = 0 then topCap else bottomCap) t - r * Complex.I *
            deriv (if b = 0 then topCap else bottomCap) t ∈
            (capSystem.support ∪ standardBox 2)ᶜ \
              (standardBox 2 ∪ closedBall (⟨3 / 2, 1⟩ : ℂ) (1 / 2) ∪
                closedBall (⟨3 / 2, 0⟩ : ℂ) (1 / 2))ᶜ := by
        intro b
        split_ifs
        · filter_upwards [eventually_circleArc_sides_neg (⟨3 / 2, 1⟩ : ℂ) π
            (by norm_num : (0 : ℝ) < 1 / 2) (neg_lt_zero.2 Real.pi_pos)
            ((isClosed_standardBox 2).union isClosed_closedBall)
            (cap_notMem ht ht'.1 ht'.2).1] with r hr
          refine ⟨?_, ?_, ?_⟩
          · rintro ((h | h) | h)
            exacts [hr.1.2 (Or.inl h), hr.1.1 h, hr.1.2 (Or.inr h)]
          · rintro (h | h)
            · rcases hsupp h with h' | h'
              · exact hball hr.2.1 h'
              · exact hr.2.2 (Or.inr (sphere_subset_closedBall h'))
            · exact hr.2.2 (Or.inl h)
          · exact fun h => h (Or.inl (Or.inr (ball_subset_closedBall hr.2.1)))
        · filter_upwards [eventually_circleArc_sides_neg (⟨3 / 2, 0⟩ : ℂ) 0
            (by norm_num : (0 : ℝ) < 1 / 2) (neg_lt_zero.2 Real.pi_pos)
            ((isClosed_standardBox 2).union isClosed_closedBall)
            (cap_notMem ht ht'.1 ht'.2).2] with r hr
          refine ⟨?_, ?_, ?_⟩
          · rintro ((h | h) | h)
            exacts [hr.1.2 (Or.inl h), hr.1.2 (Or.inr h), hr.1.1 h]
          · rintro (h | h)
            · rcases hsupp h with h' | h'
              · exact hr.2.2 (Or.inr (sphere_subset_closedBall h'))
              · exact hball hr.2.1 h'
            · exact hr.2.2 (Or.inl h)
          · exact fun h => h (Or.inr (ball_subset_closedBall hr.2.1))
      exact key a
    · exact c.elim0

/-- Example. The standard `2`-box with two caps: an arc leaves the box at its first marked point
`(1, 1)` and comes back at the second `(2, 1)` around a half circle above the box, and an arc
leaves at the third marked point `(2, 0)` and comes back at the fourth `(1, 0)` around a half
circle below the box.  The caps meet the edges of the box at right angles. -/
noncomputable def capNetwork : PlanarNetwork where
  b := 1
  size := fun _ => 2
  chart := fun _ => Homeomorph.refl ℂ
  chart_diffeo := fun _ => isOrientedDiffeo_refl
  disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  curves := capSystem
  interior := by
    rw [boxUnion_refl, Set.disjoint_left]
    rintro z ⟨hz, hne⟩ hzB
    rw [support_capSystem] at hz
    rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · by_cases h0 : t = 0
      · exact hne ⟨((0 : Fin 2), false), by rw [h0]; rfl⟩
      · by_cases h1 : t = 1
        · exact hne ⟨((0 : Fin 2), true), by rw [h1]; rfl⟩
        · exact (cap_notMem ht h0 h1).1 (Or.inl hzB)
    · by_cases h0 : t = 0
      · exact hne ⟨((1 : Fin 2), false), by rw [h0]; rfl⟩
      · by_cases h1 : t = 1
        · exact hne ⟨((1 : Fin 2), true), by rw [h1]; rfl⟩
        · exact (cap_notMem ht h0 h1).2 (Or.inl hzB)
  transversal := by
    have hpi := Real.pi_pos
    have key : ∀ (a : Fin 2) (b : Bool),
        (deriv (if a = 0 then topCap else bottomCap) (bif b then 1 else 0)).im ≠ 0 := by
      intro a b
      split_ifs
      · cases b
        · rw [cond_false, deriv_topCap.1]
          exact (div_pos hpi two_pos).ne'
        · rw [cond_true, deriv_topCap.2]
          exact (neg_lt_zero.2 (div_pos hpi two_pos)).ne
      · cases b
        · rw [cond_false, deriv_bottomCap.1]
          exact (neg_lt_zero.2 (div_pos hpi two_pos)).ne
        · rw [cond_true, deriv_bottomCap.2]
          exact (div_pos hpi two_pos).ne'
    rintro ⟨a, b⟩ i j -
    rw [fderiv_refl_symm_apply]
    exact key a b
  ends := by
    have hval : ∀ (a : Fin 2) (b : Bool),
        (if a = 0 then topCap else bottomCap) (bif b then 1 else 0) =
          standardBoxMark 2 (if a = 0 then (bif b then 1 else 0) else (bif b then 3 else 2)) := by
      intro a b
      have h := standardBoxMark_two
      have hc := cap_ends
      split_ifs <;> cases b
      · exact hc.1.trans h.1.symm
      · exact hc.2.1.trans h.2.1.symm
      · exact hc.2.2.1.trans h.2.2.1.symm
      · exact hc.2.2.2.trans h.2.2.2.symm
    refine ⟨?_, (curveSystem_endpoint_injective capSystem).injOn, ?_⟩
    · rintro ⟨a, b⟩ -
      exact ⟨0, _, (hval a b).symm⟩
    · rintro p ⟨i, ⟨j, hj⟩, rfl⟩
      have hj' : j < 4 := hj
      interval_cases j
      · exact ⟨((0 : Fin 2), false), mem_univ _, hval 0 false⟩
      · exact ⟨((0 : Fin 2), true), mem_univ _, hval 0 true⟩
      · exact ⟨((1 : Fin 2), false), mem_univ _, hval 1 false⟩
      · exact ⟨((1 : Fin 2), true), mem_univ _, hval 1 true⟩
  exits := by
    have hc := cap_ends
    have hm := standardBoxMark_two
    have key : ∀ a : Fin 2, (if a = 0 then topCap else bottomCap) 1 ≠ standardBoxMark 2 0 ∧
        (if a = 0 then topCap else bottomCap) 1 ≠ standardBoxMark 2 2 := by
      intro a
      rw [hm.1, hm.2.2.1]
      split_ifs
      · rw [hc.2.1]
        exact ⟨fun h' => by simpa using congrArg re h', fun h' => by simpa using congrArg im h'⟩
      · rw [hc.2.2.2]
        exact ⟨fun h' => by simpa using congrArg im h', fun h' => by simpa using congrArg re h'⟩
    rintro a i ⟨j, hj⟩ hjeven h
    have hj' : j < 4 := hj
    interval_cases j
    · exact (key a).1 h
    · exact absurd hjeven (by simp)
    · exact (key a).2 h
    · exact absurd hjeven (by decide +revert)
  coherent := ⟨_, by rw [boxUnion_refl]; exact isCoherent_capSystem⟩

/-- Example. There is a planar network made of the standard `2`-box and two caps: the half
circle of radius `1 / 2` above `(3/2, 1)` from the first marked point to the second, and the
half circle of radius `1 / 2` below `(3/2, 0)` from the third marked point to the fourth.  The
caps leave and reach the box at right angles to its edges. -/
theorem exists_planarNetwork_caps :
    ∃ N : PlanarNetwork, N.b = 1 ∧ (∀ i, N.size i = 2) ∧ (∀ i, N.chart i = Homeomorph.refl ℂ) ∧
      N.curves.m = 2 ∧ N.curves.l = 0 ∧
      (∃ a, N.curves.curve (.inl a) = circleArc ⟨3 / 2, 1⟩ (1 / 2) π (-π)) ∧
      ∃ a, N.curves.curve (.inl a) = circleArc ⟨3 / 2, 0⟩ (1 / 2) 0 (-π) :=
  ⟨capNetwork, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, ⟨(0 : Fin 2), rfl⟩, ⟨(1 : Fin 2), rfl⟩⟩

/-- The velocity of the curve `t ↦ (1 + t, 1 + t ^ 2)`. -/
theorem hasDerivAt_tangentArc (t : ℝ) :
    HasDerivAt (fun t : ℝ => (⟨1 + t, 1 + t ^ 2⟩ : ℂ)) ⟨1, 2 * t⟩ t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id' t).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    have := (hasDerivAt_pow 2 t).const_add 1
    simpa using this
  have h3 : HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ) + ((1 + t ^ 2 : ℝ) : ℂ) * I)
      (((1 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I) t :=
    h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)
  have e : (fun t : ℝ => (⟨1 + t, 1 + t ^ 2⟩ : ℂ)) =
      fun t : ℝ => ((1 + t : ℝ) : ℂ) + ((1 + t ^ 2 : ℝ) : ℂ) * I := by
    funext t
    apply Complex.ext <;> simp [-Complex.ofReal_pow]
  rw [e]
  exact h3.congr_deriv (by apply Complex.ext <;> simp)

/-- Not a network: an arc may not be tangent to the edge of a box at a marked point.  The curve
`t ↦ (1 + t, 1 + t ^ 2)`, which leaves the first marked point `(1, 1)` of the standard `1`-box
along its upper edge, is not an arc of any network with this box. -/
theorem not_exists_planarNetwork_tangent :
    ¬∃ (N : PlanarNetwork) (i : Fin N.b) (a : Fin N.curves.m), N.size i = 1 ∧
      N.chart i = Homeomorph.refl ℂ ∧
      N.curves.curve (.inl a) = fun t : ℝ => (⟨1 + t, 1 + t ^ 2⟩ : ℂ) := by
  rintro ⟨N, i, a, hs, hc, hγ⟩
  have h0 : N.curves.endpoint (a, false) = ⟨1, 1⟩ := by
    show N.curves.curve (.inl a) 0 = _
    rw [hγ]
    norm_num
  have hm : N.chart i (standardBoxMark (N.size i) ⟨0, by rw [hs]; norm_num⟩) = ⟨1, 1⟩ := by
    rw [hc]
    simp [standardBoxMark, hs]
  have ht := N.transversal (a, false) i ⟨0, by rw [hs]; norm_num⟩ (h0.trans hm.symm)
  rw [hc, fderiv_refl_symm_apply, hγ] at ht
  apply ht
  rw [cond_false, (hasDerivAt_tangentArc 0).deriv]
  simp

/-- Not a network: a box is not a mirror image of the standard box.  No box of a network is
placed by the complex conjugation, the reflection of the plane in the horizontal axis. -/
theorem not_exists_planarNetwork_mirror :
    ¬∃ (N : PlanarNetwork) (i : Fin N.b), N.chart i = Complex.conjCLE.toHomeomorph := by
  rintro ⟨N, i, h⟩
  exact not_isOrientedDiffeo_conj (h ▸ N.chart_diffeo i)

/-- Not a network: two boxes may not lie in the same place.  No network has two boxes that are
both placed by the identity. -/
theorem not_exists_planarNetwork_overlap :
    ¬∃ N : PlanarNetwork, N.b = 2 ∧ ∀ i, N.chart i = Homeomorph.refl ℂ := by
  rintro ⟨N, hb, hc⟩
  have hd : Disjoint (N.chart ⟨0, by omega⟩ '' standardBox (N.size ⟨0, by omega⟩))
      (N.chart ⟨1, by omega⟩ '' standardBox (N.size ⟨1, by omega⟩)) :=
    N.disjoint (show (⟨0, by omega⟩ : Fin N.b) ≠ ⟨1, by omega⟩ from fun h => by
      simpa using congrArg Fin.val h)
  rw [hc, hc] at hd
  refine Set.disjoint_left.1 hd ⟨0, ?_, rfl⟩ ⟨0, ?_, rfl⟩ <;>
    exact ⟨⟨le_rfl, by positivity⟩, le_rfl, zero_le_one⟩

end NetworkLaws

/-! ### The multiplication tangle -/

section Multiplication

open Metric PlanarCurve MulPicture
open scoped ContDiff Real

/-- The three strings of the multiplication `1`-tangle are arcs of the imaginary axis: from
`3 i / 4` to `i`, from `-i / 4` to `i / 4` and from `-i` to `-3 i / 4`. -/
theorem mulCurves_support :
    mulCurves.support = {z | z.re = 0 ∧
      (z.im ∈ Icc (3 / 4) 1 ∨ z.im ∈ Icc (-1 / 4) (1 / 4) ∨ z.im ∈ Icc (-1) (-3 / 4))} := by
  ext z
  rw [mem_mulCurves_support]
  constructor
  · rintro ⟨hre, a, ha⟩
    refine ⟨hre, ?_⟩
    fin_cases a
    · exact Or.inl (by simpa [mulBot, mulTop] using ha)
    · exact Or.inr (Or.inl (by simpa [mulBot, mulTop] using ha))
    · exact Or.inr (Or.inr (by simpa [mulBot, mulTop] using ha))
  · rintro ⟨hre, h | h | h⟩
    · exact ⟨hre, 0, by simpa [mulBot, mulTop] using h⟩
    · exact ⟨hre, 1, by simpa [mulBot, mulTop] using h⟩
    · exact ⟨hre, 2, by simpa [mulBot, mulTop] using h⟩

/-- The ends of the three strings, down the imaginary axis: `i` and `3 i / 4`, `i / 4` and
`-i / 4`, `-3 i / 4` and `-i`. -/
theorem mulCurves_endpoint_eq :
    mulCurves.endpoint ((0 : Fin 3), false) = I ∧
      mulCurves.endpoint ((0 : Fin 3), true) = 3 / 4 * I ∧
      mulCurves.endpoint ((1 : Fin 3), false) = 1 / 4 * I ∧
      mulCurves.endpoint ((1 : Fin 3), true) = -(1 / 4) * I ∧
      mulCurves.endpoint ((2 : Fin 3), false) = -(3 / 4) * I ∧
      mulCurves.endpoint ((2 : Fin 3), true) = -I := by
  refine ⟨mulCurves_endpoint_zero_false.trans axisPt_one, ?_, ?_, ?_, ?_,
    mulCurves_endpoint_two_true.trans axisPt_neg_one⟩
  · refine (mulCurves_endpoint (0 : Fin 3) true).trans ?_
    simp [axisPt_eq, mulBot]
  · refine (mulCurves_endpoint (1 : Fin 3) false).trans ?_
    simp [axisPt_eq, mulTop]
  · refine (mulCurves_endpoint (1 : Fin 3) true).trans ?_
    simp [axisPt_eq, mulBot]
    ring
  · refine (mulCurves_endpoint (2 : Fin 3) false).trans ?_
    simp [axisPt_eq, mulTop]
    ring

theorem axisPt_half : axisPt (1 / 2) = I / 2 ∧ axisPt (-1 / 2) = -I / 2 := by
  constructor <;> simp [axisPt_eq] <;> ring

/-- The internal discs of the multiplication diagram: `D₁`, of radius `1 / 4` about `i / 2`,
lies above `D₂`, of radius `1 / 4` about `-i / 2`; each of the three discs has colour `1`. -/
theorem mulDiagram_disc :
    mulDiagram.disc 1 = closedBall (I / 2) (1 / 4) ∧
      mulDiagram.disc 2 = closedBall (-I / 2) (1 / 4) ∧ ∀ i, mulDiagram.colour i = 1 := by
  refine ⟨(mulDiagram_disc_succ (0 : Fin 2)).trans ?_,
    (mulDiagram_disc_succ (1 : Fin 2)).trans ?_, fun _ => rfl⟩
  · exact congrArg (closedBall · (1 / 4)) axisPt_half.1
  · exact congrArg (closedBall · (1 / 4)) axisPt_half.2

/-- The marked points of the three discs of the multiplication diagram, on the imaginary
axis. -/
theorem mulDiagram_marks :
    (mulDiagram.marks 0 : Set ℂ) = {I, -I} ∧
      (mulDiagram.marks 1 : Set ℂ) = {3 / 4 * I, 1 / 4 * I} ∧
      (mulDiagram.marks 2 : Set ℂ) = {-(1 / 4) * I, -(3 / 4) * I} := by
  refine ⟨?_, ?_, ?_⟩
  · show ((mulMarks 0 : Finset ℂ) : Set ℂ) = _
    simp [mulMarks, axisPt_eq]
  · show ((mulMarks 1 : Finset ℂ) : Set ℂ) = _
    simp [mulMarks, axisPt_eq]
  · show ((mulMarks 2 : Finset ℂ) : Set ℂ) = _
    have h1 : axisPt (-1 / 4) = -(1 / 4) * I := by rw [axisPt_eq]; push_cast; ring
    have h2 : axisPt (-3 / 4) = -(3 / 4) * I := by rw [axisPt_eq]; push_cast; ring
    simp [mulMarks, h1, h2]

/-- The complement of the multiplication diagram: the open unit disc without the imaginary axis
and the two internal discs. -/
theorem mulDiagram_complement :
    mulDiagram.complement =
      {z | ‖z‖ < 1 ∧ z.re ≠ 0 ∧ 1 / 4 < dist z (I / 2) ∧ 1 / 4 < dist z (-I / 2)} := by
  ext z
  rw [mem_mulDiagram_complement, mem_ofPred_eq, norm_lt_one_iff, ← axisPt_half.1,
    ← axisPt_half.2, lt_dist_axisPt_iff, lt_dist_axisPt_iff]

/-- The multiplication diagram has two regions, to the right and to the left of the imaginary
axis: two points of the complement lie in one region exactly when their real parts have the
same sign. -/
theorem mulDiagram_region_eq_iff {x y : ℂ} (hx : x ∈ mulDiagram.complement)
    (hy : y ∈ mulDiagram.complement) :
    connectedComponentIn mulDiagram.complement x = connectedComponentIn mulDiagram.complement y ↔
      0 < x.re * y.re := by
  rw [mulDiagram_complement_eq] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [component_mulSide_one hx, component_mulSide_one hy]
    exact iff_of_true rfl (mul_pos (by simpa using hx.2.1) (by simpa using hy.2.1))
  · rw [component_mulSide_one hx, component_mulSide_neg_one hy]
    refine iff_of_false (fun h => notMem_mulSide_one hy (h ▸ hy)) ?_
    have h1 : 0 < x.re := by simpa using hx.2.1
    have h2 : y.re < 0 := by simpa using hy.2.1
    nlinarith
  · rw [component_mulSide_neg_one hx, component_mulSide_one hy]
    refine iff_of_false (fun h => notMem_mulSide_one hx (h ▸ hx)) ?_
    have h1 : x.re < 0 := by simpa using hx.2.1
    have h2 : 0 < y.re := by simpa using hy.2.1
    nlinarith
  · rw [component_mulSide_neg_one hx, component_mulSide_neg_one hy]
    exact iff_of_true rfl (mul_pos_of_neg_of_neg (by simpa using hx.2.1) (by simpa using hy.2.1))

/-- The tangle `mulTangle` is a multiplication tangle of colour `1`. -/
theorem isMultiplication_mulTangle : mulTangle.IsMultiplication 1 := by
  refine ⟨rfl, fun _ => rfl, rfl, fun a i h => ?_, fun _ => ⟨⟨xy (-(1 / 2)) 0,
    ⟨mulDiagram_complement_eq ▸ Or.inr xy_mem_mulSide_neg_one,
      notMem_mulSide_one xy_mem_mulSide_neg_one⟩,
    fun i => (component_mulSide_neg_one xy_mem_mulSide_neg_one).symm ▸ mulStar_subset_closure i⟩,
    -1, neg_one_mem_mulStar_zero, fun x y hx hx' hy hy' => ?_⟩⟩
  · have h1 := mulDisc_eq_of_mem (x := (a, false)) (i := i)
      (mulCurves_endpoint' (a, false) ▸ h.1)
    have h2 := mulDisc_eq_of_mem (x := (a, true)) (i := i)
      (mulCurves_endpoint' (a, true) ▸ h.2)
    exact mulDisc_false_ne_true a (h1.trans h2.symm)
  · have h1 : mulDisc x = 0 := mulDisc_eq_of_mem (mulCurves_endpoint' x ▸ hx)
    have h2 : mulDisc (x.1, !x.2) = 2 := mulDisc_eq_of_mem (mulCurves_endpoint' _ ▸ hx')
    have h3 : mulDisc y = 0 := mulDisc_eq_of_mem (mulCurves_endpoint' y ▸ hy)
    have h4 : mulDisc (y.1, !y.2) = 1 := mulDisc_eq_of_mem (mulCurves_endpoint' _ ▸ hy')
    have ex : x = ((2 : Fin 3), true) := eq_of_mulDisc_zero_two x h1 h2
    have ey : y = ((0 : Fin 3), false) := eq_of_mulDisc_zero_one y h3 h4
    have e1 : mulTangle.diagram.curves.endpoint x = axisPt (-1) := by
      rw [ex]
      exact mulCurves_endpoint_two_true
    have e2 : mulTangle.diagram.curves.endpoint y = axisPt 1 := by
      rw [ey]
      exact mulCurves_endpoint_zero_false
    rw [e1, e2, axisPt_one, axisPt_neg_one]
    exact PlanarCurve.toIcoMod_arg_neg_I_div_lt (by simp)

/-- The stars of the three discs of the multiplication tangle are the left halves of their
circles. -/
theorem mulTangle_star :
    mulTangle.star 0 = {z | ‖z‖ = 1 ∧ z.re < 0} ∧
      mulTangle.star 1 = {z | dist z (I / 2) = 1 / 4 ∧ z.re < 0} ∧
      mulTangle.star 2 = {z | dist z (-I / 2) = 1 / 4 ∧ z.re < 0} := by
  refine ⟨(mulStar_eq 0).trans ?_, (mulStar_eq 1).trans ?_, (mulStar_eq 2).trans ?_⟩
  · rw [mulChart_image_sphere]
    ext z
    simp [mulCentre, mulScale, axisPt_eq]
  · rw [mulChart_image_sphere, ← axisPt_half.1]
    ext z
    simp [mulCentre, mulScale, dist_eq_norm]
  · rw [mulChart_image_sphere, ← axisPt_half.2]
    ext z
    simp [mulCentre, mulScale, dist_eq_norm]

/-- The black set of the multiplication tangle is the part of the complement to the right of
the imaginary axis. -/
theorem mulTangle_black :
    mulTangle.black = {z | z ∈ mulTangle.diagram.complement ∧ 0 < z.re} :=
  mulDiagram_complement_inter_pos.symm

/-- The region next to the boundary of the outer disc is not black all round: the points to the
left of the imaginary axis are white. -/
theorem not_isOuterBlack_mulTangle : ¬mulTangle.IsOuterBlack := by
  rintro ⟨r, hr, h⟩
  have hm : max r 0 < 1 := max_lt hr one_pos
  have h0 : 0 ≤ (max r 0 + 1) / 2 := by linarith [le_max_right r 0]
  have hn : ‖xy (-((max r 0 + 1) / 2)) 0‖ = (max r 0 + 1) / 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, xy_re, xy_im]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_sq]
    exact Real.sqrt_sq h0
  have hb : xy (-((max r 0 + 1) / 2)) 0 ∈ mulTangle.black :=
    h ⟨by rw [hn]; linarith [le_max_left r 0], by rw [hn]; linarith⟩
  have h2 : 0 < 1 * (xy (-((max r 0 + 1) / 2)) 0).re := hb.2.1
  rw [xy_re] at h2
  linarith

/-! #### Renumbering the internal discs -/

/-- Renumbering the internal discs of a tangle by `σ⁻¹` gives a renumbering of it by `σ`, with
the identity as the diffeomorphism. -/
theorem isRenumbering_renumberTangle (T : PlanarTangle) (σ : Equiv.Perm (Fin T.diagram.n)) :
    T.IsRenumbering (renumberTangle T σ.symm) σ := by
  refine ⟨Homeomorph.refl ℂ, isOrientedDiffeo_refl, image_id _, fun i j hij => ?_, image_id _,
    image_id _⟩
  have hij' : renumberIdx σ.symm j = i := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · rfl
    · exact congrArg Fin.succ (Equiv.symm_apply_apply σ a)
  subst hij'
  exact ⟨image_id _, rfl, image_id _, image_id _⟩

/-- With the lower disc as the first one the tangle is not a multiplication tangle: counted
anticlockwise from the star of the outer disc, on the left, the marked point `-i` joined to the
lower disc comes before the marked point `i` joined to the upper disc. -/
theorem not_isMultiplication_mulTangleSwap : ¬mulTangleSwap.IsMultiplication 1 := by
  intro h
  obtain ⟨-, w, hw, hord⟩ := h.2.2.2.2 one_ne_zero
  have hre : w.re < 0 := re_neg_of_mem_mulStar (i := 0) hw
  have h1 := hord ((0 : Fin 3), false) ((2 : Fin 3), true)
    (mulCurves_endpoint' ((0 : Fin 3), false) ▸ mulEnd_mem_mulMarks ((0 : Fin 3), false))
    (mulTangleSwap_marks_two ▸ mulCurves_endpoint' ((0 : Fin 3), true) ▸
      mulEnd_mem_mulMarks ((0 : Fin 3), true))
    (mulCurves_endpoint' ((2 : Fin 3), true) ▸ mulEnd_mem_mulMarks ((2 : Fin 3), true))
    (mulTangleSwap_marks_one ▸ mulCurves_endpoint' ((2 : Fin 3), false) ▸
      mulEnd_mem_mulMarks ((2 : Fin 3), false))
  have e1 : mulTangleSwap.diagram.curves.endpoint ((0 : Fin 3), false) = I :=
    mulCurves_endpoint_zero_false.trans axisPt_one
  have e2 : mulTangleSwap.diagram.curves.endpoint ((2 : Fin 3), true) = -I :=
    mulCurves_endpoint_two_true.trans axisPt_neg_one
  rw [e1, e2] at h1
  exact lt_asymm h1 (PlanarCurve.toIcoMod_arg_neg_I_div_lt hre)

/-- The exchange of the two internal discs is a renumbering of the multiplication tangle. -/
theorem isRenumbering_mulTangleSwap : mulTangle.IsRenumbering mulTangleSwap swapDiscs :=
  isRenumbering_renumberTangle mulTangle swapDiscs

/-- The multiplication tangle is not equivalent to the multiplication tangle with its internal
discs exchanged, although each is a renumbering of the other: an orientation-preserving
diffeomorphism that keeps the strings and the black region does not exchange the two internal
discs. -/
theorem not_equiv_mulTangle_mulTangleSwap : ¬mulTangle.Equiv mulTangleSwap :=
  not_equiv_swap

/-- The inputs of an element of the planar operad are numbered: the multiplication tangle and
the multiplication tangle with its internal discs exchanged are two elements. -/
theorem mk_mulTangle_ne_mk_mulTangleSwap :
    (Quot.mk _ mulTangle : PlanarOperad) ≠ Quot.mk _ mulTangleSwap :=
  fun h => not_equiv_mulTangle_mulTangleSwap (equiv_of_mk_eq h)

/-! #### Labels on the multiplication tangle -/

/-- The sets of labels with `L_1 = {x, y}`, here `{false, true}`, and no label of another
colour. -/
def mulLabels : ℕ → Type
  | 1 => Bool
  | _ => Empty

/-- The multiplication tangle with the upper disc `D₁` labelled `x` and the lower disc `D₂`
labelled `y`. -/
noncomputable def mulLabelled (x y : Bool) : LabelledPlanarTangle mulLabels where
  toPlanarTangle := mulTangle
  label := fun i => (![x, y] i : Bool)

/-- The multiplication tangle with its internal discs exchanged, the lower disc, now the first,
labelled `x` and the upper disc labelled `y`. -/
noncomputable def mulLabelledSwap (x y : Bool) : LabelledPlanarTangle mulLabels where
  toPlanarTangle := mulTangleSwap
  label := fun i => (![x, y] i : Bool)

/-- The class in `T_1(L)` of the multiplication tangle with `D₁` labelled `x` and `D₂`
labelled `y`. -/
noncomputable def mulClass (x y : Bool) : TangleClasses mulLabels 1 :=
  Quot.mk _ ⟨mulLabelled x y, rfl, fun h => absurd h one_ne_zero⟩

/-- The class in `T_1(L)` of the multiplication tangle with its internal discs exchanged, the
lower disc labelled `x` and the upper disc labelled `y`. -/
noncomputable def mulClassSwap (x y : Bool) : TangleClasses mulLabels 1 :=
  Quot.mk _ ⟨mulLabelledSwap x y, rfl, fun h => absurd h one_ne_zero⟩

/-- In `T_1(L)` the internal discs are not numbered: the upper disc labelled `x` and the lower
disc labelled `y` give one class, whichever of the two discs comes first. -/
theorem mulClass_eq_mulClassSwap (x y : Bool) : mulClass x y = mulClassSwap y x :=
  Quot.sound ⟨swapDiscs, isRenumbering_mulTangleSwap, fun i => by fin_cases i <;> rfl⟩

theorem mulLabels_eq_empty {c : ℕ} (h : c ≠ 1) : mulLabels c = Empty := by
  match c, h with
  | 0, _ => rfl
  | 1, h => exact absurd rfl h
  | n + 2, _ => rfl

/-- With the labels `L_1 = {x, y}` alone, every internal disc of a labelled tangle has colour
`1`: a disc carries a label of its own colour. -/
theorem colour_succ_eq_one_of_mulLabels (T : LabelledPlanarTangle mulLabels)
    (i : Fin T.diagram.n) : T.diagram.colour i.succ = 1 := by
  by_contra h
  exact (cast (mulLabels_eq_empty h) (T.label i)).elim

/-- The labels of the discs `D₁` and `D₂` of the labelled multiplication tangle. -/
theorem mulLabelled_label (x y : Bool) :
    (mulLabelled x y).label (0 : Fin 2) = x ∧ (mulLabelled x y).label (1 : Fin 2) = y :=
  ⟨rfl, rfl⟩

/-- Different labels give different labelled tangles. -/
theorem mulLabelled_eq_iff {x y x' y' : Bool} :
    mulLabelled x y = mulLabelled x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have hl : (fun i : Fin 2 => (![x, y] i : Bool)) = fun i => ![x', y'] i :=
      eq_of_heq (LabelledPlanarTangle.mk.inj h).2
    exact ⟨congrFun hl 0, congrFun hl 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The multiplication tangle has exactly the four labellings by `L_1 = {x, y}`. -/
theorem exists_eq_mulLabelled (T : LabelledPlanarTangle mulLabels)
    (h : T.toPlanarTangle = mulTangle) : ∃ x y, T = mulLabelled x y := by
  obtain ⟨T0, l⟩ := T
  obtain rfl : T0 = mulTangle := h
  refine ⟨l (0 : Fin 2), l (1 : Fin 2), ?_⟩
  congr 1
  funext i
  fin_cases i <;> rfl

/-- In `T_1(L)` the labels stay on their discs: the classes of the multiplication tangle with
its discs `D₁`, `D₂` labelled `x`, `y` and labelled `x'`, `y'` are equal only for `x = x'` and
`y = y'`.  So the four labellings give four elements, and exchanging two different labels
changes the element: the identification of labelled tangles is an equivalence relation, and no
diffeomorphism of the multiplication tangle onto itself exchanges its two internal discs. -/
theorem mulClass_eq_iff {x y x' y' : Bool} :
    mulClass x y = mulClass x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have hrefl : ∀ T : PlanarTangle, T.IsRenumbering T (Equiv.refl _) := by
      intro T
      refine ⟨Homeomorph.refl ℂ, isOrientedDiffeo_refl, image_id _, fun i j hij => ?_,
        image_id _, image_id _⟩
      have hij' : i = j := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩ <;> rfl
      subst hij'
      exact ⟨image_id _, rfl, image_id _, image_id _⟩
    have hsymm : ∀ (T S : PlanarTangle) (σ : Fin T.diagram.n ≃ Fin S.diagram.n),
        T.IsRenumbering S σ → S.IsRenumbering T σ.symm := by
      rintro T S σ ⟨φ, hφ, hB, hd, hs, hb⟩
      refine ⟨φ.symm, isOrientedDiffeo_symm hφ, ?_, fun i j hij => ?_, ?_, ?_⟩
      · rw [← hB, symm_image_image, hB]
      · obtain ⟨h1, h2, h3, h4⟩ := hd j i (by
          rcases hij with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨σ.symm a, rfl, by rw [σ.apply_symm_apply]⟩)
        exact ⟨by rw [← h1, symm_image_image], h2.symm, by rw [← h3, symm_image_image],
          by rw [← h4, symm_image_image]⟩
      · rw [← hs, symm_image_image]
      · rw [← hb, symm_image_image]
    have htrans : ∀ (T S R : PlanarTangle) (σ : Fin T.diagram.n ≃ Fin S.diagram.n)
        (τ : Fin S.diagram.n ≃ Fin R.diagram.n), T.IsRenumbering S σ → S.IsRenumbering R τ →
        T.IsRenumbering R (σ.trans τ) := by
      rintro T S R σ τ ⟨φ, hφ, hB, hd, hs, hb⟩ ⟨ψ, hψ, hB', hd', hs', hb'⟩
      have hc : ∀ s : Set ℂ, (φ.trans ψ) '' s = ψ '' (φ '' s) := fun s => by
        rw [← image_comp]; rfl
      refine ⟨φ.trans ψ, isOrientedDiffeo_trans hφ hψ, ?_, fun i k hik => ?_, ?_, ?_⟩
      · rw [hc, hB, hB']
      · rcases hik with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hd 0 0 (Or.inl ⟨rfl, rfl⟩)
          obtain ⟨h1', h2', h3', h4'⟩ := hd' 0 0 (Or.inl ⟨rfl, rfl⟩)
          exact ⟨by rw [hc, h1, h1'], h2.trans h2', by rw [hc, h3, h3'], by rw [hc, h4, h4']⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hd a.succ (σ a).succ (Or.inr ⟨a, rfl, rfl⟩)
          obtain ⟨h1', h2', h3', h4'⟩ :=
            hd' (σ a).succ (τ (σ a)).succ (Or.inr ⟨σ a, rfl, rfl⟩)
          exact ⟨by rw [hc, h1, h1']; rfl, h2.trans h2', by rw [hc, h3, h3']; rfl,
            by rw [hc, h4, h4']; rfl⟩
      · rw [hc, hs, hs']
      · rw [hc, hb, hb']
    have hr : Equivalence fun T S : {T : LabelledPlanarTangle mulLabels //
        T.diagram.colour 0 = 1 ∧ (1 = 0 → ¬T.IsOuterBlack)} =>
        ∃ σ : Fin T.1.diagram.n ≃ Fin S.1.diagram.n,
          T.1.IsRenumbering S.1.toPlanarTangle σ ∧ ∀ i : Fin T.1.diagram.n,
            (Sigma.mk _ (T.1.label i) : LabelSet mulLabels) = Sigma.mk _ (S.1.label (σ i)) := by
      refine ⟨fun T => ⟨Equiv.refl _, hrefl _, fun i => rfl⟩, ?_, ?_⟩
      · rintro T S ⟨σ, hσ, hl⟩
        refine ⟨σ.symm, hsymm _ _ _ hσ, fun j => ?_⟩
        have := hl (σ.symm j)
        rw [σ.apply_symm_apply] at this
        exact this.symm
      · rintro T S R ⟨σ, hσ, hl⟩ ⟨τ, hτ, hl'⟩
        exact ⟨σ.trans τ, htrans _ _ _ _ _ hσ hτ, fun i => (hl i).trans (hl' (σ i))⟩
    obtain ⟨σ, hσ, hl⟩ := hr.eqvGen_iff.1 (Quot.eqvGen_exact h)
    have hσ' : σ = Equiv.refl _ := eq_refl_of_isRenumbering_mulTangle hσ
    have h0 := hl (0 : Fin 2)
    have h1 := hl (1 : Fin 2)
    rw [hσ'] at h0 h1
    exact ⟨eq_of_heq (Sigma.mk.inj h0).2, eq_of_heq (Sigma.mk.inj h1).2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For the sets of labels `L_k = Fin k`, with no label of colour `0`, there is a labelled
tangle whose outer disc has colour `0`: the beaded loop, its bead of colour `1` carrying the
one label of that colour.  The label of a disc is a label of the colour of that disc. -/
theorem exists_labelledPlanarTangle_outer_colour_zero :
    ∃ T : LabelledPlanarTangle fun k => Fin k, T.diagram.n = 1 ∧ T.diagram.colour 0 = 0 :=
  ⟨⟨ExamplesSanity.beadTangle, fun i => ⟨0, by
    show 0 < ExamplesSanity.beadDiagram.colour i.succ
    simp [ExamplesSanity.beadDiagram]⟩⟩, rfl, rfl⟩

/-! #### The multiplication tangle of the source -/

/-- `HasTwoStrings T p i q j p' i' q' j'`: a string of the tangle `T` runs from the marked
point `p` of the disc `D_i` to the marked point `q` of the disc `D_j`, and a string runs from
the marked point `p'` of `D_i'` to the marked point `q'` of `D_j'`. -/
def HasTwoStrings (T : PlanarTangle) (p : ℂ) (i : Fin (T.diagram.n + 1)) (q : ℂ)
    (j : Fin (T.diagram.n + 1)) (p' : ℂ) (i' : Fin (T.diagram.n + 1)) (q' : ℂ)
    (j' : Fin (T.diagram.n + 1)) : Prop :=
  ∃ a b : Fin T.diagram.curves.m,
    T.diagram.curves.endpoint (a, false) = p ∧ p ∈ T.diagram.marks i ∧
    T.diagram.curves.endpoint (a, true) = q ∧ q ∈ T.diagram.marks j ∧
    T.diagram.curves.endpoint (b, false) = p' ∧ p' ∈ T.diagram.marks i' ∧
    T.diagram.curves.endpoint (b, true) = q' ∧ q' ∈ T.diagram.marks j'

/-- There is a multiplication `1`-tangle drawn as in the source: three strings; the disc `D₁`
of radius `1 / 4` about `i / 2` above the disc `D₂` of radius `1 / 4` about `-i / 2`; black to
the right of the imaginary axis; every star to the left of it; a string from the marked point
`i` of the outer disc to the marked point `3 i / 4` of `D₁` and a string from the marked point
`-3 i / 4` of `D₂` to the marked point `-i` of the outer disc. -/
theorem exists_isMultiplication_one :
    ∃ T : PlanarTangle, T.IsMultiplication 1 ∧ T.diagram.curves.m = 3 ∧
      T.diagram.disc 1 = closedBall (I / 2) (1 / 4) ∧
      T.diagram.disc 2 = closedBall (-I / 2) (1 / 4) ∧
      T.black = {z | z ∈ T.diagram.complement ∧ 0 < z.re} ∧
      (∀ i, T.star i ⊆ {z | z.re < 0}) ∧
      HasTwoStrings T I 0 (3 / 4 * I) 1 (-(3 / 4) * I) 2 (-I) 0 := by
  obtain ⟨e1, e2, -, -, e3, e4⟩ := mulCurves_endpoint_eq
  refine ⟨mulTangle, isMultiplication_mulTangle, rfl, mulDiagram_disc.1, mulDiagram_disc.2.1,
    mulTangle_black, fun i w hw => re_neg_of_mem_mulStar hw, ?_⟩
  unfold HasTwoStrings
  exact ⟨(0 : Fin 3), (2 : Fin 3), e1,
    e1 ▸ mulTangle_endpoint_mem ((0 : Fin 3), false), e2,
    e2 ▸ mulTangle_endpoint_mem ((0 : Fin 3), true), e3,
    e3 ▸ mulTangle_endpoint_mem ((2 : Fin 3), false), e4,
    e4 ▸ mulTangle_endpoint_mem ((2 : Fin 3), true)⟩

/-- The tangle `mulTangle` is a multiplication tangle of colour `k` for `k = 1` only. -/
theorem isMultiplication_mulTangle_iff (k : ℕ) : mulTangle.IsMultiplication k ↔ k = 1 :=
  ⟨fun h => (h.2.1 0).symm, fun h => h ▸ isMultiplication_mulTangle⟩

/-- Arcs whose two ends lie at different places among three, with `2 k` ends at each place:
`k` arcs join each pair of places. -/
theorem card_joining_eq {A : Type*} [Fintype A] {k : ℕ} (f g : A → Fin 3)
    (hfg : ∀ a, f a ≠ g a)
    (hc : ∀ i, (Finset.univ.filter fun a => f a = i).card +
      (Finset.univ.filter fun a => g a = i).card = 2 * k)
    {i j : Fin 3} (hij : i ≠ j) :
    (Finset.univ.filter fun a => f a = i ∧ g a = j ∨ g a = i ∧ f a = j).card = k := by
  classical
  set P : Fin 3 → Fin 3 → ℕ := fun u v => (Finset.univ.filter fun a => f a = u ∧ g a = v).card
    with hP
  have hdiag : ∀ u, P u u = 0 := fun u =>
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ h => hfg a (h.1.trans h.2.symm))
  have hf : ∀ u, (Finset.univ.filter fun a => f a = u).card = ∑ v, P u v := by
    intro u
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
      fun a _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hP, Finset.filter_filter]
  have hg : ∀ u, (Finset.univ.filter fun a => g a = u).card = ∑ v, P v u := by
    intro u
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      fun a _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hP, Finset.filter_filter]
    congr 1
    ext a
    simp [and_comm]
  have hN : (Finset.univ.filter fun a => f a = i ∧ g a = j ∨ g a = i ∧ f a = j).card =
      P i j + P j i := by
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    · congr 2
      ext a
      simp [and_comm]
    · rw [Finset.disjoint_filter]
      intro a _ h h'
      exact hij (h.1.symm.trans h'.2)
  have e0 := hc 0
  have e1 := hc 1
  have e2 := hc 2
  rw [hf, hg, Fin.sum_univ_three, Fin.sum_univ_three] at e0 e1 e2
  have d0 := hdiag 0
  have d1 := hdiag 1
  have d2 := hdiag 2
  rw [hN]
  match i, j, hij with
  | 0, 1, _ => omega
  | 0, 2, _ => omega
  | 1, 0, _ => omega
  | 1, 2, _ => omega
  | 2, 0, _ => omega
  | 2, 1, _ => omega
  | 0, 0, h => exact absurd rfl h
  | 1, 1, h => exact absurd rfl h
  | 2, 2, h => exact absurd rfl h

/-- The three families of strings of a multiplication tangle of colour `k`: between any two of
its three discs there are exactly `k` strings, `3 k` strings in all.  Every disc has `2 k`
marked points and no string has both its ends on one disc, so the numbers of strings between
the three pairs of discs add up to `2 k` in pairs. -/
theorem ncard_arcs_between_of_isMultiplication {T : PlanarTangle} {k : ℕ}
    (hT : T.IsMultiplication k) {i j : Fin (T.diagram.n + 1)} (hij : i ≠ j) :
    {a : Fin T.diagram.curves.m | ∃ b, T.diagram.curves.endpoint (a, b) ∈ T.diagram.marks i ∧
      T.diagram.curves.endpoint (a, !b) ∈ T.diagram.marks j}.ncard = k := by
  classical
  obtain ⟨hn, hc, -, hsame, -⟩ := hT
  have hex : ∀ x : Fin T.diagram.curves.m × Bool, ∃ i, T.diagram.curves.endpoint x ∈
      T.diagram.marks i := fun x => T.diagram.ends.mapsTo (mem_univ x)
  choose d hd using hex
  have hd' : ∀ x i, T.diagram.curves.endpoint x ∈ T.diagram.marks i ↔ d x = i := fun x i =>
    ⟨fun h => by_contra fun hne =>
      Finset.disjoint_left.1 (disjoint_marks T.diagram hne) (hd x) h, fun h => h ▸ hd x⟩
  have hcount : ∀ i, (Finset.univ.filter fun x : Fin T.diagram.curves.m × Bool =>
      d x = i).card = 2 * k := by
    intro i
    rw [← hc i, ← T.diagram.card_marks i]
    refine Finset.card_bij (fun x _ => T.diagram.curves.endpoint x) ?_ ?_ ?_
    · intro x hx
      exact (hd' x i).2 (Finset.mem_filter.1 hx).2
    · intro x _ y _ h
      exact curveSystem_endpoint_injective T.diagram.curves h
    · intro p hp
      obtain ⟨x, -, rfl⟩ := T.diagram.ends.surjOn ⟨i, hp⟩
      exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hd' x i).1 hp⟩, rfl⟩
  have hsplit : ∀ i, (Finset.univ.filter fun a => d (a, false) = i).card +
      (Finset.univ.filter fun a => d (a, true) = i).card = 2 * k := by
    intro i
    rw [← hcount i, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool, add_comm]
  let e : Fin (T.diagram.n + 1) ≃ Fin 3 := finCongr (by rw [hn])
  have key := card_joining_eq (k := k) (fun a => e (d (a, false))) (fun a => e (d (a, true)))
    (fun a h => hsame a (d (a, false)) ⟨hd _, by rw [e.injective h]; exact hd _⟩)
    (fun u => by
      have := hsplit (e.symm u)
      simpa [Equiv.eq_symm_apply] using this)
    (e.injective.ne hij)
  rw [← key, Set.ncard_eq_toFinset_card']
  congr 1
  ext a
  simp [hd', e.apply_eq_iff_eq]

/-- A multiplication tangle of colour `k` has exactly `3 k` strings, closed strings included:
none of its strings is closed. -/
theorem card_strings_of_isMultiplication {k : ℕ} {T : PlanarTangle}
    (h : T.IsMultiplication k) :
    Fintype.card (Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l) = 3 * k := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, h.2.2.1, add_zero,
    card_arcs_eq_sum_colour, Finset.sum_congr rfl fun i _ => h.2.1 i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, h.1, smul_eq_mul]

/-- A multiplication tangle has two internal discs, so it is not an annular tangle. -/
theorem not_isAnnular_of_isMultiplication {T : PlanarTangle} {k : ℕ}
    (hT : T.IsMultiplication k) : ¬T.IsAnnular := fun h => by
  have h1 : T.diagram.n = 1 := h
  have h2 := hT.1
  omega

/-- An annular `1`-`0` tangle, the closing tangle: its one internal disc has two marked points,
joined by a string outside it, and its outer circle has none. -/
theorem exists_isAnnular_cap :
    ∃ T : PlanarTangle, T.IsAnnular ∧ T.diagram.colour 0 = 0 ∧
      (∀ i : Fin T.diagram.n, T.diagram.colour i.succ = 1) ∧ T.diagram.curves.m = 1 ∧
      T.diagram.curves.l = 0 ∧ ¬T.IsOuterBlack :=
  ⟨ExamplesSanity.beadTangle, rfl, rfl, fun _ => rfl, rfl, rfl,
    ExamplesSanity.not_isOuterBlack_beadTangle⟩

/-- The round hole without strings is an annular `0`-`0` tangle in both kinds of colour `0`. -/
theorem isAnnular_holeTangle (b : Bool) : (ExamplesSanity.holeTangle b).IsAnnular := rfl

open MulPicture in
/-- A composite along two marked points: the diameter inserted into the upper disc of the
multiplication `1`-tangle gives the annular tangle with the lower disc alone, whose two discs have
colour one. -/
theorem isComposite_mulTangle_diamTangle :
    mulTangle.IsComposite 1 DiamCross.diamTangle lowTangle ∧ lowTangle.IsAnnular ∧
      ∀ i, lowTangle.diagram.colour i = 1 := by
  refine ⟨isComposite_mulTangle rfl ?_ rfl ?_ ?_, rfl, fun _ => rfl⟩
  · simp [DiamCross.diamTangle, DiamCross.twoSided, DiamCross.diamDiagram]
    rw [pair_comm]
    congr 1
    all_goals simp [Complex.ext_iff]
  · rw [segment_eq_image]
    ext z
    simp only [CurveSystem.support, mem_iUnion]
    constructor
    · rintro ⟨a | c, t, ht, rfl⟩
      · refine ⟨t, ht, ?_⟩
        show _ = DiamCross.vseg (-1) 2 t
        apply Complex.ext
        · simp [DiamCross.vseg]
        · simp [DiamCross.vseg]; ring
      · exact c.elim0
    · rintro ⟨t, ht, rfl⟩
      refine ⟨.inl (0 : Fin 1), t, ht, ?_⟩
      show DiamCross.vseg (-1) 2 t = _
      apply Complex.ext
      · simp [DiamCross.vseg]
      · simp [DiamCross.vseg]; ring
  · show DiamCross.diamDiagram.complement ∩ {z | 0 < z.re} = _
    rw [DiamCross.diamDiagram_complement]
    ext z
    simp
    intros
    linarith

/-- A tangle without internal discs is not annular. -/
theorem exists_not_isAnnular : ∃ T : PlanarTangle, T.diagram.n = 0 ∧ ¬T.IsAnnular :=
  ⟨ExamplesSanity.emptyTangle false, rfl, Nat.zero_ne_one⟩

/-- Being annular depends only on the class in the planar operad. -/
theorem isAnnular_iff_of_equiv {T S : PlanarTangle} (h : T.Equiv S) :
    T.IsAnnular ↔ S.IsAnnular :=
  Eq.congr_left (colour_eq_of_equiv h).1

/-! #### A multiplication tangle of colour `2` -/

/-- There is a multiplication `2`-tangle.  Its discs `D₁` and `D₂`, of radius `1 / 4` about
`i / 2` and `-i / 2`, are those of the multiplication `1`-tangle above; its six strings lie on
the imaginary axis and on the vertical line `re z = 3 / 20`, two of them between any two of the
three discs; it is black between the two lines, and the stars of its three discs lie to the
left of the imaginary axis, where one white region touches them all. -/
theorem exists_isMultiplication_two :
    ∃ T : PlanarTangle, T.IsMultiplication 2 ∧ T.diagram.curves.m = 6 ∧
      T.diagram.disc 1 = closedBall (I / 2) (1 / 4) ∧
      T.diagram.disc 2 = closedBall (-I / 2) (1 / 4) ∧
      T.diagram.curves.support ⊆ {z | z.re = 0 ∨ z.re = 3 / 20} ∧
      T.black = {z | z ∈ T.diagram.complement ∧ 0 < z.re ∧ z.re < 3 / 20} ∧
      ∀ i, T.star i ⊆ {z | z.re < 0} := by
  refine ⟨MulTwo.twoTangle false, MulTwo.isMultiplication_twoTangle, rfl,
    (MulTwo.twoDiagram_disc_succ (0 : Fin 2)).trans ?_,
    (MulTwo.twoDiagram_disc_succ (1 : Fin 2)).trans ?_, fun z hz => ?_, rfl,
    fun i w hw => MulTwo.re_neg_of_mem_twoStar (by simp) hw⟩
  · exact congrArg (closedBall · (1 / 4)) axisPt_half.1
  · exact congrArg (closedBall · (1 / 4)) axisPt_half.2
  · obtain ⟨a, ha, -⟩ := (MulTwo.mem_twoCurves_support z).1 hz
    show z.re = 0 ∨ z.re = 3 / 20
    rw [ha]
    exact MulTwo.arcX_eq a

/-- The star of a disc matters.  In the multiplication `2`-tangle above each disc has two white
intervals between marked points.  Moving the star of `D₁` to its other white interval, to the
right of the line `re z = 3 / 20`, gives a tangle with the same discs, marked points, strings
and shading and the same stars of the outer disc and of `D₂` that is not a multiplication
tangle of any colour: no white region touches its three stars.  It is not diffeomorphic to the
multiplication tangle, and with the same labels on the internal discs the two have different
classes in `T_2(L)`. -/
theorem exists_not_isMultiplication_of_star :
    ∃ T S : PlanarTangle, T.IsMultiplication 2 ∧ S.diagram = T.diagram ∧ S.black = T.black ∧
      S.star 0 = T.star 0 ∧ S.star 2 = T.star 2 ∧ (S.star 1).Nonempty ∧
      S.star 1 ⊆ {z | 3 / 20 < z.re} ∧ (∀ i, T.star i ⊆ {z | z.re < 0}) ∧
      (∀ k, ¬S.IsMultiplication k) ∧ ¬T.Equiv S ∧
      ∀ (hT : T.diagram.colour 0 = 2 ∧ (2 = 0 → ¬T.IsOuterBlack))
        (hS : S.diagram.colour 0 = 2 ∧ (2 = 0 → ¬S.IsOuterBlack)),
        (Quot.mk _ ⟨⟨T, fun _ => ()⟩, hT⟩ : TangleClasses (fun _ => Unit) 2) ≠
          Quot.mk _ ⟨⟨S, fun _ => ()⟩, hS⟩ := by
  refine ⟨MulTwo.twoTangle false, MulTwo.twoTangle true, MulTwo.isMultiplication_twoTangle, rfl,
    rfl, MulTwo.twoStar_true_eq (i := 0) (by decide), MulTwo.twoStar_true_eq (i := 2) (by decide),
    ⟨_, MulTwo.rightPt_mem_twoStar⟩, fun w hw => MulTwo.lt_re_of_mem_twoStar hw,
    fun i w hw => MulTwo.re_neg_of_mem_twoStar (by simp) hw,
    MulTwo.not_isMultiplication_twoTangle, MulTwo.not_equiv_twoTangle, fun hT hS heq => ?_⟩
  have h := congrArg (Quot.lift (fun T => MulTwo.TouchesStars T.1.toPlanarTangle)
    (fun A B ⟨σ, h, _⟩ => propext (MulTwo.touchesStars_iff_of_isRenumbering h))) heq
  exact MulTwo.not_touchesStars_twoTangle (Eq.mp h MulTwo.touchesStars_twoTangle)

end Multiplication

/-! ### Three discs and a circle: labels and classes -/

section ThreeDiscs

open Metric ThreeDiscs

/-- Example. The tangle `threeDiscsTangle` has three internal discs of colour `0` on the
vertical axis: `D₁` of radius `1 / 16` around `-3 i / 8`, `D₂` of radius `1 / 4` around `i / 2`
and `D₃` of radius `1 / 16` around `-5 i / 8`. -/
theorem threeDiscsTangle_disc :
    threeDiscsTangle.diagram.n = 3 ∧ (∀ i, threeDiscsTangle.diagram.colour i = 0) ∧
      threeDiscsTangle.diagram.disc 1 = closedBall ⟨0, -(3 / 8)⟩ (1 / 16) ∧
      threeDiscsTangle.diagram.disc 2 = closedBall ⟨0, 1 / 2⟩ (1 / 4) ∧
      threeDiscsTangle.diagram.disc 3 = closedBall ⟨0, -(5 / 8)⟩ (1 / 16) := by
  refine ⟨rfl, fun _ => rfl, (disc_threeDiscsDiagram 0).trans ?_,
    (disc_threeDiscsDiagram 1).trans ?_, (disc_threeDiscsDiagram 2).trans ?_⟩ <;>
  simp [discCentre, discHeight, discRadius]

/-- The one string of `threeDiscsTangle` is the circle of radius `1 / 4` around `-i / 2`, and
the tangle is black inside the circle, around `D₁` and `D₃`; the disc `D₂` lies outside. -/
theorem threeDiscsTangle_black :
    threeDiscsTangle.diagram.curves.support = sphere ⟨0, -(1 / 2)⟩ (1 / 4) ∧
      threeDiscsTangle.black = ball ⟨0, -(1 / 2)⟩ (1 / 4) \
        (closedBall ⟨0, -(3 / 8)⟩ (1 / 16) ∪ closedBall ⟨0, -(5 / 8)⟩ (1 / 16)) :=
  ⟨support_loopSystem, rfl⟩

/-- Example. The tangle with three discs and a circle, its discs `D₁`, `D₂` and `D₃` labelled
by the booleans `ℓ 0`, `ℓ 1` and `ℓ 2`. -/
noncomputable def threeDiscsLabelled (ℓ : Fin 3 → Bool) : LabelledPlanarTangle fun _ => Bool where
  toPlanarTangle := threeDiscsTangle
  label := ℓ

/-- Example. The class in `T_0(L)` of the labelled tangle with three discs and a circle. -/
noncomputable def threeDiscsClass (ℓ : Fin 3 → Bool) : TangleClasses (fun _ => Bool) 0 :=
  Quot.mk _ ⟨threeDiscsLabelled ℓ, rfl, fun _ => not_isOuterBlack_threeDiscsTangle⟩

/-- The class remembers the label of the disc `D₂`, the one outside the circle: no
diffeomorphism of the picture carries it to a disc inside, whatever the numbering. -/
theorem threeDiscsClass_label_one {ℓ ℓ' : Fin 3 → Bool}
    (h : threeDiscsClass ℓ = threeDiscsClass ℓ') : ℓ 1 = ℓ' 1 := by
  obtain ⟨f, hf⟩ := exists_prop_tangleClasses
  have h1 : f (threeDiscsClass ℓ) ↔ ℓ 1 = true :=
    (hf _).trans (exists_disjoint_closure_black_iff ℓ)
  have h2 : f (threeDiscsClass ℓ') ↔ ℓ' 1 = true :=
    (hf _).trans (exists_disjoint_closure_black_iff ℓ')
  rw [h] at h1
  exact Bool.eq_iff_iff.2 (h1.symm.trans h2)

/-- Exchanging the labels of the disc `D₂` outside the circle and of the disc `D₃` inside
changes the class. -/
theorem threeDiscsClass_ne :
    threeDiscsClass ![false, true, false] ≠ threeDiscsClass ![false, false, true] :=
  fun h => by simpa using threeDiscsClass_label_one h

/-- The class in `T_0(L)` of the tangle `T`, of colour `0` and not black next to its outer
circle, with its internal discs labelled by `ℓ`. -/
def tangleClass {L : ℕ → Type} (T : PlanarTangle)
    (h : T.diagram.colour 0 = 0 ∧ (0 = 0 → ¬T.IsOuterBlack))
    (ℓ : ∀ i : Fin T.diagram.n, L (T.diagram.colour i.succ)) : TangleClasses L 0 :=
  Quot.mk _ ⟨⟨T, ℓ⟩, h⟩

/-- Exchanging labels changes the class, said without the examples of this file: there are a
tangle with three internal discs of colour `0` and two labellings of it by booleans, the second
being the first with the labels of the second and of the third disc exchanged (`-1 = 2` and
`-2 = 1` among the indices `0, 1, 2`), whose classes are different. -/
theorem exists_tangleClasses_ne :
    ∃ (T : PlanarTangle) (h : T.diagram.colour 0 = 0 ∧ (0 = 0 → ¬T.IsOuterBlack))
      (ℓ ℓ' : Fin T.diagram.n → Bool), T.diagram.n = 3 ∧ (∀ i, T.diagram.colour i = 0) ∧
      (∀ i, ℓ' (-i) = ℓ i) ∧
      tangleClass (L := fun _ => Bool) T h ℓ ≠ tangleClass T h ℓ' :=
  ⟨threeDiscsTangle, ⟨rfl, fun _ => not_isOuterBlack_threeDiscsTangle⟩,
    ![false, true, false], ![false, false, true], rfl, fun _ => rfl,
    (by decide : ∀ i : Fin 3, ![false, false, true] (-i) = ![false, true, false] i),
    threeDiscsClass_ne⟩

/-- In `T_0(L)` the tangles without strings and internal discs make up one class, that of the
white one: the black one, which is black next to the outer circle, is not admitted. -/
theorem tangleClass_eq_of_empty {L : ℕ → Type} (T S : PlanarTangle)
    (hT : T.diagram.colour 0 = 0 ∧ (0 = 0 → ¬T.IsOuterBlack))
    (hS : S.diagram.colour 0 = 0 ∧ (0 = 0 → ¬S.IsOuterBlack))
    (ℓ : ∀ i : Fin T.diagram.n, L (T.diagram.colour i.succ))
    (ℓ' : ∀ i : Fin S.diagram.n, L (S.diagram.colour i.succ))
    (hTn : T.diagram.n = 0) (hTs : T.diagram.curves.support = ∅)
    (hSn : S.diagram.n = 0) (hSs : S.diagram.curves.support = ∅) :
    tangleClass T hT ℓ = tangleClass S hS ℓ' := by
  have hblack : ∀ R : PlanarTangle, R.diagram.n = 0 → R.diagram.curves.support = ∅ →
      ¬R.IsOuterBlack → R.black = ∅ := fun R hn hs hb =>
    (black_eq_empty_or_ball R hn hs).resolve_right fun h =>
      hb ((isOuterBlack_iff_black_eq_ball R hn hs).2 h)
  have hzero : ∀ R : PlanarTangle, R.diagram.n = 0 → ∀ i : Fin (R.diagram.n + 1), i = 0 :=
    fun R hn i => Fin.ext (by have := i.isLt; simp; omega)
  have hmarks : ∀ R : PlanarTangle, R.diagram.colour 0 = 0 → R.diagram.marks 0 = ∅ :=
    fun R h => Finset.card_eq_zero.1 (by rw [R.diagram.card_marks, h])
  have hdisc : ∀ R : PlanarTangle, R.diagram.disc 0 = closedBall 0 1 := fun R => by
    rw [PlanarDiagram.disc, R.diagram.chart_zero]
    exact image_id _
  refine Quot.sound ⟨finCongr (hTn.trans hSn.symm), ⟨Homeomorph.refl ℂ, isOrientedDiffeo_refl,
    image_id _, fun i j _ => ?_, ?_, ?_⟩, fun i => (Fin.cast hTn i).elim0⟩
  · obtain rfl := hzero T hTn i
    obtain rfl := hzero S hSn j
    refine ⟨?_, hT.1.trans hS.1.symm, ?_, ?_⟩
    · rw [hdisc, hdisc]
      exact image_id _
    · rw [hmarks T hT.1, hmarks S hS.1]
      simp
    · rw [T.star_zero 0 hT.1, S.star_zero 0 hS.1, image_empty]
  · rw [hTs, hSs, image_empty]
  · rw [hblack T hTn hTs (hT.2 rfl), hblack S hSn hSs (hS.2 rfl), image_empty]

/-- Without any labels there are still labelled tangles, those without internal discs: the
source's tangles without boxes.  The outer disc carries no label. -/
theorem exists_labelledPlanarTangle_of_isEmpty (L : ℕ → Type) (_h : ∀ k, IsEmpty (L k)) :
    ∃ T : LabelledPlanarTangle L, T.diagram.n = 0 :=
  ⟨⟨ExamplesSanity.emptyTangle false, fun i => i.elim0⟩, rfl⟩

/-- Without any labels a labelled tangle has no internal disc, since every internal disc
carries a label of its own colour; a labelled planar network instead leaves unlabelled the
boxes whose size has no label, so that without any labels every planar network is a labelled
network, in exactly one way. -/
theorem labelledPlanarTangle_n_eq_zero_of_isEmpty (L : ℕ → Type) (h : ∀ k, IsEmpty (L k)) :
    (∀ T : LabelledPlanarTangle L, T.diagram.n = 0) ∧
      Function.Bijective (LabelledPlanarNetwork.toPlanarNetwork (L := L)) :=
  ⟨fun T => by
    by_contra hn
    exact (h _).false (T.label ⟨0, Nat.pos_of_ne_zero hn⟩),
    labelledPlanarNetwork_bijective_of_isEmpty h⟩

/-- The source's labelling read by the letter, a label on each disc whose colour has a
nonempty set of labels and none on the other discs, is a labelling of every disc over the
family that has one blank label `none` in the colours without labels: a bijection that keeps
the tangle and the labels. -/
theorem exists_equiv_literal_labelling (L : ℕ → Type*) :
    ∃ e : (Σ T : PlanarTangle, ∀ i : Fin T.diagram.n,
        Nonempty (L (T.diagram.colour i.succ)) → L (T.diagram.colour i.succ)) ≃
      LabelledPlanarTangle fun k => {x : Option (L k) // x = none ↔ IsEmpty (L k)},
      ∀ T f, ∃ lab, e ⟨T, f⟩ = ⟨T, lab⟩ ∧ ∀ i h, (lab i).1 = some (f i h) := by
  classical
  refine ⟨
    { toFun := fun p => ⟨p.1, fun i =>
        if h : Nonempty (L (p.1.diagram.colour i.succ)) then
          ⟨some (p.2 i h), by simp⟩
        else ⟨none, by simpa using h⟩⟩
      invFun := fun T => ⟨T.toPlanarTangle, fun i h =>
        (T.label i).1.get (Option.isSome_iff_ne_none.2 fun hn =>
          ((T.label i).2.1 hn).false h.some)⟩
      left_inv := ?_
      right_inv := ?_ }, fun T f => ⟨_, rfl, fun i h => by simp [h]⟩⟩
  · rintro ⟨T, f⟩
    refine Sigma.ext rfl (heq_of_eq (funext fun i => funext fun h => ?_))
    simp [h]
  · rintro ⟨T, lab⟩
    dsimp only
    congr 1
    funext i
    by_cases h : Nonempty (L (T.diagram.colour i.succ))
    · simp [h]
    · have hn : (lab i).1 = none := (lab i).2.2 (not_nonempty_iff.1 h)
      simp only [h, ↓reduceDIte]
      exact Subtype.ext hn.symm

end ThreeDiscs

end PlanarAlgebra.TangleTests
