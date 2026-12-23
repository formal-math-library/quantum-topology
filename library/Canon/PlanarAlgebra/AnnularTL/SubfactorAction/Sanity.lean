import Canon.PlanarAlgebra.AnnularTL.SubfactorAction
import Canon.Lemmas.PlanarAlgebra.ColourPermutation
import Canon.Lemmas.PlanarAlgebra.SliceOperators
import Canon.Lemmas.FurtherTheory.AnnularLevelForm
import Canon.Lemmas.FurtherTheory.AnnularLevels
import Canon.Lemmas.FurtherTheory.AnnularReflection
import Canon.Lemmas.FurtherTheory.StarNorm
import Canon.Lemmas.FurtherTheory.StraightGap
import Canon.Lemmas.PlanarAlgebra.AnnularTL.Form
import Canon.Lemmas.PlanarAlgebra.ChargeCStar
import Canon.Lemmas.PlanarAlgebra.AnnularTL.Levels
import Canon.Lemmas.PlanarAlgebra.AnnularTL.GluingIsotopy
import Canon.Lemmas.PlanarAlgebra.Moves
import Canon.Lemmas.PlanarAlgebra.PresentationBasics
import Canon.Lemmas.PlanarAlgebra.TensorPresentation
import Canon.Lemmas.PlanarAlgebra.ThroughString
import Canon.PlanarAlgebra.AnnularTL.Witnesses.SpinModel
import Canon.PlanarAlgebra.RightTrace.Sanity
import Canon.PlanarAlgebra.Star.Sanity
import Canon.FurtherNotions.AnnularIsotopy.Realization.Witnesses.Isotopy
import Canon.FurtherNotions.AnnularIsotopy.Realization.Witnesses.Moves

/-!
# Tests for annular Temperley–Lieb tangles acting on planar algebras
-/

namespace PlanarAlgebraB

namespace AnnularTLSanity

open AnnularTL BasicSanity WordCalc

universe u v w

variable {L : ℕ → Type u}

/-! ### Boundaries and tangles -/

/-- The shading at the distinguished interval is the shading in front of the point zero. -/
theorem markShade_eq_gapShade (a : ShadedObj) : markShade a = a.gapShade 0 := by
  cases a <;> rfl

/-- The levels in which the spaces of the boundaries lie. -/
theorem levelIndex_values (k : ℕ+) :
    levelIndex (.empty false) = 0 ∧ levelIndex (.empty true) = 1 ∧ levelIndex (.marked k) = k :=
  ⟨rfl, rfl, rfl⟩

/-- The straight strings that bring a boundary into its level change the unshaded far left region
into the region at its distinguished interval. -/
theorem shade_levelIndex_sub_weight (a : ShadedObj) :
    shade false (levelIndex a - a.weight) = markShade a := by
  rcases a with (_ | _) | k
  · rfl
  · rfl
  · show shade false ((k : ℕ) - (k : ℕ)) = false
    rw [Nat.sub_self]
    rfl

/-- The radial tangle with a zigzag above the hole. -/
def zigzag : AnnularTLTangle (.marked 1) (.marked 1) where
  left := 0
  right := 0
  above := [(0, true), (1, false)]
  below := []
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- Removing a zigzag is an isotopy move. -/
theorem isIsotopyMove_zigzag :
    zigzag.IsIsotopyMove (AnnularTLTangle.id (.marked 1)) :=
  ⟨[], [((0 : ℕ), Sum.inr ⟨1, none⟩)], [Slice.cap 0, Slice.cup 1], [], rfl, rfl,
    Or.inl ⟨⟨0, Or.inl rfl⟩, rfl⟩⟩

/-- Inserting a zigzag is an isotopy as well as removing one. -/
theorem isIsotopic_zigzag :
    zigzag.IsIsotopic (AnnularTLTangle.id (.marked 1)) ∧
      (AnnularTLTangle.id (.marked 1)).IsIsotopic zigzag :=
  ⟨Relation.EqvGen.rel _ _ isIsotopyMove_zigzag,
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ isIsotopyMove_zigzag)⟩

/-- The radial tangle with the mirror zigzag above the hole. -/
def zigzag' : AnnularTLTangle (.marked 1) (.marked 1) where
  left := 0
  right := 0
  above := [(1, true), (0, false)]
  below := []
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- The mirror zigzag is isotopic to the radial tangle. -/
theorem isIsotopic_zigzag' : zigzag'.IsIsotopic (AnnularTLTangle.id (.marked 1)) :=
  Relation.EqvGen.rel _ _ ⟨[], [((0 : ℕ), Sum.inr ⟨1, none⟩)], [Slice.cap 1, Slice.cup 0], [],
    rfl, rfl, Or.inl ⟨⟨0, Or.inr rfl⟩, rfl⟩⟩

/-- Removing the mirror zigzag is a single move too. -/
theorem isIsotopyMove_zigzag' : zigzag'.IsIsotopyMove (AnnularTLTangle.id (.marked 1)) :=
  ⟨[], [((0 : ℕ), Sum.inr ⟨1, none⟩)], [Slice.cap 1, Slice.cup 0], [], rfl, rfl,
    Or.inl ⟨⟨0, Or.inr rfl⟩, rfl⟩⟩

/-- The radial tangle of `[1]` with a circle above the hole and on the right of the left string. -/
def circleAbove : AnnularTLTangle (.marked 1) (.marked 1) where
  left := 0
  right := 0
  above := [(1, true), (1, false)]
  below := []
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- The radial tangle of `[1]` with a circle below the hole, at the far left. -/
def circleBelow : AnnularTLTangle (.marked 1) (.marked 1) where
  left := 0
  right := 0
  above := []
  below := [(0, true), (0, false)]
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- A circle can be removed above the hole and below it, on either side of a string; a zigzag is
no circle. -/
theorem isCircleRemoval_values :
    circleAbove.IsCircleRemoval (AnnularTLTangle.id (.marked 1)) ∧
      circleBelow.IsCircleRemoval (AnnularTLTangle.id (.marked 1)) ∧
      ¬ zigzag.IsCircleRemoval (AnnularTLTangle.id (.marked 1)) := by
  refine ⟨⟨[], [((0 : ℕ), Sum.inr ⟨1, none⟩)], 1, rfl, rfl⟩,
    ⟨[((0 : ℕ), Sum.inr ⟨1, none⟩)], [], 0, rfl, rfl⟩, ?_⟩
  rintro ⟨u, v, p, hT, hT'⟩
  rcases u with _ | ⟨g, _ | ⟨g', u⟩⟩ <;>
    simp [AnnularTLTangle.word, AnnularTLTangle.id, zigzag, plainWord, plainSlice, Slice.cap,
      Slice.cup] at hT hT'
  all_goals omega

/-- The radial tangle of `[1]` with a circle beside the hole, on its right: the cap lies above
the hole and the cup below it. -/
def circleBeside : AnnularTLTangle (.marked 1) (.marked 1) where
  left := 0
  right := 2
  above := [(1, true)]
  below := [(1, false)]
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- The radial tangle of `[1]` with a circle below the hole, on the right of the string. -/
def circleBelowRight : AnnularTLTangle (.marked 1) (.marked 1) where
  left := 0
  right := 0
  above := []
  below := [(1, true), (1, false)]
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- A cap moves past the hole by an exchange of heights. -/
theorem isIsotopyMove_exchange_hole : circleBelowRight.IsIsotopyMove circleBeside :=
  ⟨[], [Slice.cup 1], [((0 : ℕ), Sum.inr ⟨1, none⟩), Slice.cap 1],
    [Slice.cap 1, ((0 : ℕ), Sum.inr ⟨1, none⟩)], rfl, rfl,
    Or.inr (Or.inl ⟨((0 : ℕ), Sum.inr ⟨1, none⟩), Sum.inl true, 0, rfl, rfl⟩)⟩

/-- A circle beside the hole is isotopic to the same circle below it. -/
theorem isIsotopic_exchange_hole : circleBeside.IsIsotopic circleBelowRight :=
  Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ isIsotopyMove_exchange_hole)

/-- The radial tangle of `[1]` with a circle beside the hole, on its left: the cap lies above
the hole and the cup below it. -/
def circleBesideLeft : AnnularTLTangle (.marked 1) (.marked 1) where
  left := 2
  right := 0
  above := [(0, true)]
  below := [(0, false)]
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- A cap on the left of the hole moves past it in one move: above the hole, it pushes the hole
two places to the right. -/
theorem isIsotopyMove_exchange_hole_left : circleBesideLeft.IsIsotopyMove circleBelow :=
  ⟨[], [Slice.cup 0], [Slice.cap 0, ((2 : ℕ), Sum.inr ⟨1, none⟩)],
    [((0 : ℕ), Sum.inr ⟨1, none⟩), Slice.cap 0], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.cap 0, Sum.inr ⟨1, none⟩, 0, rfl, rfl⟩)⟩

/-- A slice on the left of the hole moves past it, the hole being carried along: a circle on the
left of the hole is isotopic to the same circle below it. -/
theorem isIsotopic_exchange_hole_left : circleBesideLeft.IsIsotopic circleBelow :=
  Relation.EqvGen.rel _ _ ⟨[], [Slice.cup 0], [Slice.cap 0, ((2 : ℕ), Sum.inr ⟨1, none⟩)],
    [((0 : ℕ), Sum.inr ⟨1, none⟩), Slice.cap 0], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.cap 0, Sum.inr ⟨1, none⟩, 0, rfl, rfl⟩)⟩

/-- Two circles beside the string of `[1]`, one on each side, started on the left first. -/
def circlesLeftFirst : AnnularTLTangle (.marked 1) (.marked 1) where
  left := 0
  right := 0
  above := [(0, true), (3, true), (3, false), (0, false)]
  below := []
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- The same two circles, started on the right first. -/
def circlesRightFirst : AnnularTLTangle (.marked 1) (.marked 1) where
  left := 0
  right := 0
  above := [(1, true), (0, true), (3, false), (0, false)]
  below := []
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- Two caps away from the hole exchange their heights. -/
theorem isIsotopic_exchange_caps : circlesLeftFirst.IsIsotopic circlesRightFirst :=
  Relation.EqvGen.rel _ _ ⟨[], [Slice.cup 3, Slice.cup 0, ((0 : ℕ), Sum.inr ⟨1, none⟩)],
    [Slice.cap 0, Slice.cap 3], [Slice.cap 1, Slice.cap 0], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.cap 0, Sum.inl true, 1, rfl, rfl⟩)⟩

open ComparisonTheorems.AnnularIsotopy in
/-- **The moves are the isotopies of the annulus.**  Every tangle is read, from top to bottom, from
a smooth curve in the annulus.  If two tangles are read from the curves `C` and `C'`, then moves
connect them if and only if a smooth isotopy of the annulus that fixes both boundary rectangles
pointwise at every time carries `C` onto `C'`. -/
theorem isIsotopic_iff_isotopy_of_annulus (a b : ShadedObj) :
    (∀ T : AnnularTLTangle a b, ∃ C : GeometricTangle a b, C.Realizes T) ∧
      ∀ (T T' : AnnularTLTangle a b) (C C' : GeometricTangle a b),
        C.Realizes T → C'.Realizes T' → (T.IsIsotopic T' ↔ ∃ H : ℝ → ℂ → ℂ,
          IsIsotopyRelBoundary (PlanarAlgebra.annulus a.weight b.weight) H ∧
            H 1 '' C.curve = C'.curve) :=
  ⟨exists_realizes, fun _ _ C C' hC hC' => ⟨fun h => isIsotopic_of_isIsotopic h hC hC',
    fun h => GeometricTangle.IsIsotopic.isIsotopic (T := C) (T' := C') h hC hC'⟩⟩

/-- The radial tangle leaves what is put into it unchanged. -/
theorem insert_id (a : ShadedObj) (X : TangleB L (markShade a) a.weight a.weight) :
    (AnnularTLTangle.id a).insert X = X := by
  obtain ⟨w, hw⟩ := X
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show [] ++ w.map (Slice.shift 0) ++ [] = w
  rw [List.map_congr_left (fun g _ => Slice.shift_zero g), List.map_id']
  simp

/-- Surrounding the straight string by a circle above the hole gives that one circle. -/
theorem charge_insert_circleAbove :
    (circleAbove.insert (L := fun _ => ℂ) (1 : TangleB (fun _ => ℂ) false 1 1)).charge = -1 := by
  decide

/-- Gluing respects isotopy of the inner annulus. -/
theorem isIsotopic_comp {a b c : ShadedObj} (S : AnnularTLTangle b c) {T T' : AnnularTLTangle a b}
    (h : T.IsIsotopic T') : (S.comp T).IsIsotopic (S.comp T') := by
  have e : ∀ U : AnnularTLTangle a b, (S.comp U).word =
      plainWord S.above ++ U.word.map (Slice.shift S.left) ++ plainWord S.below := fun U => by
    simp [AnnularTLTangle.word, AnnularTLTangle.comp, plainWord_append, plainWord_plainShift,
      Slice.shift]
  induction h with
  | rel X Y h =>
    refine Relation.EqvGen.rel _ _ ?_
    show Step _ (S.comp X).word (S.comp Y).word
    rw [e, e]
    exact ((h.map_shift S.left).append_left _).append_right _
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Gluing respects isotopy of the outer annulus: whatever fills the hole moves along with it, a
slice passing the hole becoming a slice passing each slice of the filling. -/
theorem isIsotopic_comp_left {a b c : ShadedObj} {S S' : AnnularTLTangle b c} (h : S.IsIsotopic S')
    (T : AnnularTLTangle a b) : (S.comp T).IsIsotopic (S'.comp T) := by
  induction h with
  | rel X Y h => exact AnnularTLTangle.isIsotopic_comp_of_isotopyMove h T
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Gluing is well defined on isotopy classes of annular tangles, as composition in the annular
category requires. -/
theorem isIsotopic_comp_both {a b c : ShadedObj} {S S' : AnnularTLTangle b c}
    {T T' : AnnularTLTangle a b} (hS : S.IsIsotopic S') (hT : T.IsIsotopic T') :
    (S.comp T).IsIsotopic (S'.comp T') :=
  Relation.EqvGen.trans _ _ _ (isIsotopic_comp_left hS T) (isIsotopic_comp S' hT)

/-- One isotopy step leaves every inserted tangle the same, whatever the labels and the shading of
the hole: a wrong move is seen by some filling. -/
theorem insert_eq_of_isIsotopyStep {a b : ShadedObj} {T T' : AnnularTLTangle a b}
    (h : T.IsIsotopyMove T') (X : TangleB L (markShade a) a.weight a.weight) :
    T.insert X = T'.insert X :=
  AnnularTLTangle.insert_eq_of_step T T' h X

/-- Isotopic tangles insert every tangle alike. -/
theorem insert_eq_of_isIsotopic {a b : ShadedObj} {T T' : AnnularTLTangle a b}
    (h : T.IsIsotopic T') (X : TangleB L (markShade a) a.weight a.weight) :
    T.insert X = T'.insert X :=
  AnnularTLTangle.insert_eq_of_isotopic h X

/-- One isotopy step leaves the map of a tangle the same in every presentation, over any
commutative ring and without hypothesis. -/
theorem annularMap_eq_of_isIsotopyStep {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)]
    [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)} (Φ : Presentation K L P incl)
    {a b : ShadedObj} {T T' : AnnularTLTangle a b} (h : T.IsIsotopyMove T') :
    Φ.annularMap T = Φ.annularMap T' :=
  Φ.annularMap_eq_of_isotopic (Relation.EqvGen.rel _ _ h)

/-- Gluing isotopic annuli on either side gives tangles that insert alike: what a glued tangle
does depends only on the isotopy classes of its two parts. -/
theorem insert_comp_of_isIsotopic {a b c : ShadedObj} {S S' : AnnularTLTangle b c}
    {T T' : AnnularTLTangle a b} (hS : S.IsIsotopic S') (hT : T.IsIsotopic T')
    (X : TangleB L (markShade a) a.weight a.weight) :
    (S.comp T).insert X = (S'.comp T').insert X := by
  rw [AnnularTLTangle.insert_comp, AnnularTLTangle.insert_comp,
    AnnularTLTangle.insert_eq_of_isotopic hT, AnnularTLTangle.insert_eq_of_isotopic hS]

/-- Gluing two annuli is inserting into the inner one and then into the outer one. -/
theorem insert_comp {a b c : ShadedObj} (S : AnnularTLTangle b c) (T : AnnularTLTangle a b)
    (X : TangleB L (markShade a) a.weight a.weight) :
    (S.comp T).insert X = S.insert (T.insert X) := by
  obtain ⟨w, hw⟩ := X
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show plainWord (S.above ++ plainShift S.left T.above) ++ w.map (Slice.shift (S.left + T.left)) ++
      plainWord (plainShift S.left T.below ++ S.below) =
    plainWord S.above ++ (plainWord T.above ++ w.map (Slice.shift T.left) ++
      plainWord T.below).map (Slice.shift S.left) ++ plainWord S.below
  simp [plainWord_append, plainWord_plainShift, Slice.shift, Function.comp_def, Nat.add_assoc]

/-- The tangle that closes the last string of the boundary `[2]` around the right. -/
def closeTwo : AnnularTLTangle (.marked 2) (.marked 1) where
  left := 0
  right := 1
  above := [(1, true)]
  below := [(1, false)]
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- The tangle that closes the string of `[1]` around the right. -/
def closeOneRight : AnnularTLTangle (.marked 1) (.empty false) where
  left := 0
  right := 1
  above := [(0, true)]
  below := [(0, false)]
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- The tangle that closes the string of `[1]` around the left; it changes the outer shading. -/
def closeOneLeft : AnnularTLTangle (.marked 1) (.empty true) where
  left := 1
  right := 0
  above := [(0, true)]
  below := [(0, false)]
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- One closed curve around the hole, which joins the two empty boundaries. -/
def aroundHole (s : Bool) : AnnularTLTangle (.empty s) (.empty !s) where
  left := 1
  right := 1
  above := [(0, true)]
  below := [(0, false)]
  above_valid := by cases s <;> decide
  below_valid := by cases s <;> decide
  shade_left := by cases s <;> rfl

/-- A curve around the hole is no contractible circle: none can be removed from two curves around
the hole. -/
theorem not_isCircleRemoval_aroundHole
    (T : AnnularTLTangle (.empty false) (.empty false)) :
    ¬ ((aroundHole true).comp (aroundHole false)).IsCircleRemoval T := by
  rintro ⟨u, v, p, hT, -⟩
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, u⟩⟩⟩⟩ <;>
    simp [AnnularTLTangle.word, AnnularTLTangle.comp, aroundHole, plainShift, plainWord,
      plainSlice, Slice.cap, Slice.cup] at hT
  all_goals
    have h := congrArg List.length hT.2.2.2.2
    simp at h
    omega

/-- A curve around the hole changes the shading: with one string on the left there is no tangle
between empty boundaries of the same shading. -/
theorem not_exists_left_one (s : Bool) :
    ¬ ∃ T : AnnularTLTangle (.empty s) (.empty s), T.left = 1 := by
  rintro ⟨T, hT⟩
  have h := T.shade_left
  rw [hT] at h
  cases s <;> cases h

/-- Nothing can be put in with the shading of the hole reversed: the radial strings of `[1]` have
an unshaded region on their left, so `[1]` has no tangle to itself with one string on the left. -/
theorem not_exists_marked_left_one :
    ¬ ∃ T : AnnularTLTangle (.marked 1) (.marked 1), T.left = 1 := by
  rintro ⟨T, hT⟩
  have h := T.shade_left
  rw [hT] at h
  cases h

/-- The cups and caps above the hole fit under the points of the outer boundary: below two points
there is no place for a pair of strings beyond the second one. -/
theorem not_exists_cap_beyond_above :
    ¬ ∃ T : AnnularTLTangle (.marked 1) (.marked 1), T.above = [(5, true), (5, false)] := by
  rintro ⟨T, hT⟩
  have h := T.above_valid
  rw [hT] at h
  exact absurd h.1 (by decide)

/-- The cups and caps below the hole fit under the row of the hole and the strings beside it: a
cup joins two strings that are there. -/
theorem not_exists_cup_beyond_below :
    ¬ ∃ T : AnnularTLTangle (.marked 1) (.marked 1),
      T.left = 0 ∧ T.right = 0 ∧ T.below = [(4, false)] := by
  rintro ⟨T, hl, hr, hT⟩
  have h := T.below_valid
  rw [hT, hl, hr] at h
  exact absurd h.1 (by decide)

/-- End points are matched: without strings beside the hole and without cups and caps, a tangle
joins boundaries with the same number of marked points only. -/
theorem weight_eq_of_trivial {a b : ShadedObj} (T : AnnularTLTangle a b) (hl : T.left = 0)
    (hr : T.right = 0) (ha : T.above = []) : a.weight = b.weight := by
  have h := T.above_valid
  rw [ha, hl, hr] at h
  change b.weight = 0 + a.weight + 0 at h
  omega

/-- Between boundaries with marked points an even number of strings passes the hole on its left,
so that both distinguished intervals are unshaded: an annulus whose hole has a single string on
the left, as in the warning figure of the definition, is no tangle from `[2]` to `[1]`, while one
with the hole at the far left is. -/
theorem left_even_of_marked :
    (∀ (j k : ℕ+) (T : AnnularTLTangle (.marked j) (.marked k)), T.left % 2 = 0) ∧
      (¬ ∃ T : AnnularTLTangle (.marked 2) (.marked 1), T.left = 1) ∧
      ∃ T : AnnularTLTangle (.marked 2) (.marked 1), T.left = 0 ∧ T.right = 1 := by
  have key : ∀ (j k : ℕ+) (T : AnnularTLTangle (.marked j) (.marked k)), T.left % 2 = 0 := by
    intro j k T
    have h : shade false T.left = false := T.shade_left
    have aux : ∀ n, shade false n = decide (n % 2 = 1) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show (!shade false n) = _
        rw [ih]
        rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [Nat.add_mod, e]
    rw [aux, decide_eq_false_iff_not] at h
    omega
  refine ⟨key, fun ⟨T, hT⟩ => ?_,
    ⟨{ left := 0, right := 1, above := [(1, true)], below := [(1, false)],
       above_valid := by decide, below_valid := by decide, shade_left := rfl }, rfl, rfl⟩⟩
  have := key 2 1 T
  omega

/-- The tangle from `[1]` to `[3]` with a cup above the hole on the left and a cap below it on the
right. -/
def cupAboveCapBelow : AnnularTLTangle (.marked 1) (.marked 3) where
  left := 0
  right := 0
  above := [(0, false)]
  below := [(1, true)]
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- With a straight string put into the hole, the first two end points on the top edge are joined
by a string, so are the last two on the bottom edge, and the third on top goes to the first below:
the picture is not turned upside down. -/
theorem eval_insert_cupAboveCapBelow :
    Tensor.eval (L := fun _ => Empty) (K := ℚ) (I := Bool) (fun _ l => l.elim)
      (cupAboveCapBelow.insert (1 : TangleB (fun _ => Empty) false 1 1))
      ![false, false, true] ![true, false, false] = 1 := by
  change toMat 3 3 (wordOp (fun _ l => l.elim)
    [((0 : ℕ), Sum.inl false), ((1 : ℕ), Sum.inl true)]) _ _ = _
  simp only [toMat, wordOp_cons, wordOp_nil, LinearMap.comp_id, LinearMap.comp_apply]
  rw [show List.ofFn ![true, false, false] = [true] ++ [false, false] ++ ([] : List Bool) by simp,
    sliceOp_cap_wd (i := 1) _ rfl false false [], if_pos rfl,
    show ([true] ++ [] : List Bool) = [] ++ [true] from rfl,
    sliceOp_cup_wd (i := 0) _ rfl [true]]
  simp [cf_add, cf_wd]

/-- Closing the last string and then the string that is left closes the whole tangle. -/
theorem insert_comp_closeOneRight_closeTwo (X : TangleB L false 2 2) :
    (closeOneRight.comp closeTwo).insert X = X.closure 2 := by
  obtain ⟨w, hw⟩ := X
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show [Slice.cap 0, Slice.cap 1] ++ w.map (Slice.shift 0) ++ [Slice.cup 1, Slice.cup 0] =
    Slice.cap 0 :: ((Slice.cap 1 :: (w ++ [Slice.cup 1])) ++ [Slice.cup 0])
  rw [map_shift_zero]
  simp

/-- The adjoint of the right closure of the last string inserts a tangle beside a straight
string: it is adding a string on the right. -/
theorem insert_adjoint_closeTwo (X : TangleB L false 1 1) :
    (closeTwo.adjoint.insert X : TangleB L false 2 2) = X.addStrand := by
  obtain ⟨w, hw⟩ := X
  have e : w.map (Slice.shift 0) = w := map_shift_zero w
  exact (FurtherTheory.ofWord_snake_snake (w := w.map (Slice.shift 0)) ⟨1, Or.inr rfl⟩
    ⟨1, Or.inl rfl⟩ _ (e.symm ▸ hw.add_right 1)).trans (TangleB.ofWord_congr e _ _)

/-- The adjoint of closing the string of `[1]` around the right puts a closed network on the left
of a string. -/
theorem insert_adjoint_closeOneRight (X : TangleB L false 0 0) :
    (closeOneRight.adjoint.insert X : TangleB L false 1 1) = X.addStrand := by
  obtain ⟨w, hw⟩ := X
  have e : w.map (Slice.shift 0) = w := map_shift_zero w
  exact (FurtherTheory.ofWord_snake_snake (w := w.map (Slice.shift 0)) ⟨0, Or.inr rfl⟩
    ⟨0, Or.inl rfl⟩ _ (e.symm ▸ hw.add_right 1)).trans (TangleB.ofWord_congr e _ _)

/-- The adjoint of closing the string of `[1]` around the left puts a closed network behind a
string. -/
theorem insert_adjoint_closeOneLeft (X : TangleB L true 0 0) :
    (closeOneLeft.adjoint.insert X : TangleB L false 1 1) = X.addStrandLeft := by
  obtain ⟨w, hw⟩ := X
  exact FurtherTheory.ofWord_snake_snake ⟨0, Or.inl rfl⟩ ⟨0, Or.inr rfl⟩ _ (hw.shift_left 1)

/-- The tangle from `[1]` to `[2]` with one string beside the hole, on its right. -/
def besideOne : AnnularTLTangle (.marked 1) (.marked 2) where
  left := 0
  right := 1
  above := []
  below := []
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- The adjoint of adding a string on the right closes the last string around the right. -/
theorem insert_adjoint_besideOne (X : TangleB L false 2 2) :
    besideOne.adjoint.insert X = X.closeRight := by
  obtain ⟨w, hw⟩ := X
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show [Slice.cap 1] ++ w.map (Slice.shift 0) ++ [Slice.cup 1] = Slice.cap 1 :: (w ++ [Slice.cup 1])
  rw [map_shift_zero]
  rfl

/-- The tangle from `[1]` to `[3]` with two strings beside the hole, on its right. -/
def besideTwo : AnnularTLTangle (.marked 1) (.marked 3) where
  left := 0
  right := 2
  above := []
  below := []
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- The adjoint of adding two strings on the right closes the last string and then the one before
it, around that: the closing strings are nested. -/
theorem insert_adjoint_besideTwo (X : TangleB L false 3 3) :
    besideTwo.adjoint.insert X = X.closeRight.closeRight := by
  obtain ⟨w, hw⟩ := X
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show [Slice.cap 1, Slice.cap 2] ++ w.map (Slice.shift 0) ++ [Slice.cup 2, Slice.cup 1] =
    Slice.cap 1 :: ((Slice.cap 2 :: (w ++ [Slice.cup 2])) ++ [Slice.cup 1])
  rw [map_shift_zero]
  simp

/-- A cup above the hole and a cap below it become, turned inside out, the cap and the cup that
close them: the adjoint glued around the tangle is the radial tangle and two circles. -/
theorem isCircleRemoval_adjoint_comp_cupAboveCapBelow :
    ∃ U, (cupAboveCapBelow.adjoint.comp cupAboveCapBelow).IsCircleRemoval U ∧
      U.IsCircleRemoval (AnnularTLTangle.id (.marked 1)) :=
  ⟨{ left := 0, right := 0, above := [], below := [(1, true), (1, false)],
     above_valid := by decide, below_valid := by decide, shade_left := rfl },
    ⟨[], [((0 : ℕ), Sum.inr ⟨1, none⟩), Slice.cap 1, Slice.cup 1], 0, rfl, rfl⟩,
    ⟨[((0 : ℕ), Sum.inr ⟨1, none⟩)], [], 1, rfl, rfl⟩⟩

/-- The radial tangle is its own adjoint. -/
theorem adjoint_id (a : ShadedObj) : (AnnularTLTangle.id a).adjoint = AnnularTLTangle.id a :=
  rfl

/-- Turning an annular tangle inside out twice gives it back. -/
theorem isIsotopic_adjoint_adjoint {a b : ShadedObj} (T : AnnularTLTangle a b) :
    T.adjoint.adjoint.IsIsotopic T :=
  FurtherTheory.isIsotopic_adjoint_adjoint T

/-- Turning two glued annuli inside out exchanges them: `(S T)* = T* S*`. -/
theorem isIsotopic_adjoint_comp {a b c : ShadedObj} (S : AnnularTLTangle b c)
    (T : AnnularTLTangle a b) : (S.comp T).adjoint.IsIsotopic (T.adjoint.comp S.adjoint) :=
  FurtherTheory.isIsotopic_adjoint_comp S T

/-- A string can pass the hole on its left when the shading next to the hole changes. -/
theorem exists_left_one (s : Bool) : ∃ T : AnnularTLTangle (.empty s) (.empty !s), T.left = 1 :=
  ⟨aroundHole s, rfl⟩

/-- The radial tangle is neutral for gluing on either side. -/
theorem id_comp {a b : ShadedObj} (T : AnnularTLTangle a b) :
    (AnnularTLTangle.id b).comp T = T ∧ T.comp (AnnularTLTangle.id a) = T := by
  obtain ⟨l, r, u, d, hu, hd, hs⟩ := T
  simp [AnnularTLTangle.comp, AnnularTLTangle.id, plainShift]

/-- Gluing is associative. -/
theorem comp_assoc {a b c d : ShadedObj} (U : AnnularTLTangle c d) (S : AnnularTLTangle b c)
    (T : AnnularTLTangle a b) : (U.comp S).comp T = U.comp (S.comp T) := by
  simp [AnnularTLTangle.comp, plainShift, Function.comp_def, Nat.add_assoc, List.append_assoc]

/-- The list of slices of a tangle has exactly one hole, of the size of the inner boundary. -/
theorem holes_word {a b : ShadedObj} (T : AnnularTLTangle a b) : holes T.word = [a.weight] := by
  have h : ∀ w : List (ℕ × Bool),
      holes (plainWord w : List (Slice (Holed fun _ => Empty))) = [] := by
    intro w
    induction w with
    | nil => rfl
    | cons g w ih =>
      show holes (plainSlice g :: plainWord w) = []
      rw [holes_cons, ih]
      rfl
  unfold AnnularTLTangle.word
  rw [holes_append, holes_cons, h, h]
  rfl

/-! ### The full turn of the hole -/

section Turn

/-- The weight of a colour. -/
private def colourWeight (c : Bool) : ℚ := if c then 2 else 1

/-- The weight of a colour on a pair of strings with `i` strings on its left. -/
private def pairWeight (i : ℕ) (c : Bool) : ℚ :=
  if i % 2 = 0 then colourWeight c else (colourWeight c)⁻¹

private theorem colourWeight_ne_zero (c : Bool) : colourWeight c ≠ 0 := by
  cases c <;> norm_num [colourWeight]

private theorem pairWeight_mul_succ (i : ℕ) (c : Bool) :
    pairWeight i c * pairWeight (i + 1) c = 1 ∧ pairWeight (i + 1) c * pairWeight i c = 1 := by
  have h := colourWeight_ne_zero c
  unfold pairWeight
  rcases Nat.mod_two_eq_zero_or_one i with e | e <;>
    simp [e, Nat.add_mod, h]

/-- A weighted contraction of two letters. -/
private noncomputable def weightedCap (r : Bool → ℚ) : W ℚ Bool →ₗ[ℚ] W ℚ Bool :=
  (MonoidAlgebra.basis (FreeMonoid Bool) ℚ).constr ℚ fun v =>
    r (v.toList.headD false) • capOp (wd v.toList)

private theorem weightedCap_wd_pair (r : Bool → ℚ) (c d : Bool) :
    weightedCap r (wd [c, d]) = if c = d then r c • 1 else 0 := by
  have : (wd [c, d] : W ℚ Bool) =
      MonoidAlgebra.basis (FreeMonoid Bool) ℚ (FreeMonoid.ofList [c, d]) := by
    simp [wd]
  rw [weightedCap, this, Module.Basis.constr_basis]
  show r c • capOp (wd [c, d]) = _
  rw [capOp_wd_pair]
  split_ifs <;> simp

/-- A weighted insertion of a pair of equal letters. -/
private noncomputable def weightedCup (r : Bool → ℚ) : W ℚ Bool →ₗ[ℚ] W ℚ Bool :=
  LinearMap.mulRight ℚ (∑ c : Bool, r c • wd [c, c])

/-- The operator of a kind of slice: weighted cups and caps, and the matrix whose entries are all
one at the hole. -/
private noncomputable def turnKind (i : ℕ) :
    Bool ⊕ Sigma (Holed fun _ => Empty) → (W ℚ Bool →ₗ[ℚ] W ℚ Bool)
  | Sum.inl false => weightedCup (pairWeight i)
  | Sum.inl true => weightedCap (pairWeight i)
  | Sum.inr x => matOp (fun _ _ => 1 : Matrix (Fin x.1 → Bool) (Fin x.1 → Bool) ℚ)

private theorem mapsDeg_turnKind (i : ℕ) (t : Bool ⊕ Sigma (Holed fun _ => Empty)) :
    MapsDeg (turnKind i t) (WordCalc.kindBot t) (WordCalc.kindTop t) := by
  rcases t with (_ | _) | x
  · intro w hw
    obtain rfl : w = [] := List.length_eq_zero_iff.mp hw
    show LinearMap.mulRight ℚ _ (wd []) ∈ _
    rw [wd_nil, LinearMap.mulRight_apply, one_mul]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (wd_mem_Deg' rfl)
  · intro w hw
    match w, hw with
    | [c, d], _ =>
      show weightedCap _ (wd [c, d]) ∈ _
      rw [weightedCap_wd_pair]
      split_ifs
      · exact Submodule.smul_mem _ _ one_mem_Deg
      · exact zero_mem _
  · exact mapsDeg_matOp _

/-- The operator of a list of slices with weighted pairs: an invariant of isotopy that sees the
turning of the strings. -/
private noncomputable def turnOp :
    List (Slice (Holed fun _ => Empty)) → (W ℚ Bool →ₗ[ℚ] W ℚ Bool)
  | [] => LinearMap.id
  | g :: w => locAt g.1 (WordCalc.kindBot g.2) (turnKind g.1 g.2) ∘ₗ turnOp w

private theorem turnOp_append (u v : List (Slice (Holed fun _ => Empty))) :
    turnOp (u ++ v) = turnOp u ∘ₗ turnOp v := by
  induction u with
  | nil => simp [turnOp]
  | cons g u ih => simp [turnOp, ih, LinearMap.comp_assoc]

private theorem mapsDeg_turnOp {s : Bool} {a b : ℕ} {w : List (Slice (Holed fun _ => Empty))}
    (h : Valid s a w b) : MapsDeg (turnOp w) b a := by
  induction w generalizing a with
  | nil => cases h; exact MapsDeg.id _
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have hb := ih hw
    have hle := hg.pos_add_top_le
    have e1 : g.pos + g.top = g.1 + WordCalc.kindTop g.2 ∧ g.bot = WordCalc.kindBot g.2 ∧
        g.top = WordCalc.kindTop g.2 := by
      rcases g with ⟨i, (_ | _) | x⟩ <;> exact ⟨rfl, rfl, rfl⟩
    refine MapsDeg.comp (m' := a - g.top + g.bot) (fun v hv => ?_) hb
    have := (mapsDeg_turnKind g.1 g.2).locAt g.1 (a - g.top - g.1) v (by omega)
    rwa [show g.1 + WordCalc.kindTop g.2 + (a - g.top - g.1) = a by omega] at this

private theorem turnOp_snake {i e : ℕ} (he : i + 1 ≤ e) {x : W ℚ Bool} (hx : x ∈ Deg ℚ Bool e) :
    turnOp [Slice.cap i, Slice.cup (i + 1)] x = x ∧
      turnOp [Slice.cap (i + 1), Slice.cup i] x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨u, v, t, hu, hv, rfl⟩ := exists_split i 1 w (by omega)
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hv
    refine ⟨?_, ?_⟩
    · show locAt i 2 (weightedCap (pairWeight i))
        (locAt (i + 1) 0 (weightedCup (pairWeight (i + 1))) (wd (u ++ [c] ++ t))) = _
      have e1 : (wd (u ++ [c] ++ t) : W ℚ Bool) = wd (u ++ [c]) * wd [] * wd t := by
        rw [wd_nil, mul_one, wd_append]
      conv_lhs => rw [e1, locAt_wd_mul (i + 1) 0 _ (u ++ [c]) [] t (by simp [hu]) rfl, weightedCup,
        LinearMap.mulRight_apply, wd_nil, one_mul, Finset.mul_sum, Finset.sum_mul, map_sum]
      have e2 : ∀ d, locAt i 2 (weightedCap (pairWeight i))
          (wd (u ++ [c]) * pairWeight (i + 1) d • wd [d, d] * wd t) =
          if c = d then wd (u ++ [c] ++ t) else 0 := by
        intro d
        rw [mul_smul_comm, smul_mul_assoc, map_smul, ← wd_append, ← wd_append,
          show u ++ [c] ++ [d, d] ++ t = u ++ [c, d] ++ (d :: t) by simp, wd_append, wd_append,
          locAt_wd_mul i 2 _ u _ _ hu rfl, weightedCap_wd_pair]
        by_cases h : c = d
        · subst h
          rw [if_pos rfl, if_pos rfl, mul_smul_comm, smul_mul_assoc, smul_smul, mul_one,
            (pairWeight_mul_succ i c).2, one_smul, ← wd_append]
          simp
        · rw [if_neg h, if_neg h, mul_zero, zero_mul, smul_zero]
      rw [Finset.sum_congr rfl fun d _ => e2 d, Finset.sum_ite_eq, if_pos (Finset.mem_univ c)]
    · show locAt (i + 1) 2 (weightedCap (pairWeight (i + 1)))
        (locAt i 0 (weightedCup (pairWeight i)) (wd (u ++ [c] ++ t))) = _
      have e1 : (wd (u ++ [c] ++ t) : W ℚ Bool) = wd u * wd [] * wd ([c] ++ t) := by
        rw [wd_nil, mul_one, ← wd_append, List.append_assoc]
      conv_lhs => rw [e1, locAt_wd_mul i 0 _ u [] ([c] ++ t) hu rfl, weightedCup,
        LinearMap.mulRight_apply, wd_nil, one_mul, Finset.mul_sum, Finset.sum_mul, map_sum]
      have e2 : ∀ d, locAt (i + 1) 2 (weightedCap (pairWeight (i + 1)))
          (wd u * pairWeight i d • wd [d, d] * wd ([c] ++ t)) =
          if c = d then wd (u ++ [c] ++ t) else 0 := by
        intro d
        rw [mul_smul_comm, smul_mul_assoc, map_smul, ← wd_append, ← wd_append,
          show u ++ [d, d] ++ ([c] ++ t) = (u ++ [d]) ++ [d, c] ++ t by simp, wd_append, wd_append,
          locAt_wd_mul (i + 1) 2 _ (u ++ [d]) _ _ (by simp [hu]) rfl, weightedCap_wd_pair]
        by_cases h : c = d
        · subst h
          rw [if_pos rfl, if_pos rfl, mul_smul_comm, smul_mul_assoc, smul_smul, mul_one,
            (pairWeight_mul_succ i c).1, one_smul, ← wd_append]
        · rw [if_neg (Ne.symm h), if_neg h, mul_zero, zero_mul, smul_zero]
      rw [Finset.sum_congr rfl fun d _ => e2 d, Finset.sum_ite_eq, if_pos (Finset.mem_univ c)]
  | zero => simp
  | add y z _ _ hy hz => exact ⟨by rw [map_add, hy.1, hz.1], by rw [map_add, hy.2, hz.2]⟩
  | smul r y _ hy => exact ⟨by rw [map_smul, hy.1], by rw [map_smul, hy.2]⟩

private theorem turnKind_parity {i j : ℕ} (t : Bool ⊕ Sigma (Holed fun _ => Empty))
    (h : i % 2 = j % 2) : turnKind i t = turnKind j t := by
  have e : pairWeight i = pairWeight j := funext fun c => by simp [pairWeight, h]
  rcases t with (_ | _) | x <;> simp [turnKind, e]

private theorem turnOp_exchange {l l' : List (Slice (Holed fun _ => Empty))} (h : Exchange l l') :
    turnOp l = turnOp l' := by
  obtain ⟨g, t, d, rfl, rfl⟩ := h
  have e : turnKind (g.1 + WordCalc.kindBot g.2 + d) t =
      turnKind (g.1 + WordCalc.kindTop g.2 + d) t := by
    refine turnKind_parity t ?_
    rcases g with ⟨i, (_ | _) | x⟩ <;> simp [WordCalc.kindBot, WordCalc.kindTop] <;> omega
  have h1 : g.pos + g.bot = g.1 + WordCalc.kindBot g.2 := by rcases g with ⟨i, (_ | _) | x⟩ <;> rfl
  have h2 : g.pos + g.top = g.1 + WordCalc.kindTop g.2 := by rcases g with ⟨i, (_ | _) | x⟩ <;> rfl
  simp only [turnOp, LinearMap.comp_id, h1, h2, e]
  exact locAt_interchange (mapsDeg_turnKind g.1 g.2) _ _ g.1 d

/-- The slices of a tangle fit one below the other when the left edge of the hole is unshaded. -/
theorem valid_word {a b : ShadedObj} (T : AnnularTLTangle a b) :
    Valid (L := Holed fun _ => Empty) (shade false T.left) b.weight T.word b.weight := by
  refine (T.above_valid.valid _).append ⟨⟨Nat.le_add_right _ _, shade_shade _ _⟩, ?_⟩
  have e : T.left + a.weight + T.right - a.weight + a.weight = T.left + a.weight + T.right := by
    omega
  show Valid _ (T.left + a.weight + T.right - a.weight + a.weight) _ _
  rw [e]
  exact T.below_valid.valid _

private theorem turnOp_word_of_move {a b : ShadedObj} {T T' : AnnularTLTangle a b}
    (h : T.IsIsotopyMove T') {x : W ℚ Bool} (hx : x ∈ Deg ℚ Bool b.weight) :
    turnOp T.word x = turnOp T'.word x := by
  obtain ⟨u, v, l, l', hw, hw', hl⟩ := h
  rw [hw, hw']
  simp only [turnOp_append, LinearMap.comp_apply]
  rcases hl with ⟨hl, rfl⟩ | hl | ⟨i, k, y, hy, -⟩
  · have hv := valid_word T
    rw [hw] at hv
    obtain ⟨d, h1, hv'⟩ := hv.of_append
    obtain ⟨c, -, hl'⟩ := h1.of_append
    obtain ⟨i, rfl | rfl⟩ := hl
    · have hd : i + 1 ≤ d := by
        obtain ⟨h2, h3, h4⟩ := hl'
        simp only [Slice.cap, Slice.cup, Slice.top, Slice.bot, Slice.Fits] at h2 h3 h4
        change _ = d at h4
        omega
      rw [(turnOp_snake hd ((mapsDeg_turnOp hv').map_mem hx)).1]; rfl
    · have hd : i + 1 ≤ d := by
        obtain ⟨h2, h3, h4⟩ := hl'
        simp only [Slice.cap, Slice.cup, Slice.top, Slice.bot, Slice.Fits] at h2 h3 h4
        change _ = d at h4
        omega
      rw [(turnOp_snake hd ((mapsDeg_turnOp hv').map_mem hx)).2]; rfl
  · rw [turnOp_exchange hl]
  · exact (Empty.elim (Option.get _ hy))

/-- The radial tangle of `[1]` with the hole turned once around. -/
def fullTurn : AnnularTLTangle (.marked 1) (.marked 1) where
  left := 2
  right := 2
  above := [(0, true), (1, true)]
  below := [(2, false), (1, false)]
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- A full turn of the hole is not isotopic to the radial tangle. -/
theorem not_isIsotopic_fullTurn :
    ¬ fullTurn.IsIsotopic (AnnularTLTangle.id (.marked 1)) := by
  intro h
  have key : ∀ T T' : AnnularTLTangle (.marked 1) (.marked 1), T.IsIsotopic T' →
      ∀ x ∈ Deg ℚ Bool 1, turnOp T.word x = turnOp T'.word x := by
    intro T T' hT
    induction hT with
    | rel X Y h => exact fun x hx => turnOp_word_of_move h hx
    | refl => exact fun _ _ => rfl
    | symm _ _ _ ih => exact fun x hx => (ih x hx).symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact fun x hx => (ih₁ x hx).trans (ih₂ x hx)
  have hM : ∀ c : Bool,
      matOp (fun _ _ => 1 : Matrix (Fin (ShadedObj.marked 1).weight → Bool)
        (Fin (ShadedObj.marked 1).weight → Bool) ℚ) (wd [c]) = wd [false] + wd [true] := by
    intro c
    refine (matOp_wd_ofFn (K := ℚ) (fun _ _ => 1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℚ)
      fun _ => c).trans ?_
    simp [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, add_comm]
  have e := congrArg (cf [true]) (key _ _ h (wd [false]) (wd_mem_Deg' rfl))
  simp [show (ShadedObj.marked 1).weight = 1 from rfl, fullTurn, AnnularTLTangle.id,
    AnnularTLTangle.word, plainWord, plainSlice, turnOp,
    turnKind, WordCalc.kindBot, locAt_wd, weightedCup, weightedCap_wd_pair, pairWeight,
    colourWeight, hM, ← wd_append, ← wd_nil, cf_wd, cf_add, cf_smul, mul_add, add_mul] at e
  norm_num at e

end Turn


/-! ### The link with annular tangles and the maps -/

section Presentation

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- Between boundaries with unshaded distinguished intervals an annular Temperley–Lieb tangle is
an annular tangle without labelled boxes, acting by filling the hole. -/
theorem exists_act_eq_insert {j k : ℕ+} (T : AnnularTLTangle (.marked j) (.marked k)) :
    ∃ A : AnnularTangle L j k, ∀ X : TangleB L false j j, A.act X = T.insert X := by
  have hl : shade false T.left = false := T.shade_left
  let wd : List (Slice (Holed L)) :=
    (plainWord T.above : List (Slice L)).map Slice.unholed ++
      (T.left, Sum.inr ⟨(j : ℕ), none⟩) :: (plainWord T.below : List (Slice L)).map Slice.unholed
  have hA : Valid false (k : ℕ) wd k ∧ holes wd = [(j : ℕ)] := by
    constructor
    · refine ((T.above_valid.valid false).map_unholed).append ⟨⟨?_, hl⟩, ?_⟩
      · show T.left + (j : ℕ) ≤ T.left + (j : ℕ) + T.right
        omega
      · have e : T.left + (j : ℕ) + T.right - (j : ℕ) + (j : ℕ) = T.left + (j : ℕ) + T.right := by
          omega
        show Valid false (T.left + (j : ℕ) + T.right - (j : ℕ) + (j : ℕ)) _ k
        rw [e]
        exact (T.below_valid.valid false).map_unholed
    · show holes (_ ++ _ :: _) = _
      rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
      rfl
  refine ⟨AnnularTangle.ofWord wd hA, fun X => ?_⟩
  obtain ⟨w, hw⟩ := X
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show fill w (_ ++ _ :: _) = _
  rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed]
  exact (List.append_assoc _ _ _).symm

/-- Between boundaries with marked points the map of a tangle is given by any presenting
combination. -/
theorem annularMap_toFun (Φ : Presentation K L P incl) {j k : ℕ+}
    (T : AnnularTLTangle (.marked j) (.marked k))
    (y : MonoidAlgebra K (TangleB L false j j)) :
    ((Φ.annularMap T ⟨Φ.toFun j y, Φ.levelMap_mem (.marked j) y⟩ :
        Φ.levelSpace (.marked k)) : P (levelIndex (.marked k))) =
      Φ.toFun k (MonoidAlgebra.mapDomain T.insert y) := by
  obtain ⟨A, hA⟩ := exists_act_eq_insert (L := L) T
  let y' : MonoidAlgebra K (TangleB L false j j) :=
    Φ.levelLift (a := .marked j) ⟨Φ.toFun j y, Φ.levelMap_mem (.marked j) y⟩
  have hy' : Φ.toFun j y' = Φ.toFun j y := Φ.levelMap_levelLift (a := .marked j) _
  have h0 := Φ.annular j k A (y' - y) (by rw [map_sub, hy', sub_self])
  have e : MonoidAlgebra.mapDomain A.act (y' - y) + MonoidAlgebra.mapDomain A.act y =
      MonoidAlgebra.mapDomain A.act y' := by
    rw [← MonoidAlgebra.mapDomain_add, sub_add_cancel]
  show Φ.toFun k (MonoidAlgebra.mapDomain T.insert y') = _
  rw [← show A.act = T.insert from funext hA]
  refine (congrArg (Φ.toFun k) e.symm).trans ?_
  rw [map_add, h0, zero_add]
  rfl

/-- The map of a tangle on the element that one tangle presents. -/
theorem annularMap_of (Φ : Presentation K L P incl) {j k : ℕ+}
    (T : AnnularTLTangle (.marked j) (.marked k)) (X : TangleB L false j j) (x : P j)
    (hX : Φ.toFun j (MonoidAlgebra.of K _ X) = x) (hx : x ∈ Φ.levelSpace (.marked j)) :
    (Φ.annularMap T ⟨x, hx⟩).1 = Φ.toFun k (MonoidAlgebra.of K _ (T.insert X)) := by
  subst hX
  have h := annularMap_toFun Φ T (MonoidAlgebra.of K _ X)
  have e : MonoidAlgebra.mapDomain T.insert (MonoidAlgebra.of K (TangleB L false j j) X) =
      MonoidAlgebra.of K (TangleB L false k k) (T.insert X) :=
    MonoidAlgebra.mapDomain_single
  exact h.trans (congrArg (Φ.toFun k) e)

/-- The radial tangle acts as the identity. -/
theorem annularMap_id (Φ : Presentation K L P incl) (a : ShadedObj) (x : Φ.levelSpace a) :
    Φ.annularMap (AnnularTLTangle.id a) x = x := by
  refine Subtype.ext ?_
  show Φ.levelMap a (MonoidAlgebra.mapDomain (AnnularTLTangle.id a).insert (Φ.levelLift x)) = _
  rw [show ((AnnularTLTangle.id a).insert : TangleB L _ _ _ → _) = id from funext (insert_id a)]
  rw [show MonoidAlgebra.mapDomain id (Φ.levelLift x) = Φ.levelLift x from by ext; simp]
  exact Φ.levelMap_levelLift x

/-- The space of a boundary with marked points is the whole level. -/
theorem levelSpace_marked (Φ : Presentation K L P incl) (k : ℕ+) :
    Φ.levelSpace (.marked k) = ⊤ :=
  LinearMap.range_eq_top.2 (Φ.surjective k)

/-- The space of the empty boundary with unshaded region is the level zero. -/
theorem levelSpace_empty_false (Φ : Presentation K L P incl) :
    Φ.levelSpace (.empty false) = ⊤ :=
  LinearMap.range_eq_top.2 (Φ.surjective 0)

/-- The space of `[k]` is the algebra `P₀,ₖ` of tangles with no string required to be
straight. -/
theorem mem_levelSpace_marked_iff_straight (Φ : Presentation K L P incl) (k : ℕ+) (x : P k) :
    x ∈ Φ.levelSpace (.marked k) ↔ x ∈ Φ.straight 0 k := by
  refine ⟨fun _ => ?_, fun _ => Φ.surjective k x⟩
  suffices h : ∀ y, Φ.toFun k y ∈ Φ.straight 0 k by
    obtain ⟨y, hy⟩ := Φ.surjective k x
    exact hy ▸ h y
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of X =>
    obtain ⟨⟨w, h⟩⟩ := X
    exact Algebra.subset_adjoin ⟨w, h, fun p hp => absurd hp (Nat.not_lt_zero p), rfl⟩
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a ha => rw [map_smul]; exact Subalgebra.smul_mem _ ha c

/-- Presenting takes the tangle without boxes, caps or cups to the unit at every boundary, with
no factor for the string in front of a shaded empty boundary. -/
theorem levelMap_one (Φ : Presentation K L P incl) (a : ShadedObj) :
    Φ.levelMap a 1 = (1 : P (levelIndex a)) := by
  rcases a with (_ | _) | k
  · exact map_one (Φ.toFun 0)
  · show Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft
      (MonoidAlgebra.single (1 : TangleB L true 0 0) 1)) = 1
    rw [MonoidAlgebra.mapDomain_single]
    exact map_one (Φ.toFun 1)
  · exact map_one (Φ.toFun k)

/-- The unit of level one lies in the space of the empty boundary with shaded region. -/
theorem one_mem_levelSpace_empty_true (Φ : Presentation K L P incl) :
    (1 : P 1) ∈ Φ.levelSpace (.empty true) := by
  refine ⟨MonoidAlgebra.of K _ 1, ?_⟩
  show Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft
    (MonoidAlgebra.single (1 : TangleB L true 0 0) 1)) = 1
  rw [MonoidAlgebra.mapDomain_single]
  exact map_one (Φ.toFun 1)

end Presentation

section Planar

variable {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- In every presentation over a field, planar or not, `P₀⁻` lies in the
straight subspace `P₁,₁` of level one. -/
theorem levelSpace_empty_true_le_straight (Φ : Presentation K L P incl) (x : P 1)
    (hx : x ∈ Φ.levelSpace (.empty true)) : x ∈ Φ.straight 1 1 := by
  obtain ⟨y, hy⟩ : ∃ y, Φ.levelMap (.empty true) y = x := hx
  rw [← hy]
  exact toFun_addStrandLeft_mem_straight Φ y

/-- In a planar algebra the space of the empty boundary with shaded region is the one-dimensional
space of tangles on one straight string. -/
theorem mem_levelSpace_empty_true_iff {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (x : P 1) :
    x ∈ Φ.levelSpace (.empty true) ↔ x ∈ Φ.straight 1 1 := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y, Φ.levelMap (.empty true) y = x := hx
    have h := toFun_addStrandLeft_mem_straight Φ y
    rw [← hy]
    exact h
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (IsPlanar.straight_one_one hΦ ▸ hx)
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Φ.levelSpace (.empty true)).smul_mem c (one_mem_levelSpace_empty_true Φ)

/-- In every presentation the algebra `P₁,₁` of one straight string is the product of the closed
networks left of the string, which are the image of `P 0`, and the space of the empty boundary
with shaded region, whose networks lie right of it. -/
theorem straight_one_one_eq_mul (Φ : Presentation K L P incl) :
    Subalgebra.toSubmodule (Φ.straight 1 1) =
      @id (Submodule K (P 1)) (LinearMap.range (incl 0).toLinearMap) *
        @id (Submodule K (P 1)) (Φ.levelSpace (.empty true)) := by
  refine le_antisymm ?_ (Submodule.mul_le.2 fun a ha b hb =>
    Subalgebra.mul_mem _ ?_ (levelSpace_empty_true_le_straight Φ b hb))
  · rw [straight_toSubmodule, Submodule.span_le]
    rintro y ⟨w, h, hstr, rfl⟩
    obtain ⟨wL, wR, n, n', hn, hn', hL, hR, iso⟩ :=
      IsotopicB.exists_split w h Nat.zero_lt_one (hstr 0 Nat.zero_lt_one)
    obtain rfl : n = 0 := by omega
    obtain rfl : n' = 0 := by omega
    have hR' : Valid true 0 wR 0 := hR
    have hv := (IsotopicB.valid_iff iso).1 h
    rw [iso.ofWord_eq h hv]
    obtain ⟨X, Y, hX, hY, e⟩ : ∃ X Y : TangleB L false 1 1,
        X = (TangleB.ofWord wL hL).addStrand ∧ Y = (TangleB.ofWord wR hR').addStrandLeft ∧
        TangleB.ofWord (wL ++ wR.map (Slice.shift (0 + 1))) hv = X * Y :=
      ⟨_, _, rfl, rfl, rfl⟩
    rw [e, Φ.toFun_of_mul, hX, hY, Φ.map_addStrand]
    refine Submodule.mul_mem_mul ⟨_, rfl⟩
      ⟨MonoidAlgebra.single (TangleB.ofWord wR hR') 1, ?_⟩
    show Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft
      (MonoidAlgebra.single (TangleB.ofWord wR hR') (1 : K))) = _
    rw [MonoidAlgebra.mapDomain_single]
    rfl
  · obtain ⟨u, rfl⟩ := ha
    obtain ⟨z, rfl⟩ := Φ.surjective 0 u
    show incl 0 (Φ.toFun 0 z) ∈ Φ.straight 1 1
    induction z using MonoidAlgebra.induction_on with
    | of X => rw [← Φ.map_addStrand]; exact toFun_addStrand_mem_straight Φ X
    | add f g hf hg => rw [map_add, map_add]; exact Subalgebra.add_mem _ hf hg
    | smul c f hf => rw [map_smul, map_smul]; exact Subalgebra.smul_mem _ hf c

/-- Where the networks with unshaded outer region are scalars, planar or not, the space of the
empty boundary with shaded region is the whole of `P₁,₁`. -/
theorem straight_one_one_eq_levelSpace (Φ : Presentation K L P incl)
    (h0 : (⊥ : Subalgebra K (P 0)) = ⊤) :
    Subalgebra.toSubmodule (Φ.straight 1 1) = Φ.levelSpace (.empty true) := by
  change _ = @id (Submodule K (P 1)) (Φ.levelSpace (.empty true))
  refine le_antisymm ?_ fun x hx => levelSpace_empty_true_le_straight Φ x hx
  rw [straight_one_one_eq_mul, Submodule.mul_le]
  rintro a ⟨u, rfl⟩ b hb
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (h0 ▸ Algebra.mem_top : u ∈ (⊥ : Subalgebra K (P 0)))
  show incl 0 (algebraMap K (P 0) c) * b ∈ _
  rw [AlgHom.commutes, ← Algebra.smul_def]
  exact Submodule.smul_mem _ c hb

/-- In a planar algebra the space of every boundary is one of the algebras `P_{j,k}` of tangles
with straight strings: `P₀,₀` and `P₁,₁` at the two empty boundaries and `P₀,ₖ` at `[k]`. -/
theorem levelSpace_eq_straight {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (a : ShadedObj) :
    Φ.levelSpace a =
      Subalgebra.toSubmodule (Φ.straight (levelIndex a - a.weight) (levelIndex a)) := by
  rcases a with (_ | _) | k
  · rw [levelSpace_empty_false]
    show (⊤ : Submodule K (P 0)) = Subalgebra.toSubmodule (Φ.straight 0 0)
    rw [straight_zero, Algebra.top_toSubmodule]
  · ext x
    exact mem_levelSpace_empty_true_iff hΦ x
  · ext x
    show x ∈ Φ.levelSpace (.marked k) ↔ x ∈ Φ.straight ((k : ℕ) - k) k
    rw [Nat.sub_self]
    exact mem_levelSpace_marked_iff_straight Φ k x

/-- In a planar algebra every algebra `P_{j,k}` with `j ≤ k` is the image of one of the spaces of
the boundaries under an annular tangle, so nothing of that family is lost by indexing the spaces by
boundaries. -/
theorem straight_eq_range_annularMap {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) {j : ℕ}
    {k : ℕ+} (hjk : j ≤ k) :
    ∃ (a : ShadedObj) (T : AnnularTLTangle a (.marked k)), a.weight ≤ (k : ℕ) - j + 1 ∧
      ∀ y : P k, (∃ x, (Φ.annularMap T x).1 = y) ↔ y ∈ Φ.straight j k :=
  FurtherTheory.exists_annularMap_range_eq_straight hΦ hjk

/-- In a planar algebra the space of each empty boundary is a line, also that with shaded
region, which lies behind a straight string in level one. -/
theorem finrank_levelSpace_empty {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (s : Bool) :
    Module.finrank K (Φ.levelSpace (.empty s)) = 1 :=
  Presentation.IsPlanar.finrank_levelSpace_empty hΦ s

/-- Behind the straight string nothing is lost: two combinations of closed networks with shaded
outer region present the same element exactly when they have the same value, so the space of
`0⁻` is a faithful copy of the space of those networks modulo the partition function. -/
theorem levelMap_empty_true_eq_iff {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (y y' : MonoidAlgebra K (TangleB L (markShade (.empty true)) 0 0)) :
    Φ.levelMap (.empty true) y = Φ.levelMap (.empty true) y' ↔
      Φ.partitionFunction true y = Φ.partitionFunction true y' := by
  have : Nontrivial (P 1) := nontrivial_of_ne _ _ hΦ.2.2.2
  have e : ∀ z : MonoidAlgebra K (TangleB L true 0 0),
      Φ.levelMap (.empty true) z = algebraMap K (P 1) (Φ.partitionFunction true z) :=
    Presentation.IsPlanar.toFun_one hΦ
  exact ⟨fun h => (algebraMap K (P 1)).injective ((e y).symm.trans (h.trans (e y'))),
    fun h => (e y).trans ((congrArg _ h).trans (e y').symm)⟩

end Planar

section Universal

variable {K : Type w} [Field K]

/-- Without the axioms of a planar algebra the space at the empty boundary with shaded region can
exceed the scalars: in the universal presentation the loop behind the straight string is no
multiple of the unit. -/
theorem exists_not_smul_one_levelSpace_empty_true {incl : ∀ k,
      MonoidAlgebra K (TangleB L false k k) →ₐ[K] MonoidAlgebra K (TangleB L false (k + 1) (k + 1))}
    (Φ : Presentation K L (fun k => MonoidAlgebra K (TangleB L false k k)) incl)
    (hΦ : Φ.toFun 1 = AlgHom.id K _) :
    ∃ x ∈ Φ.levelSpace (.empty true), ∀ c : K,
      x ≠ c • (1 : MonoidAlgebra K (TangleB L false 1 1)) := by
  refine ⟨_, Φ.levelMap_mem (.empty true)
    (MonoidAlgebra.single (TangleB.closeRight (1 : TangleB L true 1 1)) 1), fun c h => ?_⟩
  have hne : TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)) ≠
      (1 : TangleB L false 1 1) := by
    intro e
    have hc := congrArg TangleB.charge e
    rw [TangleB.charge_addStrandLeft, TangleB.charge_closeRight, TangleB.charge_one,
      TangleB.charge_one] at hc
    exact absurd hc (by decide)
  change Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft
    (MonoidAlgebra.single (TangleB.closeRight (1 : TangleB L true 1 1)) 1)) = _ at h
  rw [hΦ, MonoidAlgebra.mapDomain_single] at h
  have e := congrArg (fun x : MonoidAlgebra K (TangleB L false 1 1) =>
    x.coeff (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)))) h
  rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single] at e
  simp only [AlgHom.id_apply, MonoidAlgebra.coeff_single] at e
  rw [Finsupp.single_eq_of_ne hne] at e
  exact one_ne_zero (Finsupp.single_eq_same.symm.trans e)

/-- Without the axioms of a planar algebra `P₁,₁` can exceed the space of the empty boundary with
shaded region: with no boxes, in the universal presentation, a loop left of the straight string is
no combination of networks right of it. -/
theorem exists_straight_one_one_ne_levelSpace [∀ k, IsEmpty (L k)] :
    ∃ (incl : ∀ k, MonoidAlgebra K (TangleB L false k k) →ₐ[K]
          MonoidAlgebra K (TangleB L false (k + 1) (k + 1)))
        (Φ : Presentation K L (fun k => MonoidAlgebra K (TangleB L false k k)) incl),
      ¬ Subalgebra.toSubmodule (Φ.straight 1 1) = Φ.levelSpace (.empty true) := by
  obtain ⟨Φ, hid⟩ := BasicSanity.exists_presentation_universal K L
  refine ⟨_, Φ, fun e => ?_⟩
  let X : TangleB L false 0 0 := TangleB.closeRight (1 : TangleB L false 1 1)
  have hX : X.charge ≠ 0 := by
    rw [TangleB.charge_closeRight, TangleB.charge_one]
    decide
  have hmem := (Subalgebra.mem_toSubmodule _).2 (toFun_addStrand_mem_straight Φ X)
  rw [e] at hmem
  obtain ⟨z, hz⟩ := hmem
  change Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft z) = _ at hz
  rw [hid 1, AlgHom.id_apply, AlgHom.id_apply] at hz
  have h := congrArg (fun f : MonoidAlgebra K (TangleB L false 1 1) => f.coeff X.addStrand) hz
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h
  refine one_ne_zero (h.symm.trans (Finsupp.mapDomain_of_notMem_range _ _ ?_))
  rintro ⟨y, hy⟩
  exact FurtherTheory.addStrand_ne_addStrandLeft hX y hy.symm

end Universal

/-! ### Spin models -/

section Spin

open FurtherTheory

variable (K : Type u) [Field K] (I : Type v) [Fintype I] [DecidableEq I] [Nonempty I]

/-- The functions of a spin have one dimension for each spin, and the scalars one. -/
private theorem finrank_range_spin :
    Module.finrank K (LinearMap.range (Algebra.linearMap K (Module.End K (Stream' I → K)))) = 1 ∧
      Module.finrank K (LinearMap.range (SpinPlanar.weight K I)) = Fintype.card I := by
  have : Nonempty (Stream' I) := ⟨Stream'.const (Classical.arbitrary I)⟩
  exact ⟨(LinearMap.finrank_range_of_inj (algebraMap K _).injective).trans
    (Module.finrank_self K), (LinearMap.finrank_range_of_inj (SpinPlanar.weight_injective K I)).trans
      (Module.finrank_fintype_fun_eq_card K)⟩

/-- The dimension of a space in a subalgebra is that of the same space in the algebra. -/
private theorem finrank_range_subalgebra {A V : Type*} [Ring A] [Algebra K A] [AddCommGroup V]
    [Module K V] (S : Subalgebra K A) (g : V →ₗ[K] S) {N : Submodule K A}
    (h : LinearMap.range (S.val.toLinearMap ∘ₗ g) = N) :
    Module.finrank K (LinearMap.range g) = Module.finrank K N := by
  rw [← h, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective S.val.toLinearMap Subtype.val_injective _).finrank_eq

omit [Nonempty I] in
/-- What closed networks with shaded outer region present in a spin model. -/
private theorem levelMap_empty_true_spin (e : ℕ) :
    (SpinPlanar.level K I e 1).val.toLinearMap ∘ₗ
        (((SpinPlanar.presentation K I e).toFun 1).toLinearMap ∘ₗ
          MonoidAlgebra.mapDomainLinearMap K K TangleB.addStrandLeft) =
      (MonoidAlgebra.lift K _ _ (SpinPlanar.value K I (e + 1) true 0)).toLinearMap :=
  LinearMap.ext fun y => SpinPlanar.toFun_addStrandLeft K I e y

/-- In Jones' spin model, where the shaded regions carry the spins, the space of the unshaded empty
boundary is a line, while that of the shaded one has a dimension for each spin. -/
theorem finrank_levelSpace_spin (s : Bool) :
    Module.finrank K ((SpinPlanar.presentation K I 0).levelSpace (.empty s)) =
      if s then Fintype.card I else 1 := by
  cases s
  · exact (finrank_range_subalgebra K (SpinPlanar.level K I 0 0)
      ((SpinPlanar.presentation K I 0).toFun 0).toLinearMap
      (SpinPlanar.range_value_zero K I false)).trans (finrank_range_spin K I).1
  · exact (finrank_range_subalgebra K (SpinPlanar.level K I 0 1) _
      ((congrArg LinearMap.range (levelMap_empty_true_spin K I 0)).trans
        (SpinPlanar.range_value_one K I true))).trans (finrank_range_spin K I).2

/-- With the spins in the unshaded regions it is the other way round. -/
theorem finrank_levelSpace_spin_unshaded (s : Bool) :
    Module.finrank K ((SpinPlanar.presentation K I 1).levelSpace (.empty s)) =
      if s then 1 else Fintype.card I := by
  cases s
  · exact (finrank_range_subalgebra K (SpinPlanar.level K I 1 0)
      ((SpinPlanar.presentation K I 1).toFun 0).toLinearMap
      (SpinPlanar.range_value_one K I false)).trans (finrank_range_spin K I).2
  · exact (finrank_range_subalgebra K (SpinPlanar.level K I 1 1) _
      ((congrArg LinearMap.range (levelMap_empty_true_spin K I 1)).trans
        (SpinPlanar.range_value_two K I true))).trans (finrank_range_spin K I).1

/-- In Jones' spin model `P₁,₁` has a dimension for each spin, so this is no planar algebra if there
are several. -/
theorem finrank_straight_one_one_spin :
    Module.finrank K ((SpinPlanar.presentation K I 0).straight 1 1) = Fintype.card I := by
  have h : (⊥ : Subalgebra K (SpinPlanar.level K I 0 0)) = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨c, hc⟩ : x.1 ∈ LinearMap.range
        (Algebra.linearMap K (Module.End K (Stream' I → K))) :=
      SpinPlanar.range_value_zero K I false ▸ x.2
    exact Algebra.mem_bot.2 ⟨c, Subtype.ext hc⟩
  have e := straight_one_one_eq_levelSpace (SpinPlanar.presentation K I 0) h
  exact (congrArg (fun N : Submodule K (SpinPlanar.level K I 0 1) => Module.finrank K N) e).trans
    (finrank_levelSpace_spin K I true)

omit [Nonempty I] in
/-- In Jones' spin model the curve around a hole with shaded boundary sums a function of the spin in
the hole over all spins. -/
theorem annularMap_aroundHole_spin (f : I → K)
    (x : (SpinPlanar.presentation K I 0).levelSpace (.empty true))
    (hx : (x.1 : SpinPlanar.level K I 0 1) = SpinPlanar.weight K I f) :
    (((SpinPlanar.presentation K I 0).annularMap (aroundHole true) x).1 : SpinPlanar.level K I 0 0) =
      algebraMap K (Module.End K (Stream' I → K)) (∑ c, f c) := by
  have key : ∀ (T : TangleB (SpinPlanar.Weight K I) true 0 0 →
        TangleB (SpinPlanar.Weight K I) false 0 0), T = (aroundHole true).insert →
      ∀ y : MonoidAlgebra K (TangleB (SpinPlanar.Weight K I) true 0 0),
        ((SpinPlanar.presentation K I 0).toFun 0 (MonoidAlgebra.mapDomain T y)).1 =
          SpinPlanar.op 0 (Sum.inl true) * ((SpinPlanar.presentation K I 0).toFun 1
            (MonoidAlgebra.mapDomain TangleB.addStrandLeft y)).1 *
              SpinPlanar.op 0 (Sum.inl false) := by
    intro T hT y
    rw [SpinPlanar.toFun_addStrandLeft]
    show MonoidAlgebra.lift K _ _ (SpinPlanar.value K I 0 false 0) _ = _
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, map_zero, mul_zero, zero_mul]
    | add g h hg hh =>
      rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hg, hh, mul_add, add_mul]
    | single X c =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
        mul_smul_comm, smul_mul_assoc]
      refine congrArg (c • ·) ?_
      obtain ⟨w, hw, rfl⟩ := X.exists_ofWord
      rw [hT]
      show SpinPlanar.opWord (([Slice.cap 0] ++ w.map (Slice.shift 1) ++ [Slice.cup 0]).map
        (Slice.shift 0)) = _
      rw [map_shift_zero, SpinPlanar.opWord_append, SpinPlanar.opWord_append]
      rfl
  refine (key _ rfl _).trans ?_
  refine (congrArg (fun X => SpinPlanar.op 0 (Sum.inl true) * X * SpinPlanar.op 0 (Sum.inl false))
    ((congrArg Subtype.val ((SpinPlanar.presentation K I 0).levelMap_levelLift x)).trans hx)).trans ?_
  refine LinearMap.ext fun Ψ => funext fun s => ?_
  show ∑ c, f c * Ψ s = (∑ c, f c) * Ψ s
  exact (Finset.sum_mul _ _ _).symm

end Spin

/-! ### The inner product -/

section CStar

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] [∀ k, StarModule 𝕜 (P k)]
  {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

/-- At a boundary with marked points the inner product is the right trace of `y* x`, without
normalisation, in a C*-planar algebra. -/
theorem levelForm_marked {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar) (k : ℕ+) (x y : P k)
    (hx : x ∈ Φ.levelSpace (.marked k)) (hy : y ∈ Φ.levelSpace (.marked k)) :
    Φ.levelForm (a := .marked k) ⟨x, hx⟩ ⟨y, hy⟩ = Φ.rightTrace k (star y * x) := by
  have h := Presentation.IsCStar.levelForm_eq hc (a := .marked k) ⟨x, hx⟩ ⟨y, hy⟩
  rw [show padOffset (ShadedObj.marked k) = 0 from rfl, pow_zero, one_mul] at h
  exact h

end CStar

/-! ### The planar algebra of tensors -/

section Tensor

variable (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]

/-- The labels and levels of the planar algebra of tensors. -/
private abbrev Mat (k : ℕ) : Type :=
  Matrix (Fin k → I) (Fin k → I) ℂ

/-- The inner product of the planar algebra of tensors is `trace (yᴴ x)`. -/
theorem tensor_levelForm (k : ℕ+) (x y : Mat I k)
    (hx : x ∈ (tensor ℂ I).levelSpace (.marked k)) (hy : y ∈ (tensor ℂ I).levelSpace (.marked k)) :
    (tensor ℂ I).levelForm (a := .marked k) ⟨x, hx⟩ ⟨y, hy⟩ =
      Matrix.trace (y.conjTranspose * x) := by
  rw [levelForm_marked (StarSanity.tensor_isCStar ℂ I), RightTraceSanity.tensor_rightTrace]
  rfl

/-- A contractible circle, wherever it lies, multiplies by the number of colours. -/
theorem tensor_annularMap_circleRemoval {a b : ShadedObj} {T T' : AnnularTLTangle a b}
    (h : T.IsCircleRemoval T') (x : (tensor ℂ I).levelSpace a) :
    (tensor ℂ I).annularMap T x = (Fintype.card I : ℂ) • (tensor ℂ I).annularMap T' x :=
  Presentation.IsPlanar.annularMap_circleRemoval (tensor_isPlanar ℂ I) h
    (tensor_partitionFunction_loop ℂ I) x

/-- Isotopic tangles act alike. -/
theorem tensor_annularMap_isotopic {a b : ShadedObj} {T T' : AnnularTLTangle a b}
    (h : T.IsIsotopic T') (x : (tensor ℂ I).levelSpace a) :
    (tensor ℂ I).annularMap T x = (tensor ℂ I).annularMap T' x :=
  congrFun (Presentation.annularMap_eq_of_isotopic (tensor ℂ I) h) x

/-- A tangle turned inside out acts by the adjoint map. -/
theorem tensor_levelForm_annularMap {a b : ShadedObj} (T : AnnularTLTangle a b)
    (x : (tensor ℂ I).levelSpace a) (y : (tensor ℂ I).levelSpace b) :
    (tensor ℂ I).levelForm ((tensor ℂ I).annularMap T x) y =
      (tensor ℂ I).levelForm x ((tensor ℂ I).annularMap T.adjoint y) :=
  Presentation.IsCStar.levelForm_annularMap (StarSanity.tensor_isCStar ℂ I)
    (tensor_isSpherical ℂ I) T x y

/-- A tangle with a contractible circle is not isotopic to the tangle without it. -/
theorem not_isIsotopic_circle :
    ¬ circleAbove.IsIsotopic (AnnularTLTangle.id (.marked 1)) := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x : (tensor ℂ Bool).levelSpace (.marked 1), x ≠ 0 := by
    refine ⟨⟨1, (levelSpace_marked (tensor ℂ Bool) 1).symm ▸ Submodule.mem_top⟩, fun e => ?_⟩
    have e' : (1 : Mat Bool 1) = 0 := congrArg Subtype.val e
    exact one_ne_zero e'
  have e := congrFun (Presentation.annularMap_eq_of_isotopic (tensor ℂ Bool) h) x
  rw [tensor_annularMap_circleRemoval Bool isCircleRemoval_values.1,
    annularMap_id (tensor ℂ Bool), Fintype.card_bool] at e
  have e' : (1 : ℂ) • x = 0 := by
    have := sub_eq_zero.2 e
    rwa [show ((2 : ℕ) : ℂ) • x - x = (1 : ℂ) • x by
      rw [show ((2 : ℕ) : ℂ) = 1 + 1 by norm_num, add_smul, one_smul, add_sub_cancel_right]] at this
  exact hx ((one_smul ℂ x).symm.trans e')

/-- Closing the last string takes the partial trace. -/
theorem tensor_annularMap_closeTwo (x : Mat I 2)
    (hx : x ∈ (tensor ℂ I).levelSpace (.marked 2)) :
    ((tensor ℂ I).annularMap closeTwo ⟨x, hx⟩).1 = partialTrace x := by
  refine (annularMap_of (tensor ℂ I) closeTwo (TangleB.box x) x (tensor_toFun_box ℂ I x)
    hx).trans ?_
  refine Eq.trans ?_ (tensor_toFun_closeRight_box ℂ I x)
  exact congrArg (fun X => (tensor ℂ I).toFun 1 (MonoidAlgebra.of ℂ _ X))
    (congrArg (Quot.mk _) (Subtype.ext rfl))

/-- Turned inside out, the same tangle tensors with the identity on the right. -/
theorem tensor_annularMap_adjoint_closeTwo (x : Mat I 1)
    (hx : x ∈ (tensor ℂ I).levelSpace (.marked 1)) :
    ((tensor ℂ I).annularMap closeTwo.adjoint ⟨x, hx⟩).1 = inclMat ℂ I 1 x := by
  refine (annularMap_of (tensor ℂ I) closeTwo.adjoint (TangleB.box x) x (tensor_toFun_box ℂ I x)
    hx).trans ?_
  have e := (tensor ℂ I).map_addStrand 1 (TangleB.box x)
  rw [tensor_toFun_box] at e
  refine Eq.trans ?_ e
  exact congrArg (fun X => (tensor ℂ I).toFun 2 (MonoidAlgebra.of ℂ _ X))
    (insert_adjoint_closeTwo (TangleB.box x))

end Tensor

/-! ### The choices of presenting combinations -/

section Choice

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The map of a tangle is computed by any presenting combination, at every boundary, the two
empty ones included, for every presentation: the chosen combination does not matter. -/
theorem annularMap_levelMap (Φ : Presentation K L P incl) {a b : ShadedObj}
    (T : AnnularTLTangle a b)
    (y : MonoidAlgebra K (TangleB L (markShade a) a.weight a.weight)) :
    (Φ.annularMap T ⟨Φ.levelMap a y, Φ.levelMap_mem a y⟩).1 =
      Φ.levelMap b (MonoidAlgebra.mapDomain T.insert y) :=
  congrArg Subtype.val (Presentation.annularMap_levelMap Φ T y)

/-- Gluing acts as composition of maps. -/
theorem annularMap_comp (Φ : Presentation K L P incl) {a b c : ShadedObj}
    (S : AnnularTLTangle b c) (T : AnnularTLTangle a b) (x : Φ.levelSpace a) :
    Φ.annularMap (S.comp T) x = Φ.annularMap S (Φ.annularMap T x) :=
  Presentation.annularMap_comp Φ S T x

end Choice

section ChoiceForm

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] [∀ k, StarModule 𝕜 (P k)]
  {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

/-- In a C*-planar algebra the inner product is computed by any presenting combinations, at
every boundary, the two empty ones included. -/
theorem levelForm_levelMap {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar) {a : ShadedObj}
    (f g : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) :
    Φ.levelForm ⟨Φ.levelMap a f, Φ.levelMap_mem a f⟩ ⟨Φ.levelMap a g, Φ.levelMap_mem a g⟩ =
      Φ.partitionFunction (markShade a) (MonoidAlgebra.mapDomain (TangleB.closure a.weight)
        (TangleB.starCombination g * f)) :=
  Presentation.IsCStar.levelForm_levelMap hc f g

omit [∀ k, StarModule 𝕜 (P k)] in
/-- In a planar *-algebra, with no positivity, non-degeneracy or sphericality asked, the form is
computed by any presenting combinations: the choices do not matter in the setting of the source. -/
theorem levelForm_levelMap_of_isPlanar {Φ : Presentation 𝕜 L P incl} (hΦ : Φ.IsPlanar)
    (hstar : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y))
    {a : ShadedObj} (f g : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) :
    Φ.levelForm ⟨Φ.levelMap a f, Φ.levelMap_mem a f⟩ ⟨Φ.levelMap a g, Φ.levelMap_mem a g⟩ =
      Φ.partitionFunction (markShade a) (MonoidAlgebra.mapDomain (TangleB.closure a.weight)
        (TangleB.starCombination g * f)) :=
  Presentation.IsPlanar.levelForm_levelMap hΦ hstar f g

/-- In a spherical C*-planar algebra what is orthogonal to a submodule is carried by every annular
tangle to what is orthogonal to it: the orthogonal complement of a submodule is a submodule. -/
theorem levelForm_annularMap_eq_zero {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (hs : Φ.IsSpherical) {W : ∀ a, Submodule 𝕜 (Φ.levelSpace a)} (hW : Φ.IsAnnularSubmodule W)
    {a b : ShadedObj} (T : AnnularTLTangle a b) {x : Φ.levelSpace a}
    (hx : ∀ y ∈ W a, Φ.levelForm x y = 0) :
    ∀ y ∈ W b, Φ.levelForm (Φ.annularMap T x) y = 0 := fun y hy =>
  (Presentation.IsCStar.levelForm_annularMap hc hs T x y).trans (hx _ (hW T.adjoint y hy))

/-- The trivial module of Jones is a Hilbert module: in a spherical C*-planar algebra
the adjoint of the map of an
annular tangle for the inner product is the map of the tangle turned inside out. -/
theorem levelForm_annularMap_adjoint {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (hs : Φ.IsSpherical) {a b : ShadedObj} (T : AnnularTLTangle a b) (x : Φ.levelSpace a)
    (y : Φ.levelSpace b) :
    Φ.levelForm (Φ.annularMap T x) y = Φ.levelForm x (Φ.annularMap T.adjoint y) :=
  Presentation.IsCStar.levelForm_annularMap hc hs T x y

/-- The inner product of a C*-planar algebra is linear in its first variable, Hermitian and
positive definite at every boundary, the two empty ones included. -/
theorem levelForm_isLinearMap_conj_pos {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    {a : ShadedObj} (x y : Φ.levelSpace a) :
    IsLinearMap 𝕜 (fun z => Φ.levelForm z y) ∧ Φ.levelForm y x = star (Φ.levelForm x y) ∧
      (x ≠ 0 → ∃ r : ℝ, 0 < r ∧ Φ.levelForm x x = (r : 𝕜)) :=
  ⟨Presentation.IsCStar.isLinearMap_levelForm hc y, Presentation.IsCStar.levelForm_conj hc x y,
    Presentation.IsCStar.levelForm_pos hc x⟩

/-- Presenting at every boundary is multiplicative and takes reflected tangles to adjoints, so the
spaces of the two empty boundaries are closed under products and adjoints. -/
theorem levelMap_mul_starCombination {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (a : ShadedObj) (f g : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) :
    Φ.levelMap a (f * g) = Φ.levelMap a f * Φ.levelMap a g ∧
      Φ.levelMap a (TangleB.starCombination f) = star (Φ.levelMap a f) :=
  ⟨Presentation.levelMap_mul Φ a f g, Presentation.IsCStar.levelMap_starCombination hc a f⟩

end ChoiceForm

section FormEveryPresentation

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

/-- In every presentation, if some combination `g` of tangles presents `y` and its adjoint presents
the adjoint `y*` of the star algebra `P`, the inner product of `x` and `y` is the value of the closure
of any combination that presents `y* x`, whatever was chosen. -/
theorem levelForm_eq_partitionFunction_of_star (Φ : Presentation 𝕜 L P incl) {a : ShadedObj}
    (x y : Φ.levelSpace a) (g : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight))
    (hg : Φ.levelMap a g = y)
    (hg' : Φ.levelMap a (TangleB.starCombination g) = star (y : P (levelIndex a)))
    (h : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight))
    (hh : Φ.levelMap a h = star (y : P (levelIndex a)) * x) :
    Φ.levelForm x y = Φ.partitionFunction (markShade a)
      (MonoidAlgebra.mapDomain (TangleB.closureRight a.weight) h) :=
  FurtherTheory.levelForm_eq_of_star Φ x y hg hg' h hh

/-- In a planar *-algebra, where adjoint tangles present adjoint elements, the inner product of `x`
and `y` is the value of the closure of any combination of tangles that presents `y* x`: the adjoint
is that of the algebra and the choices in the definition do not matter. -/
theorem levelForm_eq_partitionFunction_star_mul {Φ : Presentation 𝕜 L P incl}
    (hstar : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y))
    {a : ShadedObj} (x y : Φ.levelSpace a)
    (h : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight))
    (hh : Φ.levelMap a h = star (y : P (levelIndex a)) * x) :
    Φ.levelForm x y = Φ.partitionFunction (markShade a)
      (MonoidAlgebra.mapDomain (TangleB.closureRight a.weight) h) := by
  obtain ⟨g, hg⟩ := Φ.exists_levelMap_eq y
  refine FurtherTheory.levelForm_eq_of_star Φ x y (g := g) (congrArg Subtype.val hg).symm ?_ h hh
  rw [Presentation.levelMap_starCombination_of_star hstar, hg]

/-- In every presentation, planar or not, the inner product is the value of the closed network
`g* f` wherever all combinations `f`, `g` presenting its arguments give the same value. -/
theorem levelForm_eq_common_value (Φ : Presentation 𝕜 L P incl) {a : ShadedObj}
    (x y : Φ.levelSpace a) (c : 𝕜)
    (h : ∀ f g : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight),
      Φ.levelMap a f = x → Φ.levelMap a g = y →
        Φ.partitionFunction (markShade a) (MonoidAlgebra.mapDomain
          (TangleB.closureRight a.weight) (TangleB.starCombination g * f)) = c) :
    Φ.levelForm x y = c :=
  FurtherTheory.levelForm_eq_of_forall Φ x y c h

/-- Whenever the reflection `*` preserves the kernel of a presentation, which need be neither
planar nor positive, every presenting combination computes the inner product. -/
theorem levelForm_lift_independent {Φ : Presentation 𝕜 L P incl}
    (hs : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k y = 0 → Φ.toFun k (TangleB.starCombination y) = 0)
    {a : ShadedObj} (f g : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) :
    Φ.levelForm ⟨Φ.levelMap a f, Φ.levelMap_mem a f⟩ ⟨Φ.levelMap a g, Φ.levelMap_mem a g⟩ =
      Φ.partitionFunction (markShade a) (MonoidAlgebra.mapDomain
        (TangleB.closureRight a.weight) (TangleB.starCombination g * f)) :=
  FurtherTheory.levelForm_eq_boundaryValue hs f g

omit [∀ k, StarRing (P k)] in
/-- In a non-degenerate spherical planar algebra the value of `g* f` depends only on the elements
presented exactly when `*` preserves the kernel: outside planar *-algebras the presenting
combinations disagree. -/
theorem kernel_star_stable_iff {Φ : Presentation 𝕜 L P incl} (hΦ : Φ.IsPlanar)
    (hsph : Φ.IsSpherical) (hnd : Φ.IsNondegenerate) :
    (∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k y = 0 → Φ.toFun k (TangleB.starCombination y) = 0) ↔
    ∀ (a : ShadedObj) (f g g' : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)),
      Φ.levelMap a g = Φ.levelMap a g' →
        Φ.partitionFunction (markShade a) (MonoidAlgebra.mapDomain
            (TangleB.closureRight a.weight) (TangleB.starCombination g * f)) =
          Φ.partitionFunction (markShade a) (MonoidAlgebra.mapDomain
            (TangleB.closureRight a.weight) (TangleB.starCombination g' * f)) :=
  FurtherTheory.starStable_iff_boundaryValue_congr hΦ hsph hnd

/-- In a planar *-algebra, with no positivity asked, the inner product is linear in its first
variable and Hermitian, so conjugate linear in its second. -/
theorem levelForm_linear_hermitian {Φ : Presentation 𝕜 L P incl} (hΦ : Φ.IsPlanar)
    (hs : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k y = 0 → Φ.toFun k (TangleB.starCombination y) = 0)
    {a : ShadedObj} (x y : Φ.levelSpace a) (c : 𝕜) :
    IsLinearMap 𝕜 (fun z => Φ.levelForm z y) ∧
      Φ.levelForm y x = starRingEnd 𝕜 (Φ.levelForm x y) ∧
      Φ.levelForm x (c • y) = starRingEnd 𝕜 c * Φ.levelForm x y := by
  refine ⟨FurtherTheory.isLinearMap_levelForm hs hΦ y, FurtherTheory.levelForm_conj hs hΦ x y, ?_⟩
  rw [FurtherTheory.levelForm_conj hs hΦ (c • y) x,
    (FurtherTheory.isLinearMap_levelForm hs hΦ x).map_smul, smul_eq_mul, map_mul,
    FurtherTheory.levelForm_conj hs hΦ x y, starRingEnd_self_apply]

/-- Proposition 1.29 of Jones for the inner product: a spherical planar *-algebra is
non-degenerate exactly when the inner product is non-degenerate at every boundary. -/
theorem isNondegenerate_iff_levelForm_nondegenerate {Φ : Presentation 𝕜 L P incl}
    (hΦ : Φ.IsPlanar) (hsph : Φ.IsSpherical)
    (hs : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k y = 0 → Φ.toFun k (TangleB.starCombination y) = 0) :
    Φ.IsNondegenerate ↔
      ∀ (a : ShadedObj) (x : Φ.levelSpace a), (∀ y, Φ.levelForm x y = 0) → x = 0 :=
  FurtherTheory.isNondegenerate_iff_levelForm hs hΦ hsph

end FormEveryPresentation

section Positivity

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] [∀ k, StarModule 𝕜 (P k)]
  {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)} {Φ : Presentation 𝕜 L P incl}

/-- Proposition 1.33 of Jones for the inner product: a finite-dimensional planar *-algebra with
positive partition function is non-degenerate exactly when the inner product is positive
definite at every boundary. -/
theorem isNondegenerate_iff_levelForm_posDef (hΦ : Φ.IsPlanar)
    (hfin : ∀ k, Module.Finite 𝕜 (P k))
    (hstar : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y))
    (hpos : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)), ∃ r : ℝ, 0 ≤ r ∧
      Φ.partitionFunction (shade false k) (MonoidAlgebra.mapDomain (TangleB.closureLeft k)
        (TangleB.starCombination y * y)) = (r : 𝕜)) :
    Φ.IsNondegenerate ↔ ∀ (a : ShadedObj) (x : Φ.levelSpace a), x ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ Φ.levelForm x x = (r : 𝕜) := by
  refine ⟨fun hnd a x hx =>
    Presentation.IsCStar.levelForm_pos ⟨hΦ, hfin, hnd, hstar, hpos⟩ x hx, fun h => ?_⟩
  have hs : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k y = 0 → Φ.toFun k (TangleB.starCombination y) = 0 := fun k y hy => by
    rw [hstar, hy, star_zero]
  refine StarSanity.isNondegenerate_of_closure_pos Φ hΦ fun k y hy => ?_
  have key : ∀ (a : ShadedObj)
      (y : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)), Φ.levelMap a y ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ Φ.partitionFunction (markShade a) (MonoidAlgebra.mapDomain
        (TangleB.closure a.weight) (TangleB.starCombination y * y)) = (r : 𝕜) := fun a y hy => by
    obtain ⟨r, hr, e⟩ := h a ⟨_, Φ.levelMap_mem a y⟩ fun e => hy (congrArg Subtype.val e)
    rw [levelForm_levelMap_of_isPlanar hΦ hstar] at e
    exact ⟨r, hr, e⟩
  rcases k with _ | k
  · exact key (.empty false) y hy
  · exact key (.marked k.succPNat) y hy

/-- The other form of positive definiteness in Proposition 1.33 of Jones, for the left trace of
`y* y`, is equivalent to that of the inner product when the algebra is spherical. -/
theorem levelForm_posDef_iff_closureLeft_pos (hΦ : Φ.IsPlanar) (hsph : Φ.IsSpherical)
    (hfin : ∀ k, Module.Finite 𝕜 (P k))
    (hstar : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y))
    (hpos : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)), ∃ r : ℝ, 0 ≤ r ∧
      Φ.partitionFunction (shade false k) (MonoidAlgebra.mapDomain (TangleB.closureLeft k)
        (TangleB.starCombination y * y)) = (r : 𝕜)) :
    (∀ (a : ShadedObj) (x : Φ.levelSpace a), x ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ Φ.levelForm x x = (r : 𝕜)) ↔
    ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)), Φ.toFun k y ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ Φ.partitionFunction (shade false k)
        (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) =
          (r : 𝕜) := by
  rw [← isNondegenerate_iff_levelForm_posDef hΦ hfin hstar hpos]
  refine ⟨fun hnd => StarSanity.IsCStar.partitionFunction_closureLeft_star_mul_self_pos
    ⟨hΦ, hfin, hnd, hstar, hpos⟩, fun h => StarSanity.isNondegenerate_of_closure_pos Φ hΦ
      fun k y hy => ?_⟩
  obtain ⟨r, hr, e⟩ := h k y hy
  refine ⟨r, hr, Eq.trans ?_ e⟩
  induction TangleB.starCombination y * y using MonoidAlgebra.induction_on with
  | of X =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
    exact hsph.partitionFunction_closure_eq_closureLeft k false X
  | add f g hf hg =>
    rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add,
      Presentation.IsPlanar.partitionFunction_add hΦ,
      Presentation.IsPlanar.partitionFunction_add hΦ, hf, hg]
  | smul c f hf =>
    rw [MonoidAlgebra.mapDomain_smul, MonoidAlgebra.mapDomain_smul,
      Presentation.IsPlanar.partitionFunction_smul hΦ,
      Presentation.IsPlanar.partitionFunction_smul hΦ, hf]

/-- Corollary 1.36 of Jones: every level of a C*-planar algebra is semisimple and has exactly one
C*-norm. -/
theorem isSemisimpleRing_and_existsUnique_cStarNorm (hc : Φ.IsCStar) (k : ℕ) :
    IsSemisimpleRing (P k) ∧ ∃! N : P k → ℝ, FurtherTheory.IsCStarNorm 𝕜 N := by
  have : Module.Finite 𝕜 (P k) := hc.2.1 k
  refine ⟨StarSanity.IsCStar.isSemisimpleRing hc k, ?_⟩
  let core : InnerProductSpace.Core 𝕜 (P k) :=
    { inner := fun x y => Φ.rightTrace k (star x * y)
      conj_inner_symm := fun x y => by
        rw [← Presentation.IsCStar.rightTrace_star hc, star_mul, star_star]
      re_inner_nonneg := fun x => by
        obtain ⟨r, hr, e⟩ := Presentation.IsCStar.rightTrace_star_mul_self hc k x
        rw [e, RCLike.ofReal_re]
        exact hr
      add_left := fun x y z => by
        rw [star_add, add_mul, Presentation.IsPlanar.rightTrace_add hc.1]
      smul_left := fun x y r => by
        rw [star_smul, smul_mul_assoc, Presentation.IsPlanar.rightTrace_smul hc.1]
        rfl
      definite := fun x hx =>
        Presentation.IsCStar.eq_zero_of_rightTrace_star_mul_self hc k x hx }
  exact FurtherTheory.exists_cStarNorm_of_inner core fun a x y =>
    congrArg (Φ.rightTrace k) (by rw [star_mul, star_star, mul_assoc])

end Positivity

/-! ### Irreducibility: the planar algebra of the scalars -/

section Charged

/-- The planar algebra of the scalars: every tangle is presented by one. -/
private noncomputable abbrev scalars :
    Presentation ℂ (fun _ => ℂ) (fun _ => ℂ) (fun _ => AlgHom.id ℂ ℂ) :=
  charged (fun _ => ℂ) (1 : ℂˣ)

/-- With the unit one every tangle has the value one. -/
theorem chargeFun_one_single (k : ℕ) (T : TangleB (fun _ => ℂ) false k k) (r : ℂ) :
    chargeFun (1 : ℂˣ) k (MonoidAlgebra.single T r) = r := by
  simp [chargeFun_single]

/-- With the unit one every closed network with shaded outer region has the value one behind a
straight string. -/
theorem chargeFun_one_addStrandLeft_single (T : TangleB (fun _ => ℂ) true 0 0) (r : ℂ) :
    chargeFun (1 : ℂˣ) 1
      (MonoidAlgebra.mapDomain TangleB.addStrandLeft (MonoidAlgebra.single T r)) = r := by
  rw [MonoidAlgebra.mapDomain_single]
  exact chargeFun_one_single 1 _ r

/-- In the planar algebra of the scalars a combination of tangles presents the sum of its
coefficients at every boundary, so the map of every annular tangle is the identity of the
scalars. -/
theorem scalars_levelMap_mapDomain {a b : ShadedObj} (T : AnnularTLTangle a b)
    (y : MonoidAlgebra ℂ (TangleB (fun _ => ℂ) (markShade a) a.weight a.weight)) :
    scalars.levelMap b (MonoidAlgebra.mapDomain T.insert y) = scalars.levelMap a y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, map_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg]
  | single X r =>
    have key : ∀ (c : ShadedObj) (Y : TangleB (fun _ => ℂ) (markShade c) c.weight c.weight),
        scalars.levelMap c (MonoidAlgebra.single Y r) = r := by
      intro c Y
      rcases c with (_ | _) | k
      · exact chargeFun_one_single 0 Y r
      · exact chargeFun_one_addStrandLeft_single Y r
      · exact chargeFun_one_single k Y r
    rw [MonoidAlgebra.mapDomain_single, key, key]

/-- The value of the map of an annular tangle on the scalars. -/
theorem scalars_annularMap {a b : ShadedObj} (T : AnnularTLTangle a b)
    (x : scalars.levelSpace a) : (scalars.annularMap T x).1 = x.1 :=
  (scalars_levelMap_mapDomain T _).trans (scalars.levelMap_levelLift x)

/-- A tangle from every boundary to the unshaded empty one. -/
theorem exists_tangle_to_empty : ∀ a, Nonempty (AnnularTLTangle a (.empty false))
  | .empty false => ⟨AnnularTLTangle.id _⟩
  | .empty true => ⟨aroundHole true⟩
  | .marked k =>
    ⟨{ left := 0
       right := k
       above := plainCaps 0 k
       below := plainCups 0 k
       above_valid := (PlainValid.caps (Nat.le_refl 0) k).cast rfl
         (by show 0 + ((k : ℕ) + k) = 0 + (k : ℕ) + k; omega)
       below_valid := (PlainValid.cups (Nat.le_refl 0) k).cast
         (by show 0 + ((k : ℕ) + k) = 0 + (k : ℕ) + k; omega) rfl
       shade_left := rfl }⟩

/-- The spaces of the planar algebra of the scalars are not zero. -/
theorem scalars_exists_ne_zero (a : ShadedObj) : ∃ x : scalars.levelSpace a, x.1 = 1 := by
  rcases a with (_ | _) | k
  · exact ⟨⟨1, (levelSpace_empty_false scalars).symm ▸ Submodule.mem_top⟩, rfl⟩
  · exact ⟨⟨1, one_mem_levelSpace_empty_true scalars⟩, rfl⟩
  · exact ⟨⟨1, (levelSpace_marked scalars k).symm ▸ Submodule.mem_top⟩, rfl⟩

/-- The planar algebra of the scalars is an irreducible submodule of itself. -/
theorem scalars_isIrreducible :
    scalars.IsIrreducibleAnnularSubmodule (fun a => (⊤ : Submodule ℂ (scalars.levelSpace a))) := by
  refine ⟨fun _ _ _ _ _ => Submodule.mem_top, ?_, fun U hU _ => ?_⟩
  · obtain ⟨x, hx⟩ := scalars_exists_ne_zero (.empty false)
    refine ⟨.empty false, fun h => ?_⟩
    have h0 : x = 0 := by
      have hmem : x ∈ (⊥ : Submodule ℂ (scalars.levelSpace (.empty false))) :=
        h ▸ Submodule.mem_top
      exact (Submodule.mem_bot ℂ).1 hmem
    rw [h0] at hx
    exact zero_ne_one hx
  · by_cases h : ∀ a, U a = ⊥
    · exact Or.inl h
    obtain ⟨a, ha⟩ := not_forall.1 h
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 ha
    refine Or.inr (funext fun b => Submodule.eq_top_iff'.2 fun v => ?_)
    obtain ⟨S⟩ := exists_tangle_to_empty a
    obtain ⟨T⟩ := exists_tangle_to_empty b
    have hz := hU T.adjoint _ (hU S u hu)
    set z := scalars.annularMap T.adjoint (scalars.annularMap S u)
    have ez : z.1 = u.1 := (scalars_annularMap _ _).trans (scalars_annularMap _ _)
    have hne : (u.1 : ℂ) ≠ 0 := fun e => hu0 (Subtype.ext e)
    have ev : v = ((v.1 : ℂ) / (u.1 : ℂ)) • z := by
      refine Subtype.ext ?_
      show (v.1 : ℂ) = (v.1 : ℂ) / (u.1 : ℂ) * (z.1 : ℂ)
      rw [ez, div_mul_cancel₀ _ hne]
    rw [ev]
    exact (U b).smul_mem _ hz

/-- The zero family is a submodule that is not irreducible. -/
theorem not_irreducible_bot :
    scalars.IsAnnularSubmodule (fun _ => ⊥) ∧
      ¬ scalars.IsIrreducibleAnnularSubmodule (fun _ => ⊥) := by
  refine ⟨fun a b T x hx => ?_, fun h => ?_⟩
  · refine (Submodule.mem_bot ℂ).2 (Subtype.ext ?_)
    rw [scalars_annularMap, (Submodule.mem_bot ℂ).1 hx]
    rfl
  · obtain ⟨a, ha⟩ := h.2.1
    exact ha rfl

open Classical in
/-- A family that is everything at one boundary and zero at another is no submodule. -/
theorem not_isAnnularSubmodule_single :
    ¬ scalars.IsAnnularSubmodule (fun a => if a = ShadedObj.empty false then ⊤ else ⊥) := by
  intro h
  obtain ⟨x, hx⟩ := scalars_exists_ne_zero (.empty false)
  have := h (aroundHole false) x (by simp)
  simp only [Bool.not_false, ShadedObj.empty.injEq, if_false, Bool.true_eq_false,
    Submodule.mem_bot] at this
  have e := congrArg Subtype.val this
  rw [scalars_annularMap, hx] at e
  exact one_ne_zero e

/-- With the unit one the partition function of a multiple of a closed network is the multiple,
for both shadings. -/
theorem scalars_partitionFunction_single (s : Bool) (N : TangleB (fun _ => ℂ) s 0 0) (r : ℂ) :
    scalars.partitionFunction s (MonoidAlgebra.single N r) = r := by
  cases s
  · exact partitionFunction_false_eq _ Function.injective_id _ _ (chargeFun_one_single 0 N r)
  · exact partitionFunction_true_eq _ Function.injective_id _ _
      (chargeFun_one_addStrandLeft_single N r)

/-- The inner product of the planar algebra of the scalars is `x * conj y` at every boundary,
also at both empty ones, where no normalisation enters. -/
theorem scalars_levelForm (a : ShadedObj) (x y : scalars.levelSpace a) :
    scalars.levelForm x y = x.1 * (starRingEnd ℂ) y.1 := by
  have hp : scalars.IsPlanar := charged_isPlanar _ _
  have hlev : ∀ (c : ShadedObj) (Y : TangleB (fun _ => ℂ) (markShade c) c.weight c.weight)
      (r : ℂ), scalars.levelMap c (MonoidAlgebra.single Y r) = r := by
    intro c Y r
    rcases c with (_ | _) | k
    · exact chargeFun_one_single 0 Y r
    · exact chargeFun_one_addStrandLeft_single Y r
    · exact chargeFun_one_single k Y r
  have key : ∀ f g : MonoidAlgebra ℂ (TangleB (fun _ => ℂ) (markShade a) a.weight a.weight),
      scalars.partitionFunction (markShade a)
          (MonoidAlgebra.mapDomain (TangleB.closureRight a.weight)
            (TangleB.starCombination g * f)) =
        scalars.levelMap a f * (starRingEnd ℂ) (scalars.levelMap a g) := by
    have hz : scalars.partitionFunction (markShade a) 0 = 0 := by
      have h := IsPlanar.partitionFunction_smul hp (markShade a) 0 0
      rwa [zero_smul, zero_mul] at h
    intro f g
    induction f using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, MonoidAlgebra.mapDomain_zero, hz, map_zero]; simp
    | add f₁ f₂ h₁ h₂ =>
      rw [mul_add, MonoidAlgebra.mapDomain_add, IsPlanar.partitionFunction_add hp, h₁, h₂,
        map_add]
      exact (add_mul _ _ _).symm
    | single X r =>
      induction g using MonoidAlgebra.induction_linear with
      | zero =>
        rw [StarSanity.starCombination_zero, zero_mul, MonoidAlgebra.mapDomain_zero, hz, map_zero]
        simp
      | add g₁ g₂ h₁ h₂ =>
        rw [StarSanity.starCombination_add, add_mul, MonoidAlgebra.mapDomain_add,
          IsPlanar.partitionFunction_add hp, h₁, h₂, map_add, map_add]
        exact (mul_add _ _ _).symm
      | single Y r' =>
        rw [StarSanity.starCombination_single, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.mapDomain_single, scalars_partitionFunction_single, hlev, hlev]
        exact mul_comm _ _
  refine (key _ _).trans ?_
  rw [scalars.levelMap_levelLift, scalars.levelMap_levelLift]

/-- The two empty boundaries each have inner product one on their units. -/
theorem scalars_levelForm_empty (s : Bool) (x : scalars.levelSpace (.empty s)) (hx : x.1 = 1) :
    scalars.levelForm x x = 1 := by
  rw [scalars_levelForm, hx]
  simp

/-- The charges with the unit `-1` give a planar *-algebra with loop value `-1`, so no C*-planar
algebra: there the form is well defined and takes the value `-1` on the identity of one string. -/
theorem levelForm_neg_one (x : (Presentation.ofCharge (fun _ => ℂ) (-1 : ℂˣ)).levelSpace
    (.marked 1)) (hx : x.1 = 1) :
    (Presentation.ofCharge (fun _ => ℂ) (-1 : ℂˣ)).levelForm x x = -1 := by
  let Φ := Presentation.ofCharge (fun _ => ℂ) (-1 : ℂˣ)
  have hp : Φ.IsPlanar := charged_isPlanar _ _
  have hstar := Presentation.ofCharge_toFun_starCombination (fun _ => ℂ) (-1 : ℂˣ) (by simp)
  have hone : Φ.levelMap (.marked 1) (MonoidAlgebra.of ℂ _ 1) = 1 := map_one (Φ.toFun 1)
  have hx' : x = ⟨Φ.levelMap (.marked 1) (MonoidAlgebra.of ℂ _ 1), Φ.levelMap_mem _ _⟩ :=
    Subtype.ext (hx.trans hone.symm)
  rw [hx', levelForm_levelMap_of_isPlanar hp hstar]
  have e : TangleB.starCombination
      (MonoidAlgebra.single (1 : TangleB (fun _ => ℂ) false 1 1) (1 : ℂ)) *
        MonoidAlgebra.single 1 1 =
      MonoidAlgebra.single ((1 : TangleB (fun _ => ℂ) false 1 1).star * 1) (1 : ℂ) := by
    rw [StarSanity.starCombination_single, map_one, MonoidAlgebra.single_mul_single, one_mul]
  refine (congrArg (fun z => Φ.partitionFunction false
    (MonoidAlgebra.mapDomain (TangleB.closure 1) z)) e).trans ?_
  show Φ.partitionFunction false _ = _
  rw [MonoidAlgebra.mapDomain_single]
  refine (charged_partitionFunction_of (fun _ => ℂ) (-1 : ℂˣ) false _).trans ?_
  rw [show (TangleB.closure 1 ((1 : TangleB (fun _ => ℂ) false 1 1).star * 1)).charge = 1 by decide]
  simp

/-- The unit `i` gives a planar algebra that is no planar *-algebra: the loop less `i` times the
empty network presents zero, but its adjoint has the value `2 * i`.  There the combinations that
present one and zero disagree on the value of `g* f`: the adjoint of the source is needed for the
inner product. -/
theorem exists_disagreeing_lifts (u : ℂˣ) (hu : (u : ℂ) = Complex.I) :
    ∃ f g g' : MonoidAlgebra ℂ (TangleB (fun _ => ℂ) false 0 0),
      (Presentation.ofCharge (fun _ => ℂ) u).levelMap (.empty false) f = (1 : ℂ) ∧
      (Presentation.ofCharge (fun _ => ℂ) u).levelMap (.empty false) g = (0 : ℂ) ∧
      (Presentation.ofCharge (fun _ => ℂ) u).levelMap (.empty false) g' = (0 : ℂ) ∧
      (Presentation.ofCharge (fun _ => ℂ) u).partitionFunction false
          (MonoidAlgebra.mapDomain (TangleB.closureRight 0) (TangleB.starCombination g * f)) ≠
        (Presentation.ofCharge (fun _ => ℂ) u).partitionFunction false
          (MonoidAlgebra.mapDomain (TangleB.closureRight 0) (TangleB.starCombination g' * f)) := by
  let N : TangleB (fun _ => ℂ) false 0 0 :=
    TangleB.closeRight (1 : TangleB (fun _ => ℂ) false 1 1)
  have hN : N.charge = 1 ∧ N.star.charge = 1 := by decide
  have h1 : (1 : TangleB (fun _ => ℂ) false 0 0).charge = 0 ∧
      (1 : TangleB (fun _ => ℂ) false 0 0).star.charge = 0 := by decide
  let f : MonoidAlgebra ℂ (TangleB (fun _ => ℂ) false 0 0) := 1
  let g : MonoidAlgebra ℂ (TangleB (fun _ => ℂ) false 0 0) :=
    MonoidAlgebra.single N 1 + MonoidAlgebra.single 1 (-Complex.I)
  have hf : chargeFun u 0 f = 1 := map_one _
  have hg : chargeFun u 0 g = 0 := by
    show chargeFun u 0 (_ + _) = 0
    rw [map_add, chargeFun_single, chargeFun_single, hN.1, h1.1]
    simp [hu]
  have hsg : chargeFun u 0 (TangleB.starCombination g * f) = 2 * Complex.I := by
    show chargeFun u 0 (TangleB.starCombination (_ + _) * 1) = _
    rw [mul_one, TangleB.starCombination_add, TangleB.starCombination_single,
      TangleB.starCombination_single, map_add, chargeFun_single, chargeFun_single, hN.2, h1.2]
    simp [hu]
    ring
  have e : ∀ z : MonoidAlgebra ℂ (TangleB (fun _ => ℂ) false 0 0),
      (Presentation.ofCharge (fun _ => ℂ) u).partitionFunction false
        (MonoidAlgebra.mapDomain (TangleB.closureRight 0) z) = chargeFun u 0 z := fun z => by
    rw [Presentation.ofCharge_partitionFunction_false,
      show (TangleB.closureRight 0 : TangleB (fun _ => ℂ) false 0 0 → TangleB _ false 0 0) = id
        from rfl]
    refine congrArg (chargeFun u 0) ?_
    ext
    simp
  have hne : (Presentation.ofCharge (fun _ => ℂ) u).partitionFunction false
        (MonoidAlgebra.mapDomain (TangleB.closureRight 0) (TangleB.starCombination g * f)) ≠
      (Presentation.ofCharge (fun _ => ℂ) u).partitionFunction false
        (MonoidAlgebra.mapDomain (TangleB.closureRight 0)
          (TangleB.starCombination
            (0 : MonoidAlgebra ℂ (TangleB (fun _ => ℂ) false 0 0)) * f)) := by
    rw [e, e, hsg, TangleB.starCombination_zero, zero_mul, map_zero]
    simp
  exact ⟨f, g, 0, hf, hg, map_zero _, hne⟩

/-- For every unit, also where the presenting combinations disagree, the inner product of `x` and `y`
at the unshaded empty boundary is `y* x` for the adjoint of the scalars: the adjoint is that of the
algebra, and a multiple of the empty network presents `y` while its adjoint presents `y*`. -/
theorem levelForm_of_disagreeing_lifts (u : ℂˣ)
    (x y : (Presentation.ofCharge (fun _ => ℂ) u).levelSpace (.empty false)) :
    (Presentation.ofCharge (fun _ => ℂ) u).levelForm x y = x.1 * (starRingEnd ℂ) y.1 := by
  have hone : ∀ c : ℂ, chargeFun u 0
      (MonoidAlgebra.single (1 : TangleB (fun _ => ℂ) false 0 0) c) = c := fun c => by
    rw [chargeFun_single, show (1 : TangleB (fun _ => ℂ) false 0 0).charge = 0 by decide]
    simp
  refine (FurtherTheory.levelForm_eq_of_star (Presentation.ofCharge (fun _ => ℂ) u) x y
    (g := MonoidAlgebra.single 1 (y.1 : ℂ)) (hone _) ?_
    (MonoidAlgebra.single 1 ((starRingEnd ℂ) (y.1 : ℂ) * (x.1 : ℂ))) (hone _)).trans ?_
  · rw [TangleB.starCombination_single]
    exact hone _
  · unfold FurtherTheory.boundaryValue
    refine (Presentation.ofCharge_partitionFunction_false _ _ _).trans ?_
    rw [MonoidAlgebra.mapDomain_single]
    exact (hone _).trans (mul_comm _ _)

end Charged

/-! ### Reducibility: invariance under an exchange of the two colours -/

section Reducible

/-- The matrix of the labels of the planar algebra of tensors on two colours. -/
private abbrev lab : ∀ k, Mat Bool k → Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  fun _ x => x

/-- The value of a tangle when the matrix `M` is in its hole. -/
noncomputable def holeValue {a b : ShadedObj} (T : AnnularTLTangle a b) (M : Mat Bool a.weight) :
    Mat Bool b.weight :=
  toMat b.weight b.weight
    (wordOp lab (plainWord T.above ++
      ((T.left, Sum.inr ⟨a.weight, M⟩) : Slice (Mat Bool)) :: plainWord T.below))

/-- The value of a tangle is additive and homogeneous in the matrix in its hole. -/
theorem holeValue_linear {a b : ShadedObj} (T : AnnularTLTangle a b) (M M' : Mat Bool a.weight)
    (c : ℂ) : holeValue T (M + c • M') = holeValue T M + c • holeValue T M' := by
  have e : ∀ N : Mat Bool a.weight, wordOp lab (plainWord T.above ++
      ((T.left, Sum.inr ⟨a.weight, N⟩) : Slice (Mat Bool)) :: plainWord T.below) =
      wordOp lab (plainWord T.above) ∘ₗ (locAt T.left a.weight (matOp N) ∘ₗ
        wordOp lab (plainWord T.below)) := by
    intro N
    rw [wordOp_append, wordOp_cons, sliceOp_box]
  unfold holeValue
  rw [e, e, e, matOp_add, matOp_smul, locAt_add, locAt_smul, LinearMap.add_comp,
    LinearMap.smul_comp, LinearMap.comp_add, LinearMap.comp_smul, toMat_add, toMat_smul]

/-- The value of an inserted tangle. -/
theorem eval_insert {a b : ShadedObj} (T : AnnularTLTangle a b)
    (X : TangleB (Mat Bool) (markShade a) a.weight a.weight) :
    Tensor.eval lab (T.insert X) = holeValue T (Tensor.eval lab X) := by
  obtain ⟨w, hw⟩ := X
  refine toMat_congr fun x hx => ?_
  show wordOp lab (plainWord T.above ++ w.map (Slice.shift T.left) ++ plainWord T.below) x = _
  rw [List.append_assoc, wordOp_append, wordOp_append, wordOp_append, wordOp_cons, sliceOp_box]
  simp only [LinearMap.comp_apply]
  congr 1
  have hy := ((Tensor.wf_of_valid (T.below_valid.valid (L := Mat Bool) false)).mapsDeg
    lab).map_mem hx
  have e : (Slice.shift T.left : Slice (Mat Bool) → Slice (Mat Bool)) =
      fun g => (T.left + g.1, g.2) := by
    funext g
    rcases g with ⟨q, κ⟩
    rfl
  show wordOp lab (w.map (Slice.shift T.left)) _ =
    locAt T.left a.weight (matOp (toMat a.weight a.weight (wordOp lab w))) _
  rw [e, wordOp_map_shift_eq_locAt lab (Tensor.wf_of_valid hw) T.left (Nat.le_add_right _ _) hy,
    locAt_matOp_toMat_wordOp lab (Tensor.wf_of_valid hw)]

/-! The elements `F_i` and `ρ`, and through strings. -/

/-- The element `F_1` of `[2]`: the first two points are joined on the outer boundary and on the
hole. -/
def topF : AnnularTLTangle (.marked 2) (.marked 2) where
  left := 0
  right := 0
  above := [(0, false), (0, true)]
  below := []
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- The element `F_2` of `[2]`: the last point on top is joined to the last point at the bottom,
on the outer boundary and on the hole. -/
def sideF : AnnularTLTangle (.marked 2) (.marked 2) where
  left := 0
  right := 2
  above := [(1, true)]
  below := [(1, false)]
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- The rotation `ρ` of `[2]`: all four strings pass the hole, two on each side. -/
def rhoTwo : AnnularTLTangle (.marked 2) (.marked 2) where
  left := 2
  right := 2
  above := [(2, true), (3, true)]
  below := [(1, false), (0, false)]
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

/-- The rotation `ρ` of `[3]`: all strings are through strings and the first point of the hole
goes to the third one outside. -/
def rhoThree : AnnularTLTangle (.marked 3) (.marked 3) where
  left := 2
  right := 2
  above := [(3, true), (4, true)]
  below := [(1, false), (0, false)]
  above_valid := by decide
  below_valid := by decide
  shade_left := rfl

private theorem cupOp_wd_nil : cupOp (wd ([] : List Bool) : W ℂ Bool) = ∑ e : Bool, wd [e, e] := by
  rw [wd_nil, cupOp_one, pairElt]

private theorem capOp_wd_pair_eq (c d : Bool) :
    capOp (wd [c, d] : W ℂ Bool) = if c = d then wd [] else 0 := by
  rw [capOp_wd_pair, wd_nil]

private theorem wd_mul_wd (u v : List Bool) : (wd u * wd v : W ℂ Bool) = wd (u ++ v) :=
  (wd_append u v).symm

private theorem matOp_wd_pair (M : Mat Bool 2) (c d : Bool) :
    matOp M (wd [c, d]) = ∑ a, ∑ b, M ![a, b] ![c, d] • wd [a, b] := by
  have h := matOp_wd_ofFn M ![c, d]
  rw [show List.ofFn ![c, d] = [c, d] by simp] at h
  rw [h, ← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp

/-- `ρ` of `[2]` moves every point of the hole two places on. -/
theorem holeValue_rhoTwo (M : Mat Bool 2) (α β : Fin 2 → Bool) :
    holeValue rhoTwo M α β = M ![β 1, β 0] ![α 1, α 0] := by
  show cf (List.ofFn α) (wordOp lab
    (([(2, Sum.inl true), (3, Sum.inl true)] : List (Slice (Mat Bool))) ++
      ((2, Sum.inr ⟨2, M⟩) : Slice (Mat Bool)) :: [(1, Sum.inl false), (0, Sum.inl false)])
        (wd (List.ofFn β))) = _
  simp only [List.cons_append, List.nil_append, wordOp_cons, wordOp_nil, LinearMap.comp_id,
    LinearMap.comp_apply]
  rw [show List.ofFn β = [β 0, β 1] by simp, show List.ofFn α = [α 0, α 1] by simp]
  cases α 0 <;> cases α 1 <;> cases β 0 <;> cases β 1 <;>
    simp [sliceOp_cup, sliceOp_cap, sliceOp_box, locAt_wd, cupOp_wd_nil, wd_mul_wd, matOp_wd_pair,
      capOp_wd_pair_eq, cf_wd, cf_add, cf_smul, add_mul, mul_add]

/-- `F_1` of `[2]` contracts the first two points of the hole and joins those outside. -/
theorem holeValue_topF (M : Mat Bool 2) (α β : Fin 2 → Bool) :
    holeValue topF M α β = if α 0 = α 1 then ∑ c, M ![c, c] β else 0 := by
  show cf (List.ofFn α) (wordOp lab
    (([(0, Sum.inl false), (0, Sum.inl true)] : List (Slice (Mat Bool))) ++
      [((0, Sum.inr ⟨2, M⟩) : Slice (Mat Bool))]) (wd (List.ofFn β))) = _
  simp only [List.cons_append, List.nil_append, wordOp_cons, wordOp_nil, LinearMap.comp_id,
    LinearMap.comp_apply]
  rw [show List.ofFn β = [β 0, β 1] by simp, show List.ofFn α = [α 0, α 1] by simp,
    show β = ![β 0, β 1] from List.ofFn_inj.1 (by simp)]
  cases α 0 <;> cases α 1 <;> cases β 0 <;> cases β 1 <;>
    simp [sliceOp_cup, sliceOp_cap, sliceOp_box, locAt_wd, cupOp_wd_nil, wd_mul_wd, matOp_wd_pair,
      capOp_wd_pair_eq, cf_wd, cf_add, cf_smul, add_mul, mul_add]

private theorem sum_fun_three (g : (Fin 3 → Bool) → ℂ) :
    ∑ γ, g γ = ∑ a, ∑ b, ∑ c, g ![a, b, c] := by
  rw [← (Fin.consEquiv fun _ : Fin 3 => Bool).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- `ρ` of `[3]` sends the points `1, …, 6` of the hole, read clockwise from the left edge, to
`3, 4, 5, 6, 1, 2`. -/
theorem holeValue_rhoThree (M : Mat Bool 3) (α β : Fin 3 → Bool) :
    holeValue rhoThree M α β = M ![α 2, β 2, β 1] ![α 1, α 0, β 0] := by
  let τ : ∀ k, (Mat Bool k) → Mat Bool k := fun _ x => x
  show cf (List.ofFn α) (wordOp τ
    (([(3, Sum.inl true), (4, Sum.inl true)] : List (Slice (Mat Bool))) ++
      ((2, Sum.inr ⟨3, M⟩) : Slice (Mat Bool)) :: [(1, Sum.inl false), (0, Sum.inl false)])
        (wd (List.ofFn β))) = _
  simp only [List.cons_append, List.nil_append, wordOp_cons, wordOp_nil, LinearMap.comp_id,
    LinearMap.comp_apply]
  rw [show List.ofFn β = [] ++ [β 0, β 1, β 2] by simp, sliceOp_cup_wd τ (i := 0) rfl,
    show List.ofFn α = [α 0, α 1, α 2] by simp]
  simp only [map_sum, cf_sum]
  have key : ∀ e f : Bool, cf [α 0, α 1, α 2] (sliceOp τ (3, Sum.inl true)
    (sliceOp τ (4, Sum.inl true)
      (sliceOp τ (2, Sum.inr ⟨3, M⟩) (wd ([e, f] ++ [f, e, β 0] ++ [β 1, β 2]))))) =
      if α 0 = e then if α 1 = f then M ![α 2, β 2, β 1] ![f, e, β 0] else 0 else 0 := by
    intro e f
    rw [show ([f, e, β 0] : List Bool) = List.ofFn ![f, e, β 0] by simp,
      sliceOp_box_wd τ (i := 2) rfl M _ [β 1, β 2]]
    simp only [map_sum, cf_sum, map_smul, cf_smul]
    rw [sum_fun_three]
    have hterm : ∀ a b c : Bool, cf [α 0, α 1, α 2] (sliceOp τ (3, Sum.inl true)
        (sliceOp τ (4, Sum.inl true) (wd ([e, f] ++ List.ofFn ![a, b, c] ++ [β 1, β 2])))) =
        if c = β 1 then if b = β 2 then if a = α 2 then
          (if α 0 = e then if α 1 = f then 1 else 0 else 0 : ℂ) else 0 else 0 else 0 := by
      intro a b c
      rw [show ([e, f] ++ List.ofFn ![a, b, c] ++ [β 1, β 2] : List Bool) =
        [e, f, a, b] ++ [c, β 1] ++ [β 2] by simp, sliceOp_cap_wd τ (i := 4) rfl c (β 1) [β 2]]
      by_cases hc : c = β 1
      · rw [if_pos hc, if_pos hc, show ([e, f, a, b] ++ [β 2] : List Bool) =
          [e, f, a] ++ [b, β 2] ++ [] by simp, sliceOp_cap_wd τ (i := 3) rfl b (β 2) []]
        by_cases hb : b = β 2
        · rw [if_pos hb, if_pos hb, cf_wd]
          simp only [List.append_nil, List.cons.injEq, and_true]
          split_ifs <;> simp_all
        · rw [if_neg hb, if_neg hb, cf_zero]
      · rw [if_neg hc, if_neg hc, map_zero, cf_zero]
    simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, τ]
  have hcup : ∀ e : Bool, sliceOp τ (1, Sum.inl false) (wd ([] ++ [e, e] ++ [β 0, β 1, β 2])) =
      ∑ f, wd ([e, f] ++ [f, e, β 0] ++ [β 1, β 2]) := by
    intro e
    rw [show ([] ++ [e, e] ++ [β 0, β 1, β 2] : List Bool) = [e] ++ [e, β 0, β 1, β 2] by simp,
      sliceOp_cup_wd τ (i := 1) rfl]
    simp
  simp only [hcup, map_sum, cf_sum, key, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- The last-point closure followed by its reflection is `F_2`: `ε* ε = F`. -/
theorem isIsotopic_adjoint_comp_closeTwo : (closeTwo.adjoint.comp closeTwo).IsIsotopic sideF := by
  let M : AnnularTLTangle (.marked 2) (.marked 2) :=
    { left := 0, right := 2, above := [(1, true)], below := [(1, false), (1, true), (2, false)],
      above_valid := by decide, below_valid := by decide, shade_left := rfl }
  refine Relation.EqvGen.trans _ M _ (Relation.EqvGen.rel _ _ ?_) (Relation.EqvGen.rel _ _ ?_)
  · exact ⟨[], [Slice.cap 1, ((0 : ℕ), Sum.inr ⟨2, none⟩), Slice.cup 1, Slice.cap 1, Slice.cup 2],
      [Slice.cap 2, Slice.cup 1], [], rfl, rfl, Or.inl ⟨⟨1, Or.inr rfl⟩, rfl⟩⟩
  · exact ⟨[Slice.cap 1, ((0 : ℕ), Sum.inr ⟨2, none⟩), Slice.cup 1], [],
      [Slice.cap 1, Slice.cup 2], [], rfl, rfl, Or.inl ⟨⟨1, Or.inl rfl⟩, rfl⟩⟩

/-- The closure after the adjoined string, `ε ε*`, is the radial tangle with one circle beside
the hole, which can be removed. -/
theorem isIsotopic_comp_adjoint_closeTwo :
    (closeTwo.comp closeTwo.adjoint).IsIsotopic circleBeside ∧
      circleBelowRight.IsCircleRemoval (AnnularTLTangle.id (.marked 1)) := by
  let h : Slice (Holed fun _ => Empty) := ((0 : ℕ), Sum.inr ⟨1, none⟩)
  let M : AnnularTLTangle (.marked 1) (.marked 1) :=
    { left := 0, right := 2, above := [(1, true)], below := [(1, true), (2, false), (1, false)],
      above_valid := by decide, below_valid := by decide, shade_left := rfl }
  refine ⟨Relation.EqvGen.trans _ M _ (Relation.EqvGen.rel _ _ ?_) (Relation.EqvGen.rel _ _ ?_),
    ⟨[h], [], 1, rfl, rfl⟩⟩
  · exact ⟨[Slice.cap 1], [h, Slice.cap 1, Slice.cup 2, Slice.cup 1],
      [Slice.cap 2, Slice.cup 1], [], rfl, rfl, Or.inl ⟨⟨1, Or.inr rfl⟩, rfl⟩⟩
  · exact ⟨[Slice.cap 1, h], [Slice.cup 1], [Slice.cap 1, Slice.cup 2], [], rfl, rfl,
      Or.inl ⟨⟨1, Or.inl rfl⟩, rfl⟩⟩

/-- `F_2* = F_2`. -/
theorem isIsotopic_adjoint_sideF : sideF.adjoint.IsIsotopic sideF := by
  let h : Slice (Holed fun _ => Empty) := ((0 : ℕ), Sum.inr ⟨2, none⟩)
  let A : AnnularTLTangle (.marked 2) (.marked 2) :=
    { left := 0, right := 2, above := [(2, true), (1, false), (1, true)],
      below := [(1, true), (3, false), (2, false)],
      above_valid := by decide, below_valid := by decide, shade_left := rfl }
  let B : AnnularTLTangle (.marked 2) (.marked 2) :=
    { left := 0, right := 2, above := [(1, true)], below := [(1, true), (3, false), (2, false)],
      above_valid := by decide, below_valid := by decide, shade_left := rfl }
  let C : AnnularTLTangle (.marked 2) (.marked 2) :=
    { left := 0, right := 2, above := [(1, true)], below := [(1, false), (1, true), (2, false)],
      above_valid := by decide, below_valid := by decide, shade_left := rfl }
  refine Relation.EqvGen.trans _ A _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_))
    (Relation.EqvGen.trans _ B _ (Relation.EqvGen.rel _ _ ?_) (Relation.EqvGen.trans _ C _
      (Relation.EqvGen.rel _ _ ?_) (Relation.EqvGen.rel _ _ ?_)))
  · exact ⟨[Slice.cap 2], [h, Slice.cap 1, Slice.cup 3, Slice.cup 2],
      [Slice.cup 1, Slice.cap 1], [Slice.cap 3, Slice.cup 1], rfl, rfl,
      Or.inr (Or.inl ⟨Slice.cup 1, Sum.inl true, 0, rfl, rfl⟩)⟩
  · exact ⟨[], [Slice.cap 1, h, Slice.cap 1, Slice.cup 3, Slice.cup 2],
      [Slice.cap 2, Slice.cup 1], [], rfl, rfl, Or.inl ⟨⟨1, Or.inr rfl⟩, rfl⟩⟩
  · exact ⟨[Slice.cap 1, h], [Slice.cup 2],
      [Slice.cap 1, Slice.cup 3], [Slice.cup 1, Slice.cap 1], rfl, rfl,
      Or.inr (Or.inl ⟨Slice.cap 1, Sum.inl false, 0, rfl, rfl⟩)⟩
  · exact ⟨[Slice.cap 1, h, Slice.cup 1], [], [Slice.cap 1, Slice.cup 2], [], rfl, rfl,
      Or.inl ⟨⟨1, Or.inl rfl⟩, rfl⟩⟩

/-- The rotation `ρ` of `[2]` turned inside out is the inverse rotation: glued together they are
isotopic to the radial tangle, with no full turn left. -/
theorem isIsotopic_adjoint_comp_rhoTwo :
    (rhoTwo.adjoint.comp rhoTwo).IsIsotopic (AnnularTLTangle.id (.marked 2)) := by
  let h : ℕ → Slice (Holed fun _ => Empty) := fun i => (i, Sum.inr ⟨2, none⟩)
  let A : AnnularTLTangle (.marked 2) (.marked 2) :=
    { left := 4, right := 4, above := [(0, true), (1, true), (4, true), (5, true)],
      below := [(7, false), (6, false), (3, false), (2, false)],
      above_valid := by decide, below_valid := by decide, shade_left := rfl }
  let B : AnnularTLTangle (.marked 2) (.marked 2) :=
    { left := 4, right := 2, above := [(0, true), (1, true), (4, true), (5, true), (7, false)],
      below := [(6, false), (3, false), (2, false)],
      above_valid := by decide, below_valid := by decide, shade_left := rfl }
  let C : AnnularTLTangle (.marked 2) (.marked 2) :=
    { left := 4, right := 0,
      above := [(0, true), (1, true), (4, true), (5, true), (7, false), (6, false)],
      below := [(3, false), (2, false)],
      above_valid := by decide, below_valid := by decide, shade_left := rfl }
  let D : AnnularTLTangle (.marked 2) (.marked 2) :=
    { left := 4, right := 0, above := [(0, true), (1, true)], below := [(3, false), (2, false)],
      above_valid := by decide, below_valid := by decide, shade_left := rfl }
  let E : AnnularTLTangle (.marked 2) (.marked 2) :=
    { left := 2, right := 0, above := [(0, true)], below := [(1, true), (3, false), (2, false)],
      above_valid := by decide, below_valid := by decide, shade_left := rfl }
  let F : AnnularTLTangle (.marked 2) (.marked 2) :=
    { left := 0, right := 0, above := [],
      below := [(0, true), (1, true), (3, false), (2, false)],
      above_valid := by decide, below_valid := by decide, shade_left := rfl }
  have h₁ : (rhoTwo.adjoint.comp rhoTwo).IsIsotopic A :=
    FurtherTheory.isIsotopic_of_above_below rfl rfl
      (isotopic_of_runMoves [.down 3, .down 2, .down 4, .down 3, .up 1, .del 0, .del 0]
        (rhoTwo.adjoint.comp rhoTwo).above_valid (by decide))
      (isotopic_of_runMoves [.up 3, .del 2, .del 2, .down 1, .down 0, .down 2, .down 1]
        (rhoTwo.adjoint.comp rhoTwo).below_valid (by decide))
  have h₂ : C.IsIsotopic D := FurtherTheory.isIsotopic_of_above_below rfl rfl
    (isotopic_of_runMoves [.down 3, .del 2, .del 2] C.above_valid (by decide))
    (Relation.EqvGen.refl _)
  have h₃ : F.IsIsotopic (AnnularTLTangle.id (.marked 2)) :=
    FurtherTheory.isIsotopic_of_above_below rfl rfl (Relation.EqvGen.refl _)
      (isotopic_of_runMoves [.down 1, .del 0, .del 0] F.below_valid (by decide))
  have hAB : A.IsIsotopyMove B := ⟨[Slice.cap 0, Slice.cap 1, Slice.cap 4, Slice.cap 5],
    [Slice.cup 6, Slice.cup 3, Slice.cup 2], [h 4, Slice.cup 7], [Slice.cup 7, h 4], rfl, rfl,
    Or.inr (Or.inl ⟨h 4, Sum.inl false, 1, rfl, rfl⟩)⟩
  have hBC : B.IsIsotopyMove C :=
    ⟨[Slice.cap 0, Slice.cap 1, Slice.cap 4, Slice.cap 5, Slice.cup 7],
      [Slice.cup 3, Slice.cup 2], [h 4, Slice.cup 6], [Slice.cup 6, h 4], rfl, rfl,
      Or.inr (Or.inl ⟨h 4, Sum.inl false, 0, rfl, rfl⟩)⟩
  have hDE : D.IsIsotopyMove E := ⟨[Slice.cap 0], [Slice.cup 3, Slice.cup 2],
    [Slice.cap 1, h 4], [h 2, Slice.cap 1], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.cap 1, Sum.inr ⟨2, none⟩, 1, rfl, rfl⟩)⟩
  have hEF : E.IsIsotopyMove F := ⟨[], [Slice.cap 1, Slice.cup 3, Slice.cup 2],
    [Slice.cap 0, h 2], [h 0, Slice.cap 0], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.cap 0, Sum.inr ⟨2, none⟩, 0, rfl, rfl⟩)⟩
  exact h₁.trans _ _ _ (.trans _ _ _ (.rel _ _ hAB) (.trans _ _ _ (.rel _ _ hBC)
    (.trans _ _ _ h₂ (.trans _ _ _ (.rel _ _ hDE) (.trans _ _ _ (.rel _ _ hEF) h₃)))))

/-- Two rotations of `[2]` move every point one full turn on, which tensors do not see. -/
theorem holeValue_rhoTwo_twice (M : Mat Bool (ShadedObj.marked 2).weight) :
    holeValue rhoTwo (holeValue rhoTwo M) = M := by
  funext α β
  refine (holeValue_rhoTwo _ α β).trans ((holeValue_rhoTwo M _ _).trans ?_)
  exact congrArg₂ M (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl)

/-- The number of through strings does not grow under gluing: the rotation of `[2]`, with four
through strings, is no composite through `[1]`, while `F_2` is one. -/
theorem not_isIsotopic_rhoTwo_comp (S : AnnularTLTangle (.marked 1) (.marked 2))
    (U : AnnularTLTangle (.marked 2) (.marked 1)) : ¬ rhoTwo.IsIsotopic (S.comp U) := by
  intro h
  have hadd : ∀ M M', holeValue U (M + M') = holeValue U M + holeValue U M' := fun M M' =>
    (congrArg (holeValue U) (congrArg (M + ·) (one_smul ℂ M').symm)).trans
      ((holeValue_linear U M M' 1).trans (congrArg (holeValue U M + ·) (one_smul ℂ _)))
  have h0 : holeValue U 0 = 0 := by
    have := hadd 0 0
    rwa [add_zero, left_eq_add] at this
  have hsmul : ∀ (c : ℂ) M, holeValue U (c • M) = c • holeValue U M := fun c M => by
    have := holeValue_linear U 0 M c
    rwa [zero_add, h0, zero_add] at this
  let lin : Mat Bool (ShadedObj.marked 2).weight →ₗ[ℂ] Mat Bool (ShadedObj.marked 1).weight :=
    IsLinearMap.mk' (holeValue U) ⟨hadd, hsmul⟩
  have hne : LinearMap.ker lin ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    simp [Module.finrank_matrix, show (ShadedObj.marked 2).weight = 2 from rfl,
      show (ShadedObj.marked 1).weight = 1 from rfl]
  obtain ⟨M, hM, hM0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hM' : holeValue U M = 0 := LinearMap.mem_ker.1 hM
  have key : ∀ N, holeValue rhoTwo N = holeValue S (holeValue U N) := by
    intro N
    have e := congrArg (Tensor.eval lab)
      ((insert_eq_of_isIsotopic h (TangleB.box (L := Mat Bool) N)).trans (insert_comp S U _))
    have e2 := (eval_insert rhoTwo _).symm.trans (e.trans (eval_insert S _))
    exact (congrArg (holeValue rhoTwo) (Tensor.eval_box lab N)).symm.trans
      ((e2.trans (congrArg (holeValue S) (eval_insert U _))).trans
        (congrArg (fun z => holeValue S (holeValue U z)) (Tensor.eval_box lab N)))
  have e1 : holeValue rhoTwo M = holeValue rhoTwo 0 := by rw [key, key, hM', h0]
  exact hM0 (((holeValue_rhoTwo_twice M).symm.trans (congrArg (holeValue rhoTwo) e1)).trans
    (holeValue_rhoTwo_twice 0))

/-- A matrix is unchanged by the exchange of the two colours. -/
def IsSwapInvariant {k : ℕ} (M : Mat Bool k) : Prop :=
  ∀ α β, M (fun i => !α i) (fun i => !β i) = M α β

/-- Annular tangles keep invariance under the exchange of colours. -/
theorem isSwapInvariant_holeValue {a b : ShadedObj} (T : AnnularTLTangle a b)
    {M : Mat Bool a.weight} (hM : IsSwapInvariant M) : IsSwapInvariant (holeValue T M) := by
  intro α β
  refine toMat_wordOp_perm (Function.Involutive.toPerm _ Bool.not_not) _ (fun i k y hy => ?_) α β
  rcases List.mem_append.1 hy with h | h
  · obtain ⟨g, -, hg⟩ := List.mem_map.1 h
    exact absurd (congrArg Prod.snd hg) Sum.inl_ne_inr
  · rcases List.mem_cons.1 h with h | h
    · obtain ⟨-, h'⟩ := Prod.mk.inj h
      obtain ⟨rfl, h''⟩ := Sigma.mk.inj (Sum.inr.inj h')
      obtain rfl := eq_of_heq h''
      exact fun α β => hM α β
    · obtain ⟨g, -, hg⟩ := List.mem_map.1 h
      exact absurd (congrArg Prod.snd hg) Sum.inl_ne_inr

/-- The tensors on two colours that the exchange of the colours leaves unchanged. -/
noncomputable def swapInvariant (a : ShadedObj) :
    Submodule ℂ ((tensor ℂ Bool).levelSpace a) where
  carrier := {x | IsSwapInvariant (x.1 : Mat Bool (levelIndex a))}
  add_mem' := fun {_ _} hx hy α β => congrArg₂ (· + ·) (hx α β) (hy α β)
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hx α β => congrArg (c • ·) (hx α β)

/-- The value of a combination of tangles, whatever the outer shading. -/
noncomputable def combValue (a : ShadedObj) :
    MonoidAlgebra ℂ (TangleB (Mat Bool) (markShade a) a.weight a.weight) →ₐ[ℂ]
      Mat Bool a.weight :=
  MonoidAlgebra.lift ℂ (Mat Bool a.weight) _ (Tensor.evalHom lab (markShade a) a.weight)

/-- Inserting a combination gives the value of the hole on the value of the combination. -/
theorem combValue_mapDomain {a b : ShadedObj} (T : AnnularTLTangle a b)
    (y : MonoidAlgebra ℂ (TangleB (Mat Bool) (markShade a) a.weight a.weight)) :
    combValue b (MonoidAlgebra.mapDomain T.insert y) = holeValue T (combValue a y) := by
  have hadd : ∀ M M', holeValue T (M + M') = holeValue T M + holeValue T M' := fun M M' => by
    simpa using holeValue_linear T M M' 1
  have h0 : holeValue T 0 = 0 := by simpa using hadd 0 0
  have hsmul : ∀ (c : ℂ) M, holeValue T (c • M) = c • holeValue T M := fun c M => by
    simpa [h0] using holeValue_linear T 0 M c
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, map_zero, h0]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hadd, hf, hg]
  | single X r =>
    rw [MonoidAlgebra.mapDomain_single, combValue, combValue, MonoidAlgebra.lift_single,
      MonoidAlgebra.lift_single, hsmul]
    exact congrArg (r • ·) (eval_insert T X)

/-- Scalars are invariant. -/
theorem isSwapInvariant_algebraMap (k : ℕ) (c : ℂ) :
    IsSwapInvariant (algebraMap ℂ (Mat Bool k) c) := by
  intro α β
  rw [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
  refine if_congr ⟨fun h => funext fun i => ?_, fun h => h ▸ rfl⟩ rfl rfl
  exact Bool.not_inj (congrFun h i)

/-- The invariant tensors form a submodule. -/
theorem isAnnularSubmodule_swapInvariant :
    (tensor ℂ Bool).IsAnnularSubmodule swapInvariant := by
  intro a b T x hx
  have hin : IsSwapInvariant (combValue a ((tensor ℂ Bool).levelLift x)) := by
    rcases a with s | k
    · intro α β
      exact congrArg₂ _ (funext fun i => i.elim0) (funext fun i => i.elim0)
    · have e := (tensor ℂ Bool).levelMap_levelLift x (q := fun _ => True)
      change IsSwapInvariant (x.1 : Mat Bool (k : ℕ)) at hx
      rw [← e] at hx
      exact hx
  have hout : IsSwapInvariant
      (combValue b (MonoidAlgebra.mapDomain T.insert ((tensor ℂ Bool).levelLift x))) := by
    rw [combValue_mapDomain]
    exact isSwapInvariant_holeValue T hin
  rcases b with (_ | _) | k
  · exact hout
  · let z : Mat Bool 1 := ((tensor ℂ Bool).annularMap T x).1
    have hm : z ∈ (tensor ℂ Bool).straight 1 1 :=
      (mem_levelSpace_empty_true_iff (tensor_isPlanar ℂ Bool) z).1
        ((tensor ℂ Bool).annularMap T x).2
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1
      (IsPlanar.straight_one_one (tensor_isPlanar ℂ Bool) ▸ hm)
    intro α β
    exact (congrFun (congrFun hc.symm _) _).trans
      ((isSwapInvariant_algebraMap 1 c α β).trans (congrFun (congrFun hc α) β))
  · exact hout

/-- The planar algebra of tensors on two colours is not an irreducible submodule of itself. -/
theorem tensor_bool_not_irreducible :
    ¬ (tensor ℂ Bool).IsIrreducibleAnnularSubmodule
      (fun a => (⊤ : Submodule ℂ ((tensor ℂ Bool).levelSpace a))) := by
  intro h
  have mem : ∀ M : Mat Bool (levelIndex (.marked 1)),
      M ∈ (tensor ℂ Bool).levelSpace (.marked 1) := fun M =>
    (levelSpace_marked (tensor ℂ Bool) 1).symm ▸ Submodule.mem_top
  rcases h.2.2 swapInvariant isAnnularSubmodule_swapInvariant (fun _ => le_top) with h0 | h1
  · have hone : (⟨1, mem 1⟩ : (tensor ℂ Bool).levelSpace (.marked 1)) ∈
        swapInvariant (.marked 1) := fun α β => by
      have h := isSwapInvariant_algebraMap 1 1 α β
      rw [map_one] at h
      exact h
    rw [h0, Submodule.mem_bot] at hone
    have e := congrFun (congrFun (congrArg Subtype.val hone) fun _ => false) fun _ => false
    exact one_ne_zero ((Matrix.one_apply_eq (fun _ : Fin 1 => false)).symm.trans e)
  · let M : Mat Bool 1 := Matrix.single (fun _ => false) (fun _ => false) 1
    have hM : (⟨M, mem M⟩ : (tensor ℂ Bool).levelSpace (.marked 1)) ∈
        swapInvariant (.marked 1) := by rw [h1]; exact Submodule.mem_top
    have e : M (fun _ => !false) (fun _ => !false) = M (fun _ => false) (fun _ => false) :=
      hM (fun _ => false) (fun _ => false)
    have hne : (fun _ : Fin 1 => false) ≠ fun _ => !false := fun h => by simpa using congrFun h 0
    simp [M, Matrix.single] at e
    exact hne (by simpa using e)

/-- The unit of the level zero of the tensors, at the unshaded empty boundary. -/
noncomputable def vacuum : (tensor ℂ Bool).levelSpace (.empty false) :=
  ⟨1, (levelSpace_empty_false (tensor ℂ Bool)).symm ▸ Submodule.mem_top⟩

/-- The submodule generated by the unit: the Temperley–Lieb part of the tensors. -/
noncomputable def vacuumSubmodule (a : ShadedObj) :
    Submodule ℂ ((tensor ℂ Bool).levelSpace a) :=
  Submodule.span ℂ {z | ∃ T : AnnularTLTangle (.empty false) a,
    z = (tensor ℂ Bool).annularMap T vacuum}

theorem isAnnularSubmodule_vacuumSubmodule :
    (tensor ℂ Bool).IsAnnularSubmodule vacuumSubmodule := by
  intro a b S x hx
  have hlin := Presentation.isLinearMap_annularMap (tensor ℂ Bool) S
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, rfl⟩ := hx
    exact Submodule.subset_span
      ⟨S.comp T, (annularMap_comp (tensor ℂ Bool) S T vacuum).symm⟩
  | zero => rw [hlin.map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [hlin.map_add]; exact add_mem hy hz
  | smul r y _ hy => rw [hlin.map_smul]; exact Submodule.smul_mem _ r hy

/-- The Temperley–Lieb part of the tensors on two colours is irreducible. -/
theorem vacuumSubmodule_isIrreducible :
    (tensor ℂ Bool).IsIrreducibleAnnularSubmodule vacuumSubmodule := by
  have hc := StarSanity.tensor_isCStar ℂ Bool
  have hs := tensor_isSpherical ℂ Bool
  have hvac : vacuum ≠ 0 := fun e =>
    one_ne_zero (α := Mat Bool 0) (congrArg Subtype.val e)
  refine ⟨isAnnularSubmodule_vacuumSubmodule, ⟨.empty false, fun h => hvac ?_⟩, fun U hU hle => ?_⟩
  · have hm : vacuum ∈ vacuumSubmodule (.empty false) :=
      Submodule.subset_span
        ⟨AnnularTLTangle.id _, (annularMap_id (tensor ℂ Bool) (.empty false) vacuum).symm⟩
    rw [h] at hm
    exact (Submodule.mem_bot ℂ).1 hm
  by_cases h0 : ∀ a, U a = ⊥
  · exact Or.inl h0
  obtain ⟨a, ha⟩ := not_forall.1 h0
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 ha
  obtain ⟨T, hT⟩ : ∃ T : AnnularTLTangle (.empty false) a,
      (tensor ℂ Bool).levelForm ((tensor ℂ Bool).annularMap T vacuum) u ≠ 0 := by
    by_contra hno
    push Not at hno
    have hlin := Presentation.IsCStar.isLinearMap_levelForm hc u
    have hz : ∀ z ∈ vacuumSubmodule a, (tensor ℂ Bool).levelForm z u = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨T, rfl⟩ := hz; exact hno T
      | zero => exact hlin.map_zero
      | add y z _ _ hy hz => rw [hlin.map_add, hy, hz, add_zero]
      | smul r y _ hy => rw [hlin.map_smul, hy, smul_zero]
    obtain ⟨r, hr, e⟩ := Presentation.IsCStar.levelForm_pos hc u hu0
    rw [hz u (hle a hu)] at e
    exact hr.ne' (Complex.ofReal_eq_zero.1 e.symm)
  rw [tensor_levelForm_annularMap] at hT
  set y := (tensor ℂ Bool).annularMap T.adjoint u
  have hy : y ∈ U (.empty false) := hU _ _ hu
  have hy0 : y ≠ 0 := by
    intro e
    apply hT
    rw [e, Presentation.IsCStar.levelForm_conj hc 0 vacuum,
      (Presentation.IsCStar.isLinearMap_levelForm hc vacuum).map_zero, star_zero]
  obtain ⟨c, hc'⟩ := exists_smul_eq_of_finrank_eq_one
    (Presentation.IsPlanar.finrank_levelSpace_empty (tensor_isPlanar ℂ Bool) false) hy0 vacuum
  have hv : vacuum ∈ U (.empty false) := hc' ▸ (U _).smul_mem c hy
  refine Or.inr (funext fun b => le_antisymm (hle b) (Submodule.span_le.2 ?_))
  rintro z ⟨S, rfl⟩
  exact hU S _ hv

/-- The Temperley–Lieb part of the tensors on two colours is not everything. -/
theorem vacuumSubmodule_ne_top : vacuumSubmodule (.marked 1) ≠ ⊤ := by
  intro h
  have hle : vacuumSubmodule (.marked 1) ≤ swapInvariant (.marked 1) := by
    refine Submodule.span_le.2 ?_
    rintro z ⟨T, rfl⟩
    exact isAnnularSubmodule_swapInvariant T vacuum
      (fun α β => congrArg₂ _ (funext fun i => i.elim0) (funext fun i => i.elim0))
  let M : Mat Bool 1 := Matrix.single (fun _ => false) (fun _ => false) 1
  have hM : (⟨M, (levelSpace_marked (tensor ℂ Bool) 1).symm ▸ Submodule.mem_top⟩ :
      (tensor ℂ Bool).levelSpace (.marked 1)) ∈ swapInvariant (.marked 1) :=
    hle (h ▸ Submodule.mem_top)
  have e : M (fun _ => !false) (fun _ => !false) = M (fun _ => false) (fun _ => false) :=
    hM (fun _ => false) (fun _ => false)
  have hne : (fun _ : Fin 1 => false) ≠ fun _ => !false := fun h => by simpa using congrFun h 0
  simp [M, Matrix.single] at e
  exact hne (by simpa using e)

/-- The presentation by tensors on two colours is not an irreducible submodule of itself. -/
theorem ofTensor_bool_not_irreducible :
    ¬ (Presentation.ofTensor ℂ Bool).IsIrreducibleAnnularSubmodule
      (fun a => (⊤ : Submodule ℂ ((Presentation.ofTensor ℂ Bool).levelSpace a))) :=
  tensor_bool_not_irreducible

/-- A matrix that is not a multiple of the unit lies outside the space of closed networks with
shaded outer region. -/
theorem exists_not_mem_levelSpace_empty_true :
    ∃ x, x ∉ (Presentation.ofTensor ℂ Bool).levelSpace (.empty true) := by
  let M : Mat Bool 1 := Matrix.single (fun _ => false) (fun _ => false) 1
  refine ⟨M, fun h => ?_⟩
  have hm : M ∈ (tensor ℂ Bool).straight 1 1 :=
    (mem_levelSpace_empty_true_iff (tensor_isPlanar ℂ Bool) M).1 h
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1
    (IsPlanar.straight_one_one (tensor_isPlanar ℂ Bool) ▸ hm)
  have hi := isSwapInvariant_algebraMap 1 c (fun _ => false) (fun _ => false)
  rw [hc] at hi
  simp [M, Matrix.single] at hi
  exact absurd (congrFun (hi) 0) (by decide)

end Reducible

section Labelled

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- Putting a tangle into the hole between two lists of slices that may have labelled boxes. -/
def inContext {a b : ShadedObj} (u v : List (Slice L)) (p r : ℕ)
    (hu : Valid (markShade b) b.weight u (p + a.weight + r))
    (hv : Valid (markShade b) (p + a.weight + r) v b.weight)
    (hs : shade (markShade b) p = markShade a) :
    TangleB L (markShade a) a.weight a.weight → TangleB L (markShade b) b.weight b.weight :=
  Quot.map
    (fun w => ⟨u ++ w.1.map (Slice.shift p) ++ v,
      (hu.append (Valid.shift (hs.symm ▸ w.2) r)).append hv⟩)
    fun _ _ h => ((h.map_shift p).append_left _).append_right _

/-- A submodule of a planar algebra as a module over itself: the family is carried into itself by
every annular tangle, labelled boxes beside the hole allowed. -/
def IsLabelledInvariant (Φ : Presentation K L P incl)
    (W : ∀ a, Submodule K (Φ.levelSpace a)) : Prop :=
  ∀ (a b : ShadedObj) (u v : List (Slice L)) (p r : ℕ)
    (hu : Valid (markShade b) b.weight u (p + a.weight + r))
    (hv : Valid (markShade b) (p + a.weight + r) v b.weight)
    (hs : shade (markShade b) p = markShade a)
    (y : MonoidAlgebra K (TangleB L (markShade a) a.weight a.weight)),
    (⟨Φ.levelMap a y, Φ.levelMap_mem a y⟩ : Φ.levelSpace a) ∈ W a →
      (⟨Φ.levelMap b (MonoidAlgebra.mapDomain (inContext u v p r hu hv hs) y),
        Φ.levelMap_mem b _⟩ : Φ.levelSpace b) ∈ W b

/-- A family invariant under all labelled annular tangles is a submodule for annular
Temperley–Lieb. -/
theorem IsLabelledInvariant.isAnnularSubmodule {Φ : Presentation K L P incl}
    {W : ∀ a, Submodule K (Φ.levelSpace a)} (h : IsLabelledInvariant Φ W) :
    Φ.IsAnnularSubmodule W := by
  intro a b T x hx
  have e : (⟨Φ.levelMap a (Φ.levelLift x), Φ.levelMap_mem a _⟩ : Φ.levelSpace a) = x :=
    Subtype.ext (Φ.levelMap_levelLift x)
  exact h a b (plainWord T.above) (plainWord T.below) T.left T.right (T.above_valid.valid _)
    (T.below_valid.valid _) T.shade_left (Φ.levelLift x) (e.symm ▸ hx)

/-- Without labels a list of slices is a list of cups and caps. -/
theorem exists_plainWord_eq [∀ k, IsEmpty (L k)] :
    ∀ {s : Bool} {a b : ℕ} (u : List (Slice L)), Valid s a u b →
      ∃ w, PlainValid a w b ∧ (plainWord w : List (Slice L)) = u
  | _, _, _, [], h => ⟨[], h, rfl⟩
  | s, a, b, (i, Sum.inl false) :: u, h => by
    obtain ⟨w, hw, e⟩ := exists_plainWord_eq u h.2
    exact ⟨(i, false) :: w, ⟨h.1, hw⟩, congrArg ((i, Sum.inl false) :: ·) e⟩
  | s, a, b, (i, Sum.inl true) :: u, h => by
    obtain ⟨w, hw, e⟩ := exists_plainWord_eq u h.2
    exact ⟨(i, true) :: w, ⟨h.1, hw⟩, congrArg ((i, Sum.inl true) :: ·) e⟩
  | _, _, _, (_, Sum.inr x) :: _, _ => isEmptyElim x.2

/-- Without labels, as for Temperley–Lieb, the submodules for annular Temperley–Lieb are the
submodules of the planar algebra. -/
theorem isAnnularSubmodule_iff_isLabelledInvariant [∀ k, IsEmpty (L k)]
    {Φ : Presentation K L P incl} {W : ∀ a, Submodule K (Φ.levelSpace a)} :
    Φ.IsAnnularSubmodule W ↔ IsLabelledInvariant Φ W := by
  refine ⟨fun h a b u v p r hu hv hs y hy => ?_, IsLabelledInvariant.isAnnularSubmodule⟩
  obtain ⟨u₀, hu₀, rfl⟩ := exists_plainWord_eq u hu
  obtain ⟨v₀, hv₀, rfl⟩ := exists_plainWord_eq v hv
  have e : Φ.annularMap ⟨p, r, u₀, v₀, hu₀, hv₀, hs⟩ ⟨Φ.levelMap a y, Φ.levelMap_mem a y⟩ =
      ⟨Φ.levelMap b (MonoidAlgebra.mapDomain (inContext _ _ p r hu hv hs) y),
        Φ.levelMap_mem b _⟩ :=
    Subtype.ext (annularMap_levelMap Φ ⟨p, r, u₀, v₀, hu₀, hv₀, hs⟩ y)
  exact e ▸ h _ _ hy

/-- Without labels, irreducible for annular Temperley–Lieb means irreducible as a module over the
planar algebra. -/
theorem isIrreducibleAnnularSubmodule_iff_labelled [∀ k, IsEmpty (L k)]
    {Φ : Presentation K L P incl} {W : ∀ a, Submodule K (Φ.levelSpace a)} :
    Φ.IsIrreducibleAnnularSubmodule W ↔ IsLabelledInvariant Φ W ∧ (∃ a, W a ≠ ⊥) ∧
      ∀ U : ∀ a, Submodule K (Φ.levelSpace a), IsLabelledInvariant Φ U → (∀ a, U a ≤ W a) →
        (∀ a, U a = ⊥) ∨ U = W := by
  simp only [← isAnnularSubmodule_iff_isLabelledInvariant]
  rfl

end Labelled

section LabelledExample

/-- With labels the two notions differ: the invariant tensors are carried into themselves by the
tangles without labels, but a box with a matrix that is not invariant, above the hole, takes the
unit out of them. -/
theorem not_isLabelledInvariant_swapInvariant :
    ¬ IsLabelledInvariant (tensor ℂ Bool) swapInvariant := by
  intro h
  let M : Mat Bool 1 := Matrix.single (fun _ => false) (fun _ => false) 1
  have hu : Valid (L := Mat Bool) (markShade (.marked 1)) (ShadedObj.marked 1).weight
      [Slice.box 0 M] (0 + (ShadedObj.empty false).weight + 1) :=
    ⟨⟨Nat.le_refl 1, rfl⟩, rfl⟩
  have hy := h (.empty false) (.marked 1) [Slice.box 0 M] [] 0 1 hu rfl rfl
    (MonoidAlgebra.of ℂ _ 1) fun α β =>
      congrArg₂ _ (funext fun i => i.elim0) (funext fun i => i.elim0)
  have e : (tensor ℂ Bool).levelMap (.marked 1) (MonoidAlgebra.mapDomain
      (inContext [Slice.box 0 M] [] 0 1 hu rfl rfl)
        (MonoidAlgebra.of ℂ (TangleB (Mat Bool) (markShade (.empty false))
          (ShadedObj.empty false).weight (ShadedObj.empty false).weight) 1)) = M := by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    exact tensor_toFun_box ℂ Bool M
  have hM : IsSwapInvariant M := e ▸ hy
  have hi := hM (fun _ => false) (fun _ => false)
  simp [M, Matrix.single] at hi
  exact absurd (congrFun hi 0) (by decide)

end LabelledExample

end AnnularTLSanity

end PlanarAlgebraB
