/-
Tests for the combinatorial Kontsevich integral of parenthesised tangles.
-/
import Canon.Kontsevich.Combinatorial.Associator.Sanity
import Canon.Kontsevich.Combinatorial.Integral.Sanity
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.StrandChord.DegreeTwo
import Canon.Lemmas.StrandChord.EvenAssociatorComplex
import Canon.Lemmas.StrandChord.TurnLine
import Canon.Lemmas.StrandChord.GlueSlide
import Canon.Lemmas.StandardForms.AssociatorIndependence.Stack
import Canon.Lemmas.StandardForms.AssociatorIndependence.Walk
import Canon.StandardForms.AssociatorIndependence

/-!
# Tests for the combinatorial Kontsevich integral of parenthesised tangles

The associators: the even ones are the group-like ones without odd part, `Φ_KZ` is one and is not
even, `1` is none.  The space of series: on intervals it is the algebra of the lines, on no
component the scalars, on circles it maps to the series of chord diagrams on circles, and there a
diagram and the diagram with the cut moved are equal.
-/

noncomputable section

namespace StandardForms.AssociatorIndependence.Sanity

open StrandChord ChordDiagram
open StrandChord.CompletedChordAlgebra (rMatrix pull glue permute double delete)
open StrandChord.Diagram (chord)
open Kontsevich (Level ParenthesizedDiagram)
open Kontsevich.ParenthesizedDiagramSanity (x upDown downUp)
open Kontsevich.CombinatorialIntegralSanity (toCircles toCircles_integral injective_place
  mem_walk_componentAt idxOf_map_of_injective
  glue_levelValue integral_nil prod_levelValue_one upUp moveUp idThree closeLines
  closeSeries circleOf mem_circle step)

variable {R : Type*} [CommRing R]

/-! ### Associators -/

/-- An even associator is the same as an associator in the present sense without odd part. -/
theorem isEvenAssociator_iff [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)} :
    IsEvenAssociator R Φ ↔ IsGroupLikeAssociator R Φ ∧ ∀ d : ℕ,
      (-1 : R) ^ d • GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Φ =
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Φ :=
  ⟨fun h => ⟨⟨h.toIsAssociator, h.groupLike, h.hexagon'⟩, h.even⟩,
    fun h => ⟨h.1.toIsAssociator, h.1.groupLike, h.1.hexagon', h.2⟩⟩

/-- Group-likeness, deletion, skew symmetry, the pentagon and both hexagons are all it asks. -/
theorem isGroupLikeAssociator_iff [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)} :
    IsGroupLikeAssociator R Φ ↔ IsAssociator R Φ ∧ StrandChord.IsGroupLike Φ :=
  ⟨fun h => ⟨h.toIsAssociator, h.groupLike⟩, fun h => ⟨h.1, h.2,
    Kontsevich.CombinatorialAssociatorSanity.hexagon'_of_isAssociator h.1⟩⟩

/-- The associator of Knizhnik and Zamolodchikov is one. -/
theorem isGroupLikeAssociator_kzAssociator : IsGroupLikeAssociator ℂ kzAssociator := by
  refine isGroupLikeAssociator_iff.2 ⟨?_, ?_⟩
  · unfold kzAssociator
    rw [evalChords_phi]
    exact isAssociator_kzPhi_chordPart_of (by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [Complex.I_ne_zero])
  · rw [← Kontsevich.CombinatorialAssociatorSanity.associatorOfSeries_kz]
    exact Kontsevich.CombinatorialAssociatorSanity.isGroupLike_associatorOfSeries
      (Associator.isDrinfeldAssociator_phi.rescale _).groupLike

/-- So an associator need not be even. -/
theorem exists_not_even :
    ∃ Φ : CompletedChordAlgebra ℂ (Fin 3), IsGroupLikeAssociator ℂ Φ ∧
      ¬ IsEvenAssociator ℂ Φ :=
  ⟨kzAssociator, isGroupLikeAssociator_kzAssociator,
    Kontsevich.CombinatorialAssociatorSanity.not_isEvenAssociator_kzAssociator⟩

/-- The equations of an associator alone do not make one: a twist of an associator by `1 - u ^ 2`
keeps them and is not group-like. -/
theorem exists_isAssociator_not_groupLike :
    ∃ Φ : CompletedChordAlgebra ℂ (Fin 3), IsAssociator ℂ Φ ∧ ¬ IsGroupLikeAssociator ℂ Φ := by
  obtain ⟨Φ, hΦ, heven, hne⟩ := exists_isAssociator_even_not_primitive
  exact ⟨Φ, hΦ, fun h => hne
    (Kontsevich.CombinatorialAssociatorSanity.comul_component_two_of_isEvenAssociator Φ
      ⟨hΦ, h.groupLike, h.hexagon', heven⟩)⟩

/-- The unit is no associator. -/
theorem not_isGroupLikeAssociator_one :
    ¬ IsGroupLikeAssociator ℚ (1 : CompletedChordAlgebra ℚ (Fin 3)) :=
  fun h => StrandChord.not_isAssociator_one h.toIsAssociator

/-! ### Series on the skeleton -/

/-- Series with the same image in the space differ by relations. -/
theorem mk_eq_mk_iff {a c : ℕ} (x y : CompletedChordAlgebra R (Fin a ⊕ Fin c)) :
    (TangleSeries.mk x : TangleSeries R a c) = TangleSeries.mk y ↔
      x - y ∈ seriesRotationRel R a c :=
  Submodule.Quotient.eq _

/-- On intervals alone nothing but the four-term relations is imposed. -/
theorem mk_bijective_intervals (a : ℕ) :
    Function.Bijective (TangleSeries.mk : CompletedChordAlgebra R (Fin a ⊕ Fin 0) →
      TangleSeries R a 0) := by
  refine ⟨fun x y h => ?_, Submodule.Quotient.mk_surjective _⟩
  have hd := (mk_eq_mk_iff x y).1 h
  simp only [seriesRotationRel, Submodule.mem_iInf, Submodule.mem_comap] at hd
  apply GradedCompletion.ext
  intro d
  have h0 : rotationRel R a 0 d = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨_, j, -, -⟩
    exact j.elim0
  have h1 := hd d
  rw [h0, Submodule.mem_bot, map_sub, sub_eq_zero] at h1
  exact h1

/-- On circles moving the cut past an end point changes nothing. -/
theorem mk_rotate {a c : ℕ} (j : Fin c) (D : Diagram (Fin a ⊕ Fin c))
    (h : (ParenthesizedTangle.rotate D j).degree = D.degree) :
    (TangleSeries.mk (CompletedChordAlgebra.ofDiagram R D) : TangleSeries R a c) =
      TangleSeries.mk (CompletedChordAlgebra.ofDiagram R (ParenthesizedTangle.rotate D j)) := by
  rw [mk_eq_mk_iff]
  simp only [seriesRotationRel, Submodule.mem_iInf, Submodule.mem_comap]
  intro d
  rw [map_sub, CompletedChordAlgebra.component_ofDiagram,
    CompletedChordAlgebra.component_ofDiagram, h]
  split_ifs with hd
  · exact Submodule.subset_span ⟨D, j, hd.symm, rfl⟩
  · rw [sub_zero]
    exact zero_mem _

/-- A chord with both ends on one interval is not zero: there is no one-term relation. -/
theorem mk_chord_ne_zero :
    (TangleSeries.mk (CompletedChordAlgebra.ofDiagram ℚ
      (chord (Sum.inl 0) (Sum.inl 0) : Diagram (Fin 1 ⊕ Fin 0))) : TangleSeries ℚ 1 0) ≠ 0 := by
  intro h
  rw [← map_zero (TangleSeries.mk : _ →ₗ[ℚ] TangleSeries ℚ 1 0)] at h
  have h1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1 ⊕ Fin 0)) 1)
    ((mk_bijective_intervals 1).1 h)
  rw [CompletedChordAlgebra.component_ofDiagram, Diagram.degree_chord, if_pos rfl, map_zero] at h1
  exact ChordAlgebra.of_ne_zero ℚ _ _ h1

/-- The algebra on no strand has no element but the scalars. -/
theorem algebraMap_bijective_fin_zero :
    Function.Bijective (algebraMap R (CompletedChordAlgebra R (Fin 0))) := by
  have hD : ∀ D : Diagram (Fin 0), D = 1 := fun D => Diagram.ext_chords <| by
    rw [Diagram.chords_one]
    refine Finset.eq_empty_of_forall_notMem fun z _ => ?_
    induction z using Sym2.ind with
    | _ x y => exact x.1.elim0
  have hpos : ∀ d, d ≠ 0 → ChordAlgebra.degreePart R (Fin 0) d = ⊥ := fun d hd => by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨D, hdeg, rfl⟩
    exact absurd (hdeg.symm.trans (by rw [hD D]; exact Diagram.degree_one)) hd
  let ε : ChordAlgebra R (Fin 0) →ₐ[R] R := ChordAlgebra.lift R (Fin 0) 1 (by
    rintro x y ⟨D, p, -, -, -, -, -⟩
    exact p.1.elim0)
  refine ⟨fun r s h => ?_, fun x => ?_⟩
  · have h0 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 0)) 0) h
    rw [GradedCompletion.component_algebraMap, GradedCompletion.component_algebraMap, if_pos rfl,
      if_pos rfl] at h0
    simpa using congrArg ε h0
  · obtain ⟨r, hr⟩ : ∃ r : R, algebraMap R (ChordAlgebra R (Fin 0)) r =
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 0)) 0 x := by
      have h := GradedCompletion.component_mem 0 x
      rw [show ChordAlgebra.degreePart R (Fin 0) 0 = R ∙ (1 : ChordAlgebra R (Fin 0)) from by
        refine le_antisymm (Submodule.span_le.2 ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
          SetLike.GradedOne.one_mem)
        rintro _ ⟨D, -, rfl⟩
        rw [hD D, map_one]
        exact Submodule.mem_span_singleton_self _, Submodule.mem_span_singleton] at h
      obtain ⟨r, hr⟩ := h
      exact ⟨r, (Algebra.algebraMap_eq_smul_one r).trans hr⟩
    refine ⟨r, GradedCompletion.ext fun d => ?_⟩
    rw [GradedCompletion.component_algebraMap]
    split_ifs with hd
    · subst hd
      exact hr
    · have h := GradedCompletion.component_mem d x
      rw [hpos d hd, Submodule.mem_bot] at h
      exact h.symm

/-! ### Series on circles -/

/-! ### Examples -/

/-- The word `(- -)`. -/
def downDown : NonAssocWord Bool := .of false * .of false

/-- Two vertical strands, the first upwards, with no level. -/
def idUpDown : TangleDiagram upDown upDown 2 0 where
  slices := []
  joins := rfl
  walk := Sum.elim ![[(0, 0)], [(0, 1)]] Fin.elim0
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- A crossing of two upward strands. -/
def crossUp (b : Bool) : TangleDiagram upUp upUp 2 0 where
  slices := [⟨.crossing b x 0 (hi := by decide), upUp, upUp, rfl, rfl, by revert b; decide⟩]
  joins := rfl
  walk := Sum.elim ![[(1, 0), (0, 1)], [(1, 1), (0, 0)]] Fin.elim0
  exhausts := by revert b; decide
  arc_chain := by revert b; decide
  arc_starts := by revert b; decide
  arc_stops := by revert b; decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- A crossing of an upward and a downward strand, each in its direction. -/
def crossUpDown (b : Bool) : TangleDiagram upDown downUp 2 0 where
  slices := [⟨.crossing b x 0 (hi := by decide), upDown, downUp, rfl, rfl, by revert b; decide⟩]
  joins := rfl
  walk := Sum.elim ![[(1, 1), (0, 0)], [(0, 1), (1, 0)]] Fin.elim0
  exhausts := by revert b; decide
  arc_chain := by revert b; decide
  arc_starts := by revert b; decide
  arc_stops := by revert b; decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- A maximum: one arc with both ends on the bottom line, entered at its upward end. -/
def capArc : TangleDiagram 1 upDown 1 0 where
  slices := [⟨.cap x 0 (hi := by decide), 1, upDown, rfl, rfl, by decide⟩]
  joins := rfl
  walk := Sum.elim ![[(1, 0), (1, 1)]] Fin.elim0
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- The move to `+ (+ +)` above from `(+ +) +` below, with a crossing of the first pair under it.
The arcs are numbered by their end points on the top line. -/
def moveCross : TangleDiagram (.of true * upUp) (upUp * .of true) 3 0 where
  slices := [⟨.move false x 0 x x x (hi := by decide), .of true * upUp, upUp * .of true, rfl, rfl,
      by decide⟩,
    ⟨.crossing true (x * x) 0 (hi := by decide), upUp * .of true, upUp * .of true, rfl, rfl,
      by decide⟩]
  joins := rfl
  walk := Sum.elim ![[(2, 1), (1, 0), (0, 0)], [(2, 0), (1, 1), (0, 1)], [(2, 2), (1, 2), (0, 2)]]
    Fin.elim0
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- The move from `+ (+ +)` below to `(+ +) +` above. -/
def moveDown : TangleDiagram (upUp * .of true) (.of true * upUp) 3 0 where
  slices := [⟨.move true x 0 x x x (hi := by decide), upUp * .of true, .of true * upUp, rfl, rfl,
    by decide⟩]
  joins := rfl
  walk := Sum.elim ![[(1, 0), (0, 0)], [(1, 1), (0, 1)], [(1, 2), (0, 2)]] Fin.elim0
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- The move to `(+ +) (+ +)` above from `((+ +) +) +` below. -/
def moveBundle : TangleDiagram (upUp * upUp) (upUp * .of true * .of true) 4 0 where
  slices := [⟨.move false x 0 (x * x) x x (hi := by decide), upUp * upUp,
    upUp * .of true * .of true, rfl, rfl, by decide⟩]
  joins := rfl
  walk := Sum.elim ![[(1, 0), (0, 0)], [(1, 1), (0, 1)], [(1, 2), (0, 2)], [(1, 3), (0, 3)]]
    Fin.elim0
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- The move to `+ (+ (+ +))` above from `+ ((+ +) +)` below. -/
def moveInner : TangleDiagram (.of true * (.of true * upUp)) (.of true * (upUp * .of true)) 4 0 where
  slices := [⟨.move false (x * x) 1 x x x (hi := by decide), .of true * (.of true * upUp),
    .of true * (upUp * .of true), rfl, rfl, by decide⟩]
  joins := rfl
  walk := Sum.elim ![[(1, 0), (0, 0)], [(1, 1), (0, 1)], [(1, 2), (0, 2)], [(1, 3), (0, 3)]]
    Fin.elim0
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- The unknot with one crossing as a tangle without end points. -/
def kinkCircle (b : Bool) : TangleDiagram 1 1 0 1 where
  slices := Kontsevich.ParenthesizedDiagramSanity.kinkSlices b
  joins := rfl
  walk := Sum.elim Fin.elim0 fun _ => [(1, 1), (2, 0), (2, 1), (1, 0)]
  exhausts := by revert b; decide
  arc_chain := fun i => i.elim0
  arc_starts := by revert b; decide
  arc_stops := by revert b; decide
  circle_cycle := fun j => ⟨List.cons_ne_nil _ _, by revert b j; decide⟩
  circle_start := by revert b; decide

/-! ### Values -/

/-- A maximum has no chord. -/
theorem integral_capArc [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3)) :
    capArc.integral Φ = TangleSeries.mk 1 := by
  have h : ∀ j, capArc.levelValue Φ j = 1 := fun ⟨j, hj⟩ => by
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    exact map_one _
  show TangleSeries.mk (glue R _ _ _) = _
  rw [List.prod_eq_one fun y hy => by
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hy
      exact h j, CompletedChordAlgebra.glue_one (injective_place _)]

/-- The composite of a diagram of two levels. -/
theorem prod_levelValue_two [Algebra ℚ R] {u v : NonAssocWord Bool} {a c : ℕ}
    (T : TangleDiagram u v a c) (h : T.slices.length = 2) (Φ : CompletedChordAlgebra R (Fin 3)) :
    (List.ofFn (T.levelValue Φ)).prod =
      T.levelValue Φ ⟨0, by omega⟩ * T.levelValue Φ ⟨1, by omega⟩ := by
  rw [List.ofFn_congr h, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_singleton]
  rfl

/-- A crossing of two upward strands is `exp(± u / 2)` on their lines. -/
theorem integral_crossUp [Algebra ℚ R] (b : Bool) (Φ : CompletedChordAlgebra R (Fin 3)) :
    (crossUp b).integral Φ = TangleSeries.mk (glue R
      ![((Sum.inl 1 : Fin 2 ⊕ Fin 0), 1), (Sum.inl 0, 1)] (fun _ => false)
      (if b then rMatrix R (0 : Fin 2) 1 else (rMatrix R (0 : Fin 2) 1)⁻¹).val) := by
  show TangleSeries.mk (glue R _ _ _) = _
  rw [prod_levelValue_one (crossUp b) rfl, glue_levelValue (crossUp b) Φ ⟨0, Nat.one_pos⟩
    (fun i => ⟨(0, i), by cases b <;> revert i <;> decide⟩) (fun _ => rfl)
    (![Sum.inl 1, Sum.inl 0] : Fin 2 → _) (by cases b <;> decide)]
  congr 2
  cases b <;>
    · congr 1
      · funext i
        fin_cases i <;> decide
      · funext i
        fin_cases i <;> decide

/-- The chord of a crossing changes its sign when one of the strands runs downwards: a crossing
of positive type is then negative. -/
theorem component_one_crossUpDown [Algebra ℚ R] (b : Bool) (Φ : CompletedChordAlgebra R (Fin 3))
    (z : CompletedChordAlgebra R (Fin 2 ⊕ Fin 0))
    (hz : TangleSeries.mk z = (crossUpDown b).integral Φ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2 ⊕ Fin 0)) 1 z =
      (if b then -algebraMap ℚ R 2⁻¹ else algebraMap ℚ R 2⁻¹) •
        ChordAlgebra.of R (Fin 2 ⊕ Fin 0) (chord (Sum.inl 0) (Sum.inl 1)) := by
  obtain rfl := (mk_bijective_intervals 2).1 hz
  have key : (crossUpDown b).composite Φ = glue R
      ![((Sum.inl 0 : Fin 2 ⊕ Fin 0), 1), (Sum.inl 1, 0)] ![false, true]
      (if b then rMatrix R (0 : Fin 2) 1 else (rMatrix R (0 : Fin 2) 1)⁻¹).val := by
    rw [TangleDiagram.composite, prod_levelValue_one (crossUpDown b) rfl,
      glue_levelValue (crossUpDown b) Φ ⟨0, Nat.one_pos⟩
        (fun i => ⟨(0, i), by cases b <;> revert i <;> decide⟩) (fun _ => rfl)
        (![Sum.inl 0, Sum.inl 1] : Fin 2 → _) (by cases b <;> decide)]
    cases b <;>
      · congr 1
        congr 1 <;>
          · funext i
            fin_cases i <;> decide
  rw [key, CompletedChordAlgebra.component_glue]
  have hglue : ChordAlgebra.glue R ![((Sum.inl 0 : Fin 2 ⊕ Fin 0), 1), (Sum.inl 1, 0)]
      ![false, true] (ChordAlgebra.of R (Fin 2) (chord 0 1)) =
      -ChordAlgebra.of R (Fin 2 ⊕ Fin 0) (chord (Sum.inl 0) (Sum.inl 1)) := by
    rw [ChordAlgebra.glue_of R (by decide), show Diagram.glueSign ![false, true]
        (chord (0 : Fin 2) 1) = -1 by decide,
      show (chord (0 : Fin 2) 1).glue ![((Sum.inl 0 : Fin 2 ⊕ Fin 0), 1), (Sum.inl 1, 0)]
        ![false, true] = chord (Sum.inl 0) (Sum.inl 1) by decide, neg_one_zsmul]
  cases b
  · show ChordAlgebra.glue R _ _ (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 1
      (rMatrix R (0 : Fin 2) 1)⁻¹.val) = algebraMap ℚ R 2⁻¹ • _
    rw [Kontsevich.CombinatorialIntegralSanity.component_one_rMatrix_inv, map_neg, map_smul,
      hglue, smul_neg, neg_neg]
  · show ChordAlgebra.glue R _ _ (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 1
      (rMatrix R (0 : Fin 2) 1).val) = -algebraMap ℚ R 2⁻¹ • _
    rw [CompletedChordAlgebra.component_one_rMatrix, map_smul, hglue, smul_neg, neg_smul]

/-- The move to `+ (+ +)` above from `(+ +) +` below has the value `Φ`. -/
theorem integral_moveUp [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3)) :
    moveUp.integral Φ = TangleSeries.mk (glue R
      (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 1)) (fun _ => false) Φ) :=
  Kontsevich.CombinatorialIntegralSanity.integral_moveUp Φ

/-- The move the other way has the value `Φ⁻¹`. -/
theorem integral_moveDown [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3)) :
    moveDown.integral Φ = TangleSeries.mk (glue R
      (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 1)) (fun _ => false) (Ring.inverse Φ)) := by
  show TangleSeries.mk (glue R _ _ _) = _
  rw [prod_levelValue_one moveDown rfl, glue_levelValue moveDown Φ ⟨0, Nat.one_pos⟩
    (fun i => ⟨(0, i), by revert i; decide⟩) (fun _ => rfl)
    (fun i : Fin 3 => Sum.inl i) (by decide)]
  congr 1
  show glue R _ _ (Level.Shape.value Φ (Level.Shape.move true x 0 x x x (hi := by decide)) :
    CompletedChordAlgebra R (Fin 3)) = _
  rw [(Kontsevich.CombinatorialIntegralSanity.value_move Φ).2]
  congr 1
  congr 1 <;>
    · funext i
      fin_cases i <;> decide

/-- **Moves are cabled**: a first word of two points doubles the first strand of `Φ`, and a strand
beside the three words has no chord. -/
theorem integral_cabled [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3)) :
    moveBundle.integral Φ = TangleSeries.mk (glue R
        (fun i : Fin 4 => ((Sum.inl i : Fin 4 ⊕ Fin 0), 1)) (fun _ => false) (double R 0 Φ)) ∧
      moveInner.integral Φ = TangleSeries.mk (glue R
        (fun i : Fin 4 => ((Sum.inl i : Fin 4 ⊕ Fin 0), 1)) (fun _ => false)
        (StrandChord.CompletedChordAlgebra.addStrand R 0 Φ)) := by
  constructor
  · show TangleSeries.mk (glue R _ _ _) = _
    rw [prod_levelValue_one moveBundle rfl, glue_levelValue moveBundle Φ ⟨0, Nat.one_pos⟩
      (fun i => ⟨(0, i), by revert i; decide⟩) (fun _ => rfl)
      (fun i : Fin 4 => Sum.inl i) (by decide)]
    congr 1
    show glue R _ _ (Level.Shape.value Φ (Level.Shape.move false x 0 (x * x) x x
      (hi := by decide)) : CompletedChordAlgebra R (Fin 4)) = _
    rw [(Kontsevich.CombinatorialIntegralSanity.value_move_double Φ).1]
    congr 1
    congr 1 <;>
      · funext i
        fin_cases i <;> decide
  · show TangleSeries.mk (glue R _ _ _) = _
    rw [prod_levelValue_one moveInner rfl, glue_levelValue moveInner Φ ⟨0, Nat.one_pos⟩
      (fun i => ⟨(0, i), by revert i; decide⟩) (fun _ => rfl)
      (fun i : Fin 4 => Sum.inl i) (by decide)]
    congr 1
    show glue R _ _ (Level.Shape.value Φ (Level.Shape.move false (x * x) 1 x x x
      (hi := by decide)) : CompletedChordAlgebra R (Fin 4)) = _
    rw [Kontsevich.CombinatorialIntegralSanity.value_move_inner Φ]
    congr 1
    congr 1 <;>
      · funext i
        fin_cases i <;> decide

/-- **Levels are composed in their order**: on upward strands the value of a level above comes
first in the product, the move's `Φ` above the `exp(u / 2)` of the crossing under it. -/
theorem integral_moveCross [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3)) :
    moveCross.integral Φ = TangleSeries.mk (glue R
      (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 0)) (fun _ => false)
      (Φ * (rMatrix R (0 : Fin 3) 1).val)) := by
  set q : Fin 3 → (Fin 3 ⊕ Fin 0) × ℕ := fun i => (Sum.inl i, 0) with hq
  have hqi : Function.Injective q := by decide
  have hsupp : ∀ j : Fin moveCross.slices.length, CompletedChordAlgebra.SupportedOn R
      {s : moveCross.Strand | s.1.1 = (j : ℕ)} (moveCross.levelValue Φ j) := fun j =>
    (CompletedChordAlgebra.supportedOn_pull _ _).mono fun s hs => by
      by_contra h
      exact hs (dif_neg fun hh => h hh.1)
  have hcongr : ∀ (n : ℕ) (y : CompletedChordAlgebra R (Fin 3)),
      glue R (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), n)) (fun _ => false) y =
        glue R q (fun _ => false) y := fun n y =>
    CompletedChordAlgebra.glue_congr_of_supportedOn (p := q)
      (q := fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), n)) (r := fun _ => false)
      (r' := fun _ => false) (S := Set.univ) hqi
      (fun i j h => Sum.inl_injective (Prod.mk.inj h).1) (fun _ _ => rfl)
      (fun i _ j _ h hlt => absurd hlt (by
        obtain rfl := Sum.inl_injective h
        exact lt_irrefl _)) (fun _ _ => rfl) (fun d => ChordAlgebra.mem_supportedOn_univ _)
  show TangleSeries.mk (glue R _ _ _) = _
  rw [prod_levelValue_two moveCross rfl, CompletedChordAlgebra.glue_mul_of_supportedOn (injective_place moveCross) ?_
      (hsupp _) (hsupp _),
    glue_levelValue moveCross Φ ⟨0, Nat.two_pos⟩ (fun i => ⟨(0, i), by revert i; decide⟩)
      (fun _ => rfl) (fun i : Fin 3 => Sum.inl i) (by decide),
    glue_levelValue moveCross Φ ⟨1, Nat.one_lt_two⟩ (fun i => ⟨(1, i), by revert i; decide⟩)
      (fun _ => rfl) (fun i : Fin 3 => Sum.inl i) (by decide)]
  · refine congrArg TangleSeries.mk ?_
    rw [CompletedChordAlgebra.glue_mul_of_supportedOn hqi (S := Set.univ) (S' := Set.univ)
      (fun i _ j _ h => Or.inr ⟨Sum.inl_injective h, rfl⟩)
      (fun d => ChordAlgebra.mem_supportedOn_univ _) (fun d => ChordAlgebra.mem_supportedOn_univ _),
      ← hcongr 2 Φ, ← hcongr 1 (rMatrix R (0 : Fin 3) 1).val]
    refine congrArg₂ (· * ·) ?_ ?_
    · show glue R _ _ (Level.Shape.value Φ (Level.Shape.move false x 0 x x x (hi := by decide)) :
        CompletedChordAlgebra R (Fin 3)) = _
      rw [(Kontsevich.CombinatorialIntegralSanity.value_move Φ).1]
      congr 1
      congr 1 <;>
        · funext i
          fin_cases i <;> decide
    · show glue R _ _ (rMatrix R (0 : Fin 3) 1).val = _
      congr 1
      congr 1 <;>
        · funext i
          fin_cases i <;> decide
  · intro s hs t ht h
    left
    have h' : moveCross.componentAt s = moveCross.componentAt t := h
    have hks := mem_walk_componentAt moveCross s
    have hkt : t.1 ∈ moveCross.walk (moveCross.componentAt s) :=
      h' ▸ mem_walk_componentAt moveCross t
    have key : ∀ i : Fin 3, ∀ w ∈ moveCross.walk (.inl i), ∀ w' ∈ moveCross.walk (.inl i),
        w.1 = 0 → w'.1 = 1 →
          (moveCross.walk (.inl i)).idxOf w' < (moveCross.walk (.inl i)).idxOf w := by decide
    show (moveCross.walk (moveCross.componentAt t)).idxOf t.1 <
      (moveCross.walk (moveCross.componentAt s)).idxOf s.1
    rw [← h']
    rcases hk : moveCross.componentAt s with i | i
    · rw [hk] at hks hkt
      exact key i s.1 hks t.1 hkt hs ht
    · exact i.elim0

/-- The kink, closed to a circle, has the value of the kink as a link. -/
theorem toCircles_kinkCircle [Algebra ℚ R] (b : Bool) (Φ : CompletedChordAlgebra R (Fin 3)) :
    toCircles ((kinkCircle b).integral Φ) =
      (Kontsevich.ParenthesizedDiagramSanity.kink b).combinatorialIntegral Φ :=
  toCircles_integral _ _ rfl (fun _ => rfl) Φ

/-! ### Stacking -/

/-- Stacking, on a series given on the lines. -/
theorem stackAt_mk {a c m : ℕ} (q : Fin m → (Fin a ⊕ Fin c) × ℕ)
    (hq : ∀ p j, (q p).1 ≠ .inr j) (r : Fin m → Bool) (y : CompletedChordAlgebra R (Fin m))
    (z : CompletedChordAlgebra R (Fin a ⊕ Fin c)) :
    TangleDiagram.stackAt q hq r y (TangleSeries.mk z) = TangleSeries.mk
      (glue R (Sum.elim q fun l => (l, 1)) (Sum.elim r fun _ => false)
        (pull R Sum.getLeft? y * pull R Sum.getRight? z)) :=
  rfl

/-- Stacking at the top line, on a series given on the lines. -/
theorem stackTop_mk {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)
    (y : CompletedChordAlgebra R (Fin (NonAssocWord.length u)))
    (z : CompletedChordAlgebra R (Fin a ⊕ Fin c)) :
    T.stackTop y (TangleSeries.mk z) = TangleSeries.mk
      (glue R (Sum.elim (fun p => T.endPiece (T.topPoint p) (!isUpAt u T.slices (0, p)))
          fun l => (l, 1))
        (Sum.elim (fun p => !isUpAt u T.slices (0, p)) fun _ => false)
        (pull R Sum.getLeft? y * pull R Sum.getRight? z)) :=
  rfl

/-- Stacking at the bottom line, on a series given on the lines. -/
theorem stackBottom_mk {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)
    (y : CompletedChordAlgebra R (Fin (NonAssocWord.length v)))
    (z : CompletedChordAlgebra R (Fin a ⊕ Fin c)) :
    T.stackBottom y (TangleSeries.mk z) = TangleSeries.mk
      (glue R (Sum.elim (fun p => T.endPiece (T.bottomPoint p)
            (isUpAt u T.slices (T.slices.length, p))) fun l => (l, 1))
        (Sum.elim (fun p => !isUpAt u T.slices (T.slices.length, p)) fun _ => false)
        (pull R Sum.getLeft? y * pull R Sum.getRight? z)) :=
  rfl

/-- Two end points at which the tangle is entered, or two at which it is left, on one component
are the same. -/
theorem eq_of_componentAt_eq {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)
    {s t : T.Strand} (h : T.componentAt s = T.componentAt t)
    (hst : (isEntering u T.slices s.1 = true ∧ isEntering u T.slices t.1 = true) ∨
      (isLeaving u T.slices s.1 = true ∧ isLeaving u T.slices t.1 = true)) : s = t := by
  rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 (T.arc_starts.mem_iff.2
      (List.mem_map_of_mem (List.mem_filter.2 ⟨s.2, hs⟩)))
    obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 (T.arc_starts.mem_iff.2
      (List.mem_map_of_mem (List.mem_filter.2 ⟨t.2, ht⟩)))
    rw [T.componentAt_eq s (List.mem_of_mem_head? hi),
      T.componentAt_eq t (List.mem_of_mem_head? hj)] at h
    obtain rfl := Sum.inl.inj h
    exact Subtype.ext (Option.some_injective _ (hi.symm.trans hj))
  · obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 (T.arc_stops.mem_iff.2
      (List.mem_map_of_mem (List.mem_filter.2 ⟨s.2, hs⟩)))
    obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 (T.arc_stops.mem_iff.2
      (List.mem_map_of_mem (List.mem_filter.2 ⟨t.2, ht⟩)))
    rw [T.componentAt_eq s (List.mem_of_mem_getLast? hi),
      T.componentAt_eq t (List.mem_of_mem_getLast? hj)] at h
    obtain rfl := Sum.inl.inj h
    exact Subtype.ext (Option.some_injective _ (hi.symm.trans hj))

/-- The pieces of stacking are different, for `up p` telling whether the end `p` is upwards. -/
theorem injective_stack {u v : NonAssocWord Bool} {a c m : ℕ} (T : TangleDiagram u v a c)
    (pt : Fin m → T.Strand) (hpt : Function.Injective pt) (enters : Fin m → Bool)
    (h : ∀ p, enters p = true → isEntering u T.slices (pt p).1 = true)
    (h' : ∀ p, enters p = false → isLeaving u T.slices (pt p).1 = true) :
    Function.Injective (Sum.elim (fun p => T.endPiece (pt p) (enters p)) fun l => (l, 1)) := by
  rintro (p | p) (q | q) he <;> simp only [Sum.elim_inl, Sum.elim_inr, TangleDiagram.endPiece,
    Prod.mk.injEq] at he
  · cases hp : enters p <;> cases hq : enters q <;> simp [hp, hq] at he
    · rw [hpt (eq_of_componentAt_eq T he (Or.inr ⟨h' p hp, h' q hq⟩))]
    · rw [hpt (eq_of_componentAt_eq T he (Or.inl ⟨h p hp, h q hq⟩))]
  · cases hp : enters p <;> simp [hp] at he
  · cases hq : enters q <;> simp [hq] at he
  · rw [he.1]

/-- Stacking the unit at either end changes nothing. -/
theorem stack_one {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)
    (z : TangleSeries R a c) : T.stackTop 1 z = z ∧ T.stackBottom 1 z = z := by
  obtain ⟨z, rfl⟩ : ∃ w, TangleSeries.mk w = z := Submodule.Quotient.mk_surjective _ z
  have hf : ∀ {m : ℕ} (t : Fin m ⊕ (Fin a ⊕ Fin c)) l,
      Sum.getRight? t = some l ↔ Sum.inr l = t := by
    rintro m (t | t) l <;> simp [eq_comm]
  constructor
  · rw [stackTop_mk, map_one, one_mul,
      CompletedChordAlgebra.glue_pull_of_injective (e := Sum.inr) hf]
    · exact congrArg _ (CompletedChordAlgebra.glue_self R (fun _ => 1) z)
    · refine injective_stack T T.topPoint (fun p q h => Fin.ext (congrArg (fun s => s.1.2) h))
        _ (fun p hp => ?_) (fun p hp => ?_)
      · simpa [isEntering, TangleDiagram.topPoint] using Or.inl (by simpa using hp)
      · simpa [isLeaving, TangleDiagram.topPoint] using Or.inl (by simpa using hp)
  · rw [stackBottom_mk, map_one, one_mul,
      CompletedChordAlgebra.glue_pull_of_injective (e := Sum.inr) hf]
    · exact congrArg _ (CompletedChordAlgebra.glue_self R (fun _ => 1) z)
    · refine injective_stack T T.bottomPoint (fun p q h => Fin.ext (congrArg (fun s => s.1.2) h))
        _ (fun p hp => ?_) (fun p hp => ?_)
      · simp [isEntering, TangleDiagram.bottomPoint, hp]
      · simp [isLeaving, TangleDiagram.bottomPoint, hp]

/-- Stacking at the three ends of each side of vertical strands gives the product, the factor of
the top line on top. -/
theorem stack_idThree [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))
    (y z : CompletedChordAlgebra R (Fin 3)) :
    idThree.stackTop y (idThree.stackBottom z (idThree.integral Φ)) = TangleSeries.mk
      (glue R (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 0)) (fun _ => false) (y * z)) := by
  have hup : ∀ p : Fin 3, isUpAt (upUp * NonAssocWord.of true) [] (0, p) = true := by decide
  have hc : ∀ s : idThree.Strand, ∀ p : Fin 3, s.1 = (0, (p : ℕ)) →
      idThree.componentAt s = .inl p := fun s p h => idThree.componentAt_eq s (by
    rw [h]; fin_cases p <;> decide)
  set q₀ : Fin 3 → (Fin 3 ⊕ Fin 0) × ℕ := fun i => (Sum.inl i, 0) with hq₀
  set q₂ : Fin 3 → (Fin 3 ⊕ Fin 0) × ℕ := fun i => (Sum.inl i, 2) with hq₂
  have htop : ∀ (q : Fin 3 → (Fin 3 ⊕ Fin 0) × ℕ) (hq : q = q₂) h (w : CompletedChordAlgebra R _),
      TangleDiagram.stackAt q h (fun _ => false) y (TangleSeries.mk w) = TangleSeries.mk
        (glue R q₂ (fun _ => false) y * w) := by
    rintro _ rfl h w
    rw [stackAt_mk]
    congr 1
    have hp : Function.Injective (Sum.elim q₂ fun l => (l, 1) :
        Fin 3 ⊕ (Fin 3 ⊕ Fin 0) → (Fin 3 ⊕ Fin 0) × ℕ) := by decide
    rw [CompletedChordAlgebra.glue_mul_of_supportedOn hp ?_
        (CompletedChordAlgebra.supportedOn_pull _ y) (CompletedChordAlgebra.supportedOn_pull _ w),
      CompletedChordAlgebra.glue_pull_of_injective (e := Sum.inl) ?_ hp,
      CompletedChordAlgebra.glue_pull_of_injective (e := Sum.inr) ?_ hp]
    · exact congrArg _ (CompletedChordAlgebra.glue_self R (fun _ => 1) w)
    · rintro (t | t) l <;> simp [eq_comm]
    · rintro (t | t) l <;> simp [eq_comm]
    · rintro (i | i) hi (j | j) hj _ <;> simp [hq₂] at hi hj ⊢
  have hinj₀ : Function.Injective q₀ := fun i j h => Sum.inl_injective (congrArg Prod.fst h)
  have hinj₂ : Function.Injective q₂ := fun i j h => Sum.inl_injective (congrArg Prod.fst h)
  have hbot : idThree.stackBottom z (idThree.integral Φ) =
      TangleSeries.mk (glue R q₀ (fun _ => false) z) := by
    refine ((congrArg (idThree.stackBottom z) (integral_nil idThree rfl Φ)).trans
      (stackBottom_mk idThree z 1)).trans ?_
    rw [map_one, mul_one]
    refine congrArg TangleSeries.mk
      ((CompletedChordAlgebra.glue_pull_of_injective (e := Sum.inl) ?_ ?_ _ z).trans ?_)
    rotate_left 2
    · congr 1
      congr 1
      · funext p
        show (idThree.componentAt (idThree.bottomPoint p),
          if isUpAt (upUp * NonAssocWord.of true) [] (0, (p : ℕ)) then 0 else 2) = _
        rw [hc _ p rfl, if_pos (hup p)]
      · funext p
        show (!isUpAt (upUp * NonAssocWord.of true) [] (0, (p : ℕ))) = false
        rw [hup p]
        rfl
    · rintro (t | t) l
      · exact ⟨fun h => congrArg Sum.inl (Option.some.inj h).symm,
          fun h => congrArg some (Sum.inl_injective h).symm⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · exact injective_stack idThree idThree.bottomPoint
        (fun p q h => Fin.ext (congrArg (fun s => s.1.2) h)) _
        (fun p hp => by simp [isEntering, TangleDiagram.bottomPoint, hp])
        (fun p hp => by simp [isLeaving, TangleDiagram.bottomPoint, hp])
  rw [hbot]
  unfold TangleDiagram.stackTop
  have hr : (fun p : Fin 3 => !isUpAt (upUp * NonAssocWord.of true) idThree.slices (0, p)) =
      fun _ => false := funext fun p => by simp [idThree, hup p]
  refine ((congrArg (fun r => TangleDiagram.stackAt _ _ r y _) hr).trans (htop _ ?_ _ _)).trans ?_
  · funext p
    exact Prod.ext (hc _ p rfl) (by simp [TangleDiagram.endPiece, idThree, hup p, hq₂])
  · congr 1
    rw [CompletedChordAlgebra.glue_congr_of_supportedOn (S := Set.univ) hinj₀ hinj₂
        (fun _ _ => rfl) (fun i _ j _ h hlt => absurd hlt (by
          obtain rfl := Sum.inl_injective h
          exact lt_irrefl _)) (fun _ _ => rfl) (fun d => ChordAlgebra.mem_supportedOn_univ _),
      CompletedChordAlgebra.glue_mul_of_supportedOn hinj₀ (S := Set.univ) (S' := Set.univ)
        (fun i _ j _ h => Or.inr ⟨Sum.inl_injective h, rfl⟩)
        (fun d => ChordAlgebra.mem_supportedOn_univ _) (fun d => ChordAlgebra.mem_supportedOn_univ _)]

/-- Three lines with an element stacked below: the product. -/
theorem glue_below (Φ z : CompletedChordAlgebra R (Fin 3)) :
    glue R (Sum.elim (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 0)) fun l => (l, 1))
        (fun _ => false)
        (pull R (Sum.getLeft? : Fin 3 ⊕ (Fin 3 ⊕ Fin 0) → _) z * pull R Sum.getRight?
          (glue R (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 1)) (fun _ => false) Φ)) =
      glue R (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 0)) (fun _ => false) (Φ * z) := by
  set q : Fin 3 → (Fin 3 ⊕ Fin 0) × ℕ := fun i => (Sum.inl i, 0) with hq
  set P : Fin 3 ⊕ (Fin 3 ⊕ Fin 0) → (Fin 3 ⊕ Fin 0) × ℕ := Sum.elim q fun l => (l, 1) with hP
  have hinj : Function.Injective q := by decide
  have hp : Function.Injective P := by decide
  have hdisj : Disjoint {t : Fin 3 ⊕ (Fin 3 ⊕ Fin 0) | Sum.getLeft? t ≠ none}
      {t | Sum.getRight? t ≠ none} :=
    Set.disjoint_left.2 fun t => by rcases t with t | t <;> simp
  rw [(CompletedChordAlgebra.commute_of_supportedOn_of_disjoint hdisj
      (CompletedChordAlgebra.supportedOn_pull _ z) (CompletedChordAlgebra.supportedOn_pull _ _)).eq,
    CompletedChordAlgebra.glue_mul_of_supportedOn hp ?_
      (CompletedChordAlgebra.supportedOn_pull _ _) (CompletedChordAlgebra.supportedOn_pull _ z),
    CompletedChordAlgebra.glue_pull_of_injective (e := Sum.inr) ?_ hp,
    CompletedChordAlgebra.glue_pull_of_injective (e := Sum.inl) ?_ hp]
  · show glue R (fun l : Fin 3 ⊕ Fin 0 => (l, 1)) (fun _ => false) _ *
      glue R q (fun _ => false) z = _
    rw [CompletedChordAlgebra.glue_self R (fun _ => 1),
      CompletedChordAlgebra.glue_congr_of_supportedOn (p := q)
        (q := fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 1)) (S := Set.univ) hinj (by decide)
        (fun _ _ => rfl) (fun i _ j _ h hlt => absurd hlt (by
          obtain rfl := Sum.inl_injective h
          exact lt_irrefl _)) (fun _ _ => rfl) (fun d => ChordAlgebra.mem_supportedOn_univ _),
      CompletedChordAlgebra.glue_mul_of_supportedOn hinj (S := Set.univ) (S' := Set.univ)
        (fun i _ j _ h => Or.inr ⟨Sum.inl_injective h, rfl⟩)
        (fun d => ChordAlgebra.mem_supportedOn_univ _) (fun d => ChordAlgebra.mem_supportedOn_univ _)]
  · rintro (t | t) l <;> simp [eq_comm]
  · rintro (t | t) l <;> simp [eq_comm]
  · rintro (i | i) hi (j | j) hj _ <;> simp [hP, hq] at hi hj ⊢

/-- An element stacked at the bottom line comes below the value of the tangle: on the move with
upward strands it gives `Φ * z`. -/
theorem stackBottom_moveUp [Algebra ℚ R] (Φ z : CompletedChordAlgebra R (Fin 3)) :
    moveUp.stackBottom z (moveUp.integral Φ) = TangleSeries.mk
      (glue R (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 0)) (fun _ => false) (Φ * z)) := by
  set q : Fin 3 → (Fin 3 ⊕ Fin 0) × ℕ := fun i => (Sum.inl i, 0) with hq
  refine ((congrArg (moveUp.stackBottom z) (integral_moveUp Φ)).trans
    (stackBottom_mk moveUp z _)).trans (congrArg TangleSeries.mk ?_)
  have hc : ∀ p : Fin 3, moveUp.componentAt (moveUp.bottomPoint p) = .inl p := fun p =>
    moveUp.componentAt_eq _ (by fin_cases p <;> decide)
  have hd : ∀ p : Fin 3, isUpAt (.of true * upUp) moveUp.slices (1, (p : ℕ)) = true := by decide
  have e1 : (fun p : Fin 3 => (moveUp.componentAt (moveUp.bottomPoint p),
      if isUpAt (.of true * upUp) moveUp.slices (1, (p : ℕ)) then 0 else 2)) = q := by
    funext p
    rw [hc, if_pos (hd p)]
  have e2 : Sum.elim (fun p : Fin 3 => !isUpAt (.of true * upUp) moveUp.slices (1, (p : ℕ)))
      (fun _ : Fin 3 ⊕ Fin 0 => false) = fun _ => false := by
    funext t
    rcases t with t | t
    · show (!isUpAt (.of true * upUp) moveUp.slices (1, (t : ℕ))) = false
      rw [hd t]
      rfl
    · rfl
  exact (congrArg₂ (fun p r => glue R p r _)
    (congrArg (fun f => Sum.elim f fun l : Fin 3 ⊕ Fin 0 => (l, 1)) e1) e2).trans (glue_below Φ z)

/-! ### What is no diagram, and what is not identified -/

/-- There is a crossing of upward strands entered at the bottom. -/
theorem exists_crossUp : ∃ T : TangleDiagram upUp upUp 2 0,
    T.slices = (crossUp true).slices ∧ T.walk (.inl 0) = [(1, 0), (0, 1)] ∧
      T.walk (.inl 1) = [(1, 1), (0, 0)] :=
  ⟨crossUp true, rfl, rfl, rfl⟩

/-- Without end points there is no arc. -/
theorem isEmpty_arc (c : ℕ) : IsEmpty (TangleDiagram 1 1 1 c) := by
  refine ⟨fun T => ?_⟩
  have h : (allPoints 1 T.slices).filter (isEntering 1 T.slices) = [] := by
    refine List.filter_eq_nil_iff.2 fun z hz => ?_
    simp only [allPoints, Level.cutPoints, List.mem_flatMap, List.mem_range, List.mem_map] at hz
    obtain ⟨j, -, p, hp, rfl⟩ := hz
    intro he
    have hj : j = 0 ∨ j = T.slices.length := by
      simp only [isEntering, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
    rcases hj with rfl | rfl
    · exact Nat.not_lt_zero p hp
    · rw [cutDirs, show ([] : List Bool) = Level.signList 1 from rfl, List.getD_map,
        T.getD_last] at hp
      exact Nat.not_lt_zero p hp
  have hlen := T.arc_starts.length_eq
  rw [h] at hlen
  simp at hlen

/-- On every circle some point is passed downwards. -/
theorem exists_down_of_circle {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)
    (j : Fin c) : ∃ y ∈ T.walk (.inr j), isUpAt u T.slices y = false := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨hne, hcyc⟩ := T.circle_cycle j
  obtain ⟨⟨m, q⟩, hy, hmin⟩ := (T.walk (.inr j)).toFinset.exists_min_image Prod.fst
    ((List.exists_mem_of_ne_nil _ hne).imp fun y hy => List.mem_toFinset.2 hy)
  rw [List.mem_toFinset] at hy
  have hup : isUpAt u T.slices (m, q) = true := by simpa using hall _ hy
  have hn := hcyc _ hy
  have hnext : (T.walk (.inr j)).formPerm (m, q) ∈ T.walk (.inr j) := List.formPerm_mem_iff_mem.2 hy
  have hpt : (m, q) ∈ allPoints u T.slices :=
    T.exhausts.mem_iff.1 (List.mem_append.2 (Or.inr (List.mem_flatten.2
      ⟨_, (List.mem_ofFn' _ _).2 ⟨j, rfl⟩, hy⟩)))
  obtain ⟨hm, hlen⟩ := T.mem_allPoints.1 hpt
  rcases m with _ | m
  · rw [nextPoint, if_pos (by simp [isLeaving, hup])] at hn
    simp at hn
  obtain ⟨-, hlb, hthru, hcap, -⟩ := T.level_dirs ⟨m, hm⟩
  rw [show ((cutDirs u T.slices).getD (m + 1) []).length =
    (T.slices[m]'hm).shape.below.length from hlb] at hlen
  by_cases hc : (T.slices[m]'hm).shape.IsCapEnd q
  · cases hs : (T.slices[m]'hm).shape with
    | @cap t i hi =>
      rw [hs] at hc
      rcases hc with rfl | rfl
      · rw [(T.nextPoint_cap ⟨m, hm⟩ hs).1 hup] at hn
        have := hall _ (Option.some.inj hn ▸ hnext)
        have h2 := hcap t q hi hs
        simp_all
      · rw [(T.nextPoint_cap ⟨m, hm⟩ hs).2 hup] at hn
        have := hall _ (Option.some.inj hn ▸ hnext)
        have h2 := hcap t i hi hs
        simp_all
    | crossing => rw [hs] at hc; exact hc
    | cup => rw [hs] at hc; exact hc
    | move => rw [hs] at hc; exact hc
  · obtain ⟨p, hp, hpe, hpq⟩ := Level.Shape.exists_thru_eq hlen hc
    have hpup : isUpAt u T.slices (m, p) = true :=
      ((hthru p hp hpe).symm.trans (congrArg (fun z => isUpAt u T.slices (m + 1, z)) hpq)).trans hup
    have hstep := (T.nextPoint_thru ⟨m, hm⟩ hp hpe).1 hpup
    rw [show T.slices[(⟨m, hm⟩ : Fin T.slices.length)].shape.thru p = q from hpq] at hstep
    rw [show nextPoint u T.slices (m + 1, q) = some (m, p) from hstep] at hn
    have := hmin _ (List.mem_toFinset.2 (Option.some.inj hn ▸ hnext))
    simp at this

/-- Lists of one length that share their heads, each entry giving the next, are equal. -/
theorem list_eq_of_next {α : Type*} {f : α → α → Prop} (hf : ∀ x y z, f x y → f x z → y = z)
    {l l' : List α} (hl : l.length = l'.length) (h0 : l.head? = l'.head?)
    (hn : ∀ i (h : i + 1 < l.length), f (l[i]'(by omega)) l[i + 1])
    (hn' : ∀ i (h : i + 1 < l'.length), f (l'[i]'(by omega)) l'[i + 1]) : l = l' := by
  refine List.ext_getElem hl fun i => ?_
  induction i with
  | zero =>
    intro h h'
    simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h']
      using h0
  | succ i ih =>
    intro h h'
    exact hf _ _ _ (hn i h) (ih (by omega) (by omega) ▸ hn' i h')

/-- **No base point is chosen**: the factors and the components through their points determine
the decomposition. -/
theorem eq_of_mem_iff {u v : NonAssocWord Bool} {a c : ℕ} {T T' : TangleDiagram u v a c}
    (hs : T'.slices = T.slices) (hmem : ∀ k x, x ∈ T'.walk k ↔ x ∈ T.walk k) : T' = T := by
  classical
  have hlen : ∀ k, (T'.walk k).length = (T.walk k).length := fun k =>
    ((List.perm_ext_iff_of_nodup (T'.nodup_walk k) (T.nodup_walk k)).2 (hmem k)).length_eq
  have hw : T'.walk = T.walk := by
    funext k
    rcases k with i | j
    · refine list_eq_of_next (f := fun x y => nextPoint u T.slices x = some y)
        (fun x y z h h' => Option.some.inj (h.symm.trans h')) (hlen _) ?_
        (fun n h => hs ▸ List.isChain_iff_getElem.1 (T'.arc_chain i) n h)
        (fun n h => List.isChain_iff_getElem.1 (T.arc_chain i) n h)
      obtain ⟨x, hx, hx'⟩ := List.mem_map.1
        (T'.arc_starts.mem_iff.1 ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩))
      rw [hs] at hx
      obtain ⟨i', hi'⟩ := (List.mem_ofFn' _ _).1 (T.arc_starts.mem_iff.2 (List.mem_map_of_mem hx))
      have hxi' : x ∈ T.walk (.inl i') := List.mem_of_mem_head? hi'
      have hxi : x ∈ T.walk (.inl i) := (hmem _ _).1 (List.mem_of_mem_head? hx'.symm)
      have he := (T.componentAt_eq ⟨x, (List.mem_filter.1 hx).1⟩ hxi').symm.trans
        (T.componentAt_eq ⟨x, (List.mem_filter.1 hx).1⟩ hxi)
      obtain rfl : i' = i := Sum.inl.inj he
      exact hx'.symm.trans hi'.symm
    · obtain ⟨y, hy, hyd⟩ := exists_down_of_circle T j
      have hy' := (hmem _ _).2 hy
      have hne := (T.circle_cycle j).1
      have hne' := (T'.circle_cycle j).1
      refine list_eq_of_next (f := fun x z => nextPoint u T.slices x = some z)
        (fun x y z h h' => Option.some.inj (h.symm.trans h')) (hlen _) ?_ ?_ ?_
      · obtain ⟨z, l, hz⟩ := List.exists_cons_of_ne_nil hne
        obtain ⟨z', l', hz'⟩ := List.exists_cons_of_ne_nil hne'
        have h₁ := T.circle_start j y hy hyd
        have h₁' := T'.circle_start j y hy' (hs ▸ hyd)
        rw [hz] at h₁
        rw [hz', hs] at h₁'
        simp only [List.headD_cons] at h₁ h₁'
        have h₂ := T.circle_start j z' ((hmem _ _).1 (by simp [hz'])) h₁'.1
        have h₂' := T'.circle_start j z ((hmem _ _).2 (by simp [hz])) (hs ▸ h₁.1)
        rw [hz] at h₂
        rw [hz'] at h₂'
        simp only [List.headD_cons] at h₂ h₂'
        rw [hz, hz', List.head?_cons, List.head?_cons]
        have e := h₂.2
        have e' := h₂'.2
        exact congrArg some (Prod.ext (by omega) (by omega))
      · intro n h
        rw [← List.formPerm_apply_lt_getElem _ (T'.nodup_walk _) n h, ← hs]
        exact (T'.circle_cycle j).2 _ (List.getElem_mem _)
      · intro n h
        rw [← List.formPerm_apply_lt_getElem _ (T.nodup_walk _) n h]
        exact (T.circle_cycle j).2 _ (List.getElem_mem _)
  obtain ⟨slices, joins, walk, ex, ac, as, ast, cc, cs⟩ := T
  obtain ⟨slices', joins', walk', ex', ac', as', ast', cc', cs'⟩ := T'
  obtain rfl : slices' = slices := hs
  obtain rfl : walk' = walk := hw
  rfl

/-- A circle is followed in its direction: on the kink downwards from the maximum into the
crossing. -/
theorem next_kinkCircle (b : Bool) (T : TangleDiagram 1 1 0 1)
    (h : T.slices = Kontsevich.ParenthesizedDiagramSanity.kinkSlices b) :
    (T.walk (.inr 0)).formPerm (1, 1) = (2, 0) := by
  obtain ⟨slices, joins, walk, ex, ac, as, ast, cc, cs⟩ := T
  subst h
  have hm : ((1, 1) : ℕ × ℕ) ∈ walk (.inr 0) := by
    have hp : ((1, 1) : ℕ × ℕ) ∈
        allPoints 1 (Kontsevich.ParenthesizedDiagramSanity.kinkSlices b) :=
      (by decide : ∀ b, ((1, 1) : ℕ × ℕ) ∈
        allPoints 1 (Kontsevich.ParenthesizedDiagramSanity.kinkSlices b)) b
    rcases List.mem_append.1 (ex.mem_iff.2 hp) with h | h <;>
      obtain ⟨l, hl, hs⟩ := List.mem_flatten.1 h <;>
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hl
    · exact i.elim0
    · rwa [Subsingleton.elim i 0] at hs
  have h2 := (cc 0).2 _ hm
  rw [(by decide : ∀ b, nextPoint 1 (Kontsevich.ParenthesizedDiagramSanity.kinkSlices b) (1, 1) =
    some (2, 0)) b] at h2
  exact (Option.some.inj h2).symm

/-- Two chords between two intervals: parallel and crossed differ. -/
theorem mk_crossed_ne_parallel :
    (TangleSeries.mk (CompletedChordAlgebra.ofDiagram ℚ (Diagram.ofRaw
        {s(((Sum.inl 0 : Fin 2 ⊕ Fin 0), 0), (Sum.inl 1, 0)), s((Sum.inl 0, 1), (Sum.inl 1, 1))})) :
      TangleSeries ℚ 2 0) ≠
    TangleSeries.mk (CompletedChordAlgebra.ofDiagram ℚ (Diagram.ofRaw
        {s(((Sum.inl 0 : Fin 2 ⊕ Fin 0), 0), (Sum.inl 1, 1)), s((Sum.inl 0, 1), (Sum.inl 1, 0))})) := by
  intro h
  have h2 := congrArg (fun z => ChordAlgebra.glue ℚ
      (Sum.elim (fun i : Fin 2 => ((0 : Fin 1), (i : ℕ))) Fin.elim0) (fun _ => false)
      (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 2 ⊕ Fin 0)) 2 z))
    ((mk_bijective_intervals 2).1 h)
  simp only [CompletedChordAlgebra.component_ofDiagram] at h2
  rw [if_pos (by decide), if_pos (by decide), ChordAlgebra.glue_of ℚ (by decide),
    ChordAlgebra.glue_of ℚ (by decide), Diagram.glueSign_eq_one fun _ _ => rfl,
    Diagram.glueSign_eq_one fun _ _ => rfl, one_smul, one_smul] at h2
  have e1 : Diagram.glue (Sum.elim (fun i : Fin 2 => ((0 : Fin 1), (i : ℕ))) Fin.elim0)
      (fun _ => false) (Diagram.ofRaw
        {s(((Sum.inl 0 : Fin 2 ⊕ Fin 0), 0), (Sum.inl 1, 0)), s((Sum.inl 0, 1), (Sum.inl 1, 1))}) =
      Diagram.ofRaw ({s(((0 : Fin 1), 0), ((0 : Fin 1), 2)), s(((0 : Fin 1), 1), ((0 : Fin 1), 3))} :
        Finset (Sym2 (Fin 1 × ℕ))) := by decide
  have e2 : Diagram.glue (Sum.elim (fun i : Fin 2 => ((0 : Fin 1), (i : ℕ))) Fin.elim0)
      (fun _ => false) (Diagram.ofRaw
        {s(((Sum.inl 0 : Fin 2 ⊕ Fin 0), 0), (Sum.inl 1, 1)), s((Sum.inl 0, 1), (Sum.inl 1, 0))}) =
      Diagram.ofRaw ({s(((0 : Fin 1), 0), ((0 : Fin 1), 3)), s(((0 : Fin 1), 1), ((0 : Fin 1), 2))} :
        Finset (Sym2 (Fin 1 × ℕ))) := by decide
  rw [e1, e2, ChordAlgebra.of_nested_eq] at h2
  exact ChordAlgebra.of_cross_ne (R := ℚ) h2

/-- An element stacked on an upward and a downward end point is turned at the downward one: a
chord between them gets the sign `-1`. -/
theorem stackTop_idUpDown [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))
    (y : CompletedChordAlgebra R (Fin 2)) :
    idUpDown.stackTop y (idUpDown.integral Φ) = TangleSeries.mk (glue R
      ![((Sum.inl 0 : Fin 2 ⊕ Fin 0), 1), (Sum.inl 1, 1)] ![false, true] y) := by
  refine ((congrArg (idUpDown.stackTop y) (integral_nil idUpDown rfl Φ)).trans
    (stackTop_mk idUpDown y 1)).trans ?_
  rw [map_one, mul_one]
  have hc : ∀ p : Fin 2, idUpDown.componentAt (idUpDown.topPoint p) = .inl p := fun p =>
    idUpDown.componentAt_eq _ (by fin_cases p <;> decide)
  have hd : ∀ p : Fin 2, isUpAt upDown [] (0, (p : ℕ)) = ![true, false] p := by decide
  refine congrArg TangleSeries.mk
    ((CompletedChordAlgebra.glue_pull_of_injective (e := Sum.inl) ?_ ?_ _ y).trans ?_)
  · rintro (t | t) l
    · exact ⟨fun h => congrArg Sum.inl (Option.some.inj h).symm,
        fun h => congrArg some (Sum.inl_injective h).symm⟩
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · exact injective_stack idUpDown idUpDown.topPoint
      (fun p q h => Fin.ext (congrArg (fun s => s.1.2) h)) _
      (fun p hp => by simpa [isEntering, TangleDiagram.topPoint] using Or.inl (by simpa using hp))
      (fun p hp => by simpa [isLeaving, TangleDiagram.topPoint] using Or.inl (by simpa using hp))
  · have e1 : (fun p : Fin 2 => (idUpDown.componentAt (idUpDown.topPoint p),
        if !isUpAt upDown [] (0, (p : ℕ)) then 0 else 2)) =
        ![((Sum.inl 0 : Fin 2 ⊕ Fin 0), 2), (Sum.inl 1, 0)] := by
      funext p
      rw [hc, hd]
      fin_cases p <;> rfl
    have e2 : (fun p : Fin 2 => !isUpAt upDown [] (0, (p : ℕ))) = ![false, true] := by
      funext p
      rw [hd]
      fin_cases p <;> rfl
    show glue R (fun p : Fin 2 => (idUpDown.componentAt (idUpDown.topPoint p),
        if !isUpAt upDown [] (0, (p : ℕ)) then 0 else 2))
      (fun p : Fin 2 => !isUpAt upDown [] (0, (p : ℕ))) y = _
    rw [e1, e2]
    refine CompletedChordAlgebra.glue_congr_of_supportedOn (S := Set.univ) (by decide) (by decide)
      (fun i _ => by fin_cases i <;> rfl) (fun i _ j _ h hlt => ?_) (fun _ _ => rfl)
      (fun d => ChordAlgebra.mem_supportedOn_univ _)
    fin_cases i <;> fin_cases j <;> simp at h hlt

/-- The sign of reversing a strand: a chord stacked between an upward and a downward end point
becomes minus the chord between the two arcs. -/
theorem stackTop_idUpDown_chord [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3)) :
    idUpDown.stackTop (CompletedChordAlgebra.halfChord R (0 : Fin 2) (1 : Fin 2))
        (idUpDown.integral Φ) =
      -TangleSeries.mk
        (CompletedChordAlgebra.halfChord R (Sum.inl 0 : Fin 2 ⊕ Fin 0) (Sum.inl 1)) := by
  refine (stackTop_idUpDown Φ (CompletedChordAlgebra.halfChord R (0 : Fin 2) 1)).trans ?_
  rw [← map_neg]
  refine congrArg TangleSeries.mk (GradedCompletion.ext fun n => ?_)
  rw [CompletedChordAlgebra.component_glue, map_neg, CompletedChordAlgebra.component_halfChord,
    CompletedChordAlgebra.component_halfChord]
  split_ifs
  · rw [map_smul, ChordAlgebra.glue_of R (by decide)]
    simp only [show (Diagram.chord (0 : Fin 2) 1).glue
        ![((Sum.inl 0 : Fin 2 ⊕ Fin 0), 1), (Sum.inl 1, 1)] ![false, true] =
          Diagram.chord (Sum.inl 0) (Sum.inl 1) by decide,
      show (Diagram.chord (0 : Fin 2) 1).glueSign ![false, true] = -1 by decide]
    simp
  · simp

/-- The same at the bottom line, where the upward end point is the one at which the tangle is
entered. -/
theorem stackBottom_idUpDown [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))
    (y : CompletedChordAlgebra R (Fin 2)) :
    idUpDown.stackBottom y (idUpDown.integral Φ) = TangleSeries.mk (glue R
      ![((Sum.inl 0 : Fin 2 ⊕ Fin 0), 1), (Sum.inl 1, 1)] ![false, true] y) := by
  refine ((congrArg (idUpDown.stackBottom y) (integral_nil idUpDown rfl Φ)).trans
    (stackBottom_mk idUpDown y 1)).trans ?_
  rw [map_one, mul_one]
  have hc : ∀ p : Fin 2, idUpDown.componentAt (idUpDown.bottomPoint p) = .inl p := fun p =>
    idUpDown.componentAt_eq _ (by fin_cases p <;> decide)
  have hd : ∀ p : Fin 2, isUpAt upDown [] (0, (p : ℕ)) = ![true, false] p := by decide
  refine congrArg TangleSeries.mk
    ((CompletedChordAlgebra.glue_pull_of_injective (e := Sum.inl) ?_ ?_ _ y).trans ?_)
  · rintro (t | t) l
    · exact ⟨fun h => congrArg Sum.inl (Option.some.inj h).symm,
        fun h => congrArg some (Sum.inl_injective h).symm⟩
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · exact injective_stack idUpDown idUpDown.bottomPoint
      (fun p q h => Fin.ext (congrArg (fun s => s.1.2) h)) _
      (fun p hp => by simp [isEntering, TangleDiagram.bottomPoint, hp])
      (fun p hp => by simp [isLeaving, TangleDiagram.bottomPoint, hp])
  · have e1 : (fun p : Fin 2 => (idUpDown.componentAt (idUpDown.bottomPoint p),
        if isUpAt upDown [] (0, (p : ℕ)) then 0 else 2)) =
        ![((Sum.inl 0 : Fin 2 ⊕ Fin 0), 0), (Sum.inl 1, 2)] := by
      funext p
      rw [hc, hd]
      fin_cases p <;> rfl
    have e2 : (fun p : Fin 2 => !isUpAt upDown [] (0, (p : ℕ))) = ![false, true] := by
      funext p
      rw [hd]
      fin_cases p <;> rfl
    show glue R (fun p : Fin 2 => (idUpDown.componentAt (idUpDown.bottomPoint p),
        if isUpAt upDown [] (0, (p : ℕ)) then 0 else 2))
      (fun p : Fin 2 => !isUpAt upDown [] (0, (p : ℕ))) y = _
    rw [e1, e2]
    refine CompletedChordAlgebra.glue_congr_of_supportedOn (S := Set.univ) (by decide) (by decide)
      (fun i _ => by fin_cases i <;> rfl) (fun i _ j _ h hlt => ?_) (fun _ _ => rfl)
      (fun d => ChordAlgebra.mem_supportedOn_univ _)
    fin_cases i <;> fin_cases j <;> simp at h hlt

/-- The same sign at the bottom line. -/
theorem stackBottom_idUpDown_chord [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3)) :
    idUpDown.stackBottom (CompletedChordAlgebra.halfChord R (0 : Fin 2) (1 : Fin 2))
        (idUpDown.integral Φ) =
      -TangleSeries.mk
        (CompletedChordAlgebra.halfChord R (Sum.inl 0 : Fin 2 ⊕ Fin 0) (Sum.inl 1)) := by
  refine (stackBottom_idUpDown Φ (CompletedChordAlgebra.halfChord R (0 : Fin 2) 1)).trans ?_
  rw [← map_neg]
  refine congrArg TangleSeries.mk (GradedCompletion.ext fun n => ?_)
  rw [CompletedChordAlgebra.component_glue, map_neg, CompletedChordAlgebra.component_halfChord,
    CompletedChordAlgebra.component_halfChord]
  split_ifs
  · rw [map_smul, ChordAlgebra.glue_of R (by decide)]
    simp only [show (Diagram.chord (0 : Fin 2) 1).glue
        ![((Sum.inl 0 : Fin 2 ⊕ Fin 0), 1), (Sum.inl 1, 1)] ![false, true] =
          Diagram.chord (Sum.inl 0) (Sum.inl 1) by decide,
      show (Diagram.chord (0 : Fin 2) 1).glueSign ![false, true] = -1 by decide]
    simp
  · simp

/-- On a series glued along the walks the two actions are factors at the first and at the last
cut. -/
theorem stack_glue {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)
    {ρ : T.Strand → Option (Fin (NonAssocWord.length u))}
    (hρ : ∀ s p, ρ s = some p ↔ T.topPoint p = s)
    {σ : T.Strand → Option (Fin (NonAssocWord.length v))}
    (hσ : ∀ s p, σ s = some p ↔ T.bottomPoint p = s) :
    (∀ y X, T.stackTop y (TangleSeries.mk (glue R (T.piece T.walk) T.turnAt X)) =
        TangleSeries.mk (glue R (T.piece T.walk) T.turnAt (pull R ρ y * X))) ∧
      ∀ z X, T.stackBottom z (TangleSeries.mk (glue R (T.piece T.walk) T.turnAt X)) =
        TangleSeries.mk (glue R (T.piece T.walk) T.turnAt (X * pull R σ z)) := by
  have hw := T.isReading_walk
  refine ⟨fun y X => (stackTop_mk T y _).trans (congrArg TangleSeries.mk ?_),
    fun z X => (stackBottom_mk T z _).trans (congrArg TangleSeries.mk ?_)⟩
  · have he : ∀ p : Fin (NonAssocWord.length u), (isUpAt u T.slices (0, p) = false →
        isEntering u T.slices (T.topPoint p).1 = true) ∧ (isUpAt u T.slices (0, p) = true →
        isLeaving u T.slices (T.topPoint p).1 = true) := fun p => by
      constructor <;> intro h <;> simp [isEntering, isLeaving, TangleDiagram.topPoint, h]
    refine glue_stack_top (r := T.turnAt) (e := T.topPoint) hw.piece_injective hρ
      (injective_stack T T.topPoint (fun p q h => Fin.ext (congrArg (fun s => s.1.2) h)) _
        (fun p h => (he p).1 (by simpa using h)) (fun p h => (he p).2 (by simpa using h)))
      (fun _ => rfl) (fun _ => rfl) (fun p hp => ?_) (fun p hp => ?_) X y
    · have hup : isUpAt u T.slices (0, p) = true := by
        simpa [TangleDiagram.turnAt, TangleDiagram.topPoint] using hp
      exact ⟨fun s hs => hw.piece_of_isLeaving ((he p).2 hup) s hs,
        by simp [TangleDiagram.endPiece, hup]⟩
    · have hup : isUpAt u T.slices (0, p) = false := by
        simpa [TangleDiagram.turnAt, TangleDiagram.topPoint] using hp
      exact ⟨fun s _ => (hw.piece_of_isEntering ((he p).1 hup)).trans_le (Nat.zero_le _),
        by simp [TangleDiagram.endPiece, hup]⟩
  · have he : ∀ p : Fin (NonAssocWord.length v),
        (isUpAt u T.slices (T.slices.length, p) = true →
          isEntering u T.slices (T.bottomPoint p).1 = true) ∧
        (isUpAt u T.slices (T.slices.length, p) = false →
          isLeaving u T.slices (T.bottomPoint p).1 = true) := fun p => by
      constructor <;> intro h <;> simp [isEntering, isLeaving, TangleDiagram.bottomPoint, h]
    refine glue_stack_bottom (r := T.turnAt) (e := T.bottomPoint) hw.piece_injective hσ
      (injective_stack T T.bottomPoint (fun p q h => Fin.ext (congrArg (fun s => s.1.2) h)) _
        (fun p h => (he p).1 h) (fun p h => (he p).2 h))
      (fun _ => rfl) (fun _ => rfl) (fun p hp => ?_) (fun p hp => ?_) X z
    · have hup : isUpAt u T.slices (T.slices.length, p) = true := by
        simpa [TangleDiagram.turnAt, TangleDiagram.bottomPoint] using hp
      exact ⟨fun s _ => (hw.piece_of_isEntering ((he p).1 hup)).trans_le (Nat.zero_le _),
        by simp [TangleDiagram.endPiece, hup]⟩
    · have hup : isUpAt u T.slices (T.slices.length, p) = false := by
        simpa [TangleDiagram.turnAt, TangleDiagram.bottomPoint] using hp
      exact ⟨fun s hs => hw.piece_of_isLeaving ((he p).2 hup) s hs,
        by simp [TangleDiagram.endPiece, hup]⟩

/-- **The two ends carry actions**: at the top a product acts with its first factor on top, at the
bottom with its last factor lowest, and the two actions commute. -/
theorem stack_mul [Algebra ℚ R] {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)
    (Φ : CompletedChordAlgebra R (Fin 3))
    (y y' : CompletedChordAlgebra R (Fin (NonAssocWord.length u)))
    (z z' : CompletedChordAlgebra R (Fin (NonAssocWord.length v))) :
    T.stackTop (y * y') (T.integral Φ) = T.stackTop y (T.stackTop y' (T.integral Φ)) ∧
      T.stackBottom (z * z') (T.integral Φ) = T.stackBottom z' (T.stackBottom z (T.integral Φ)) ∧
      T.stackTop y (T.stackBottom z (T.integral Φ)) =
        T.stackBottom z (T.stackTop y (T.integral Φ)) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : T.Strand → Option (Fin (NonAssocWord.length u)),
      ∀ s p, ρ s = some p ↔ T.topPoint p = s :=
    ⟨fun s => if h : s.1.1 = 0 ∧ s.1.2 < NonAssocWord.length u then some ⟨s.1.2, h.2⟩ else none,
      fun s p => ⟨fun h => by
        dsimp only at h
        split_ifs at h with h1
        obtain rfl := Option.some.inj h
        exact Subtype.ext (Prod.ext h1.1.symm rfl), fun h => by
        subst h
        exact dif_pos ⟨rfl, p.2⟩⟩⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : T.Strand → Option (Fin (NonAssocWord.length v)),
      ∀ s p, σ s = some p ↔ T.bottomPoint p = s :=
    ⟨fun s => if h : s.1.1 = T.slices.length ∧ s.1.2 < NonAssocWord.length v then
        some ⟨s.1.2, h.2⟩ else none,
      fun s p => ⟨fun h => by
        dsimp only at h
        split_ifs at h with h1
        obtain rfl := Option.some.inj h
        exact Subtype.ext (Prod.ext h1.1.symm rfl), fun h => by
        subst h
        exact dif_pos ⟨rfl, p.2⟩⟩⟩
  have hI : T.integral Φ =
      TangleSeries.mk (glue R (T.piece T.walk) T.turnAt (List.ofFn (T.levelValue Φ)).prod) := rfl
  simp only [hI, (stack_glue T hρ hσ).1, (stack_glue T hρ hσ).2, map_mul, mul_assoc, and_self]

/-! ### Connected sums along every component and the normalisations -/

/-- On one circle it is the product with the series given. -/
theorem connectedSumEach_one_circle (a : Fin 1 → Space.Completed R 1)
    (x : Space.Completed R 1) : connectedSumEach a x = a 0 * x :=
  (Space.Completed.mul_eq_connectedSum (a 0) x).symm

/-- On two circles the first series is joined to the first circle, the second to the second. -/
theorem connectedSumEach_two (a : Fin 2 → Space.Completed R 1) (x : Space.Completed R 2) :
    connectedSumEach a x =
      Space.Completed.connectedSum 0 (a 0) (Space.Completed.connectedSum 1 (a 1) x) :=
  rfl

/-- Joining units changes nothing. -/
theorem connectedSumEach_one {k : ℕ} (x : Space.Completed R k) : connectedSumEach 1 x = x := by
  unfold connectedSumEach
  induction List.finRange k with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, Pi.one_apply, Space.Completed.connectedSum_one]

/-- The components may be taken in any order. -/
theorem connectedSumEach_perm {k : ℕ} (a : Fin k → Space.Completed R 1) {l : List (Fin k)}
    (h : l.Perm (List.finRange k)) (x : Space.Completed R k) :
    l.foldr (fun i y => Space.Completed.connectedSum i (a i) y) x = connectedSumEach a x :=
  Space.Completed.foldr_connectedSum_perm a h x

/-- A series given for one component alone is joined to that component. -/
theorem connectedSumEach_update {k : ℕ} (i : Fin k) (c : Space.Completed R 1)
    (x : Space.Completed R k) :
    connectedSumEach (Function.update 1 i c) x = Space.Completed.connectedSum i c x := by
  have key : ∀ l : List (Fin k), l.Nodup →
      l.foldr (fun j y => Space.Completed.connectedSum j
        (Function.update (1 : Fin k → Space.Completed R 1) i c j) y) x =
        if i ∈ l then Space.Completed.connectedSum i c x else x := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      intro h
      rw [List.foldr_cons, ih (List.nodup_cons.1 h).2]
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, if_neg (List.nodup_cons.1 h).1, if_pos List.mem_cons_self]
      · rw [Function.update_of_ne hj, Pi.one_apply, Space.Completed.connectedSum_one]
        simp [Ne.symm hj]
  exact (key _ (List.nodup_finRange k)).trans (if_pos (List.mem_finRange i))

/-- Powers of the inverse value at the unknot by the numbers of maxima give back the
isotopy-invariant normalisation. -/
theorem connectedSumEach_numMaxima [Algebra ℚ R] {k : ℕ} (D : ParenthesizedDiagram k)
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    connectedSumEach (fun i => Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ D.numMaxima i)
        (D.combinatorialIntegral Φ) =
      D.normalizedCombinatorialIntegral Φ :=
  rfl

open Kontsevich.CombinatorialIntegralSanity (integral_circle isUnit_humpValue) in
/-- With one factor `ν⁻¹` the hump becomes `1`, and the circle gets `ν⁻¹`. -/
theorem connectedSumEach_unknots [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    connectedSumEach (fun _ => Ring.inverse (ParenthesizedDiagram.humpValue Φ))
        (ParenthesizedDiagram.hump.combinatorialIntegral Φ) = 1 ∧
      connectedSumEach (fun _ => Ring.inverse (ParenthesizedDiagram.humpValue Φ))
          (Kontsevich.ParenthesizedDiagramSanity.circle.combinatorialIntegral Φ) =
        Ring.inverse (ParenthesizedDiagram.humpValue Φ) := by
  constructor
  · rw [connectedSumEach_one_circle]
    exact Ring.inverse_mul_cancel _ (isUnit_humpValue Φ hΦ)
  · rw [connectedSumEach_one_circle, integral_circle, mul_one]

open Kontsevich.CombinatorialIntegralSanity (isUnit_humpValue) in
/-- On the Hopf link both circles get their factor. -/
theorem connectedSumEach_hopf [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    Space.Completed.connectedSum 0 (ParenthesizedDiagram.humpValue Φ)
        (Space.Completed.connectedSum 1 (ParenthesizedDiagram.humpValue Φ)
          (connectedSumEach (fun _ => Ring.inverse (ParenthesizedDiagram.humpValue Φ))
            ((Kontsevich.ParenthesizedDiagramSanity.hopf true).combinatorialIntegral Φ))) =
      (Kontsevich.ParenthesizedDiagramSanity.hopf true).combinatorialIntegral Φ := by
  have hi := Ring.mul_inverse_cancel _ (isUnit_humpValue Φ hΦ)
  rw [connectedSumEach_two, Space.Completed.connectedSum_connectedSum_comm 1 0,
    ← Space.Completed.connectedSum_mul, hi, Space.Completed.connectedSum_one,
    ← Space.Completed.connectedSum_mul, hi, Space.Completed.connectedSum_one]

/-- It is the isotopy-invariant normalisation of the diagrams of links. -/
theorem unknotNormalizedIntegral_eq [Algebra ℚ R] {k : ℕ} (D : ParenthesizedDiagram k)
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    unknotNormalizedIntegral D Φ = D.normalizedCombinatorialIntegral Φ :=
  rfl

open Kontsevich.CombinatorialIntegralSanity (isUnit_humpValue numMaxima_values integral_circle) in
/-- The hump has two maxima and the circle one, so both get `ν⁻¹`. -/
theorem unknotNormalizedIntegral_unknots [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    unknotNormalizedIntegral ParenthesizedDiagram.hump Φ =
        Ring.inverse (ParenthesizedDiagram.humpValue Φ) ∧
      unknotNormalizedIntegral Kontsevich.ParenthesizedDiagramSanity.circle Φ =
        Ring.inverse (ParenthesizedDiagram.humpValue Φ) := by
  constructor <;> rw [unknotNormalizedIntegral, connectedSumEach_one_circle]
  · rw [numMaxima_values.1, pow_two, mul_assoc]
    exact (congrArg (Ring.inverse (ParenthesizedDiagram.humpValue Φ) * ·)
      (Ring.inverse_mul_cancel _ (isUnit_humpValue Φ hΦ))).trans (mul_one _)
  · rw [numMaxima_values.2.1, integral_circle, pow_one, mul_one]

open Kontsevich.CombinatorialIntegralSanity (normalized_hopf) in
/-- The maxima are counted component by component: on the Hopf link each circle has one, and
joining `ν` once to each gives back the integral. -/
theorem unknotNormalizedIntegral_hopf [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    Space.Completed.connectedSum 0 (ParenthesizedDiagram.humpValue Φ)
        (Space.Completed.connectedSum 1 (ParenthesizedDiagram.humpValue Φ)
          (unknotNormalizedIntegral (Kontsevich.ParenthesizedDiagramSanity.hopf true) Φ)) =
      (Kontsevich.ParenthesizedDiagramSanity.hopf true).combinatorialIntegral Φ :=
  (unknotNormalizedIntegral_eq _ Φ).symm ▸ normalized_hopf Φ hΦ

end StandardForms.AssociatorIndependence.Sanity

end
