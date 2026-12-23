import Canon.Topology.Knot.FiniteType.Vassiliev
import Canon.Topology.Knot.FiniteType.Vassiliev.PrintQuotient
import Canon.Topology.Knot.FiniteType.Vassiliev.Widening.Agreement
import Canon.Topology.Knot.FiniteType.Vassiliev.Widening.FurtherChecks4
import Canon.Lemmas.Vassiliev.TwoLoops
import Canon.Topology.Knot.FiniteType.ChordDiagram.Symbol.Widening.Agreement
import Canon.Lemmas.FiniteTypeBound.FootMoves
import Canon.Lemmas.Lie.DiagonalForm
import Canon.Lemmas.Lie.MatchingCentral
import Canon.Lemmas.Lie.MatchingRotate
import Canon.Lemmas.Lie.MatchingStateSum
import Canon.Lemmas.Lie.TensorPower
import Canon.Lemmas.Lie.Sl2TraceBasis
import Canon.Knot.ChordEmbedding
import Canon.Lemmas.Knot.SingularKnotFields
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.Polynomial.Basic

/-!
# Tests for chord diagrams with an isolated chord and the reduced algebra `Aʳ`

`LinearChordDiagram.HasIsolatedChord` on the diagrams with one and two chords, its printed form
(a chord met by no other chord) and its behaviour under connected sum;
`ReducedChordDiagramAlgebra`: the relations that hold in it, `Aʳ₁ = 0`, and the crossed diagram
with two chords, which is not zero (a weight system of degree two with values in the dual
numbers detects it).

Linear chord diagrams themselves (sections `LinearDiagram`, `Concat`, `LineAlgebra`): the matching
of the `2n` endpoints, the diagrams with at most two chords, concatenation and its unit, and the
algebra `A(↑)` with its universal property, its grading by the number of chords and the map to
`A(○)` that closes the line.

Four-term quadruples (section `FourTerm`): the quadruple of the crossed and the nested diagram
with two chords, a quadruple with three chords, and quadruples that are not four-term.

Kontsevich's weight `LinearChordDiagram.lieWeight` of a metrized Lie algebra (section
`LieWeight`): the sum over the colourings of the chords, the values on the diagrams with at most
two chords and on the three-chord diagram of the source, the independence of the basis, the
Casimir element of one chord and its centrality, an abelian example evaluated by a character, and
`sl₂` with its trace form evaluated in the defining representation, where the crossed and the
nested diagram have different weights.

Chord diagrams on the circle (section `Circle`): every diagram is a closed-up linear one, two
linear diagrams close up to the same diagram exactly when they differ by a rotation of the
endpoints, the diagrams of order at most `2`, and the two diagrams with three chords of §4.7.
Section `Closing`: the linear diagrams with one closure are equal in `A(↑)`, which is therefore
commutative and isomorphic to `A(○)`, and `A(↑)` is the span of the linear diagrams modulo the
linear four-term relations; its degree-`n` piece is the span of the diagrams with `n` chords
modulo the four-term relations among them.

Weight systems (section `WeightSystem`): the spaces of degree `0`, `1` and `2`, the comparison
with functions on the diagrams of one degree, and the independence of the spaces of different
degrees.  In degree `3` (section `DegreeThree`) the space is free of rank one.

The two presentations of `Aʳ` (section `ReducedLink`): it is `A(○)` modulo the ideal generated
by the diagram with one chord.
-/

namespace VassilievSanity

open LinearChordDiagram

/-- The diagram `Θ` with one chord `{0, 1}`. -/
def theta : LinearChordDiagram where
  degree := 1
  pair i := if i < 2 then 1 - i else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- The nested diagram `{0, 3}, {1, 2}`. -/
def nested : LinearChordDiagram where
  degree := 2
  pair i := if i < 4 then 3 - i else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- The crossed diagram `{0, 2}, {1, 3}`. -/
def crossed : LinearChordDiagram where
  degree := 2
  pair i := if i < 4 then (i + 2) % 4 else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- Instance: the only chord of `Θ` is isolated. -/
theorem hasIsolatedChord_theta : theta.HasIsolatedChord :=
  ⟨0, by decide, fun k h1 h2 => absurd (show k < 1 from h2) (by omega)⟩

/-- Instance: the inner chord `{1, 2}` of the nested diagram is isolated. -/
theorem hasIsolatedChord_nested : nested.HasIsolatedChord :=
  ⟨1, by decide, fun k h1 h2 => absurd (show k < 2 from h2) (by omega)⟩

/-- Non-instance: in the crossed diagram each chord meets the other. -/
theorem not_hasIsolatedChord_crossed : ¬ crossed.HasIsolatedChord := by
  rintro ⟨i, hi, h⟩
  by_cases h4 : i < 4
  · interval_cases i
    · exact absurd (h 1 (by decide) (by decide)).2 (by decide)
    · exact absurd (h 2 (by decide) (by decide)).1 (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  · have := (crossed.pair_eq_self i).2 (by show 2 * 2 ≤ i; omega)
    omega

/-- Degenerate case: the empty diagram has no chord, so no isolated chord. -/
theorem not_hasIsolatedChord_empty : ¬ empty.HasIsolatedChord := by
  rintro ⟨i, hi, -⟩
  exact absurd hi (lt_irrefl i)

/-- Property: the chord that witnesses `HasIsolatedChord` is named by its smaller endpoint, an
endpoint below `2n`. -/
theorem exists_lt_of_hasIsolatedChord (D : LinearChordDiagram) (h : D.HasIsolatedChord) :
    ∃ i < 2 * D.degree, i < D.pair i ∧ D.pair i < 2 * D.degree := by
  obtain ⟨i, hi, -⟩ := h
  have h1 : i < 2 * D.degree := by
    by_contra h'
    have := (D.pair_eq_self i).2 (by omega)
    omega
  refine ⟨i, h1, hi, ?_⟩
  by_contra h'
  have := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at this
  omega

/-- Agreement with the printed definition: `D` has an isolated chord exactly when some chord
`{i, pair i}` is met by no other chord, two chords meeting when their endpoints alternate along
the line. -/
theorem hasIsolatedChord_iff_exists_forall_not_alternating (D : LinearChordDiagram) :
    D.HasIsolatedChord ↔ ∃ i, i < D.pair i ∧ ∀ j, j < D.pair j →
      ¬ (i < j ∧ j < D.pair i ∧ D.pair i < D.pair j) ∧
      ¬ (j < i ∧ i < D.pair j ∧ D.pair j < D.pair i) := by
  refine exists_congr fun i => and_congr_right fun hi =>
    ⟨fun h j hj => ⟨?_, ?_⟩, fun h k h1 h2 => ?_⟩
  · rintro ⟨h1, h2, h3⟩
    have := (h j h1 h2).2
    omega
  · rintro ⟨h1, h2, h3⟩
    have := (h (D.pair j) h2 h3).1
    rw [D.pair_pair] at this
    omega
  · have hne : D.pair k ≠ D.pair i := fun e => by
      have := congrArg D.pair e
      rw [D.pair_pair, D.pair_pair] at this
      omega
    have hne' : D.pair k ≠ i := fun e => by
      have := congrArg D.pair e
      rw [D.pair_pair] at this
      omega
    rcases lt_trichotomy k (D.pair k) with hk | hk | hk
    · have := (h k hk).1
      omega
    · have h3 : 2 * D.degree ≤ k := (D.pair_eq_self k).1 hk.symm
      have h4 : ¬ 2 * D.degree ≤ D.pair i := fun h5 => by
        have := (D.pair_eq_self (D.pair i)).2 h5
        rw [D.pair_pair] at this
        omega
      omega
    · have h5 := (h (D.pair k) (by rw [D.pair_pair]; exact hk)).2
      rw [D.pair_pair] at h5
      omega

/-- Property: a connected sum `D · E` has an isolated chord as soon as `D` has one. -/
theorem hasIsolatedChord_concat_left (D E : LinearChordDiagram) (h : D.HasIsolatedChord) :
    (D.concat E).HasIsolatedChord := by
  obtain ⟨i, hi, h'⟩ := h
  have h1 : i < 2 * D.degree := by
    by_contra h''
    have := (D.pair_eq_self i).2 (by omega)
    omega
  have e1 : (D.concat E).pair i = D.pair i := if_pos h1
  refine ⟨i, by rw [e1]; exact hi, fun k hk1 hk2 => ?_⟩
  rw [e1] at hk2 ⊢
  have h2 : D.pair i < 2 * D.degree := by
    by_contra h''
    have := (D.pair_eq_self (D.pair i)).2 (by omega)
    rw [D.pair_pair] at this
    omega
  have e2 : (D.concat E).pair k = D.pair k := if_pos (by omega)
  rw [e2]
  exact h' k hk1 hk2

/-- Property: a connected sum `E · D` has an isolated chord as soon as `D` has one. -/
theorem hasIsolatedChord_concat_right (D E : LinearChordDiagram) (h : D.HasIsolatedChord) :
    (E.concat D).HasIsolatedChord := by
  obtain ⟨i, hi, h'⟩ := h
  have e1 : (E.concat D).pair (i + 2 * E.degree) = D.pair i + 2 * E.degree := by
    show (if i + 2 * E.degree < 2 * E.degree then _ else _) = _
    rw [if_neg (by omega), Nat.add_sub_cancel]
  refine ⟨i + 2 * E.degree, by rw [e1]; omega, fun k hk1 hk2 => ?_⟩
  rw [e1] at hk2 ⊢
  have e2 : (E.concat D).pair k = D.pair (k - 2 * E.degree) + 2 * E.degree := by
    show (if k < 2 * E.degree then _ else _) = _
    rw [if_neg (by omega)]
  rw [e2]
  have := h' (k - 2 * E.degree) (by omega) (by omega)
  omega

section Algebra

variable (R : Type) [CommRing R]

/-- The class in `Aʳ` of a linear chord diagram. -/
noncomputable def cls (D : LinearChordDiagram) : ReducedChordDiagramAlgebra R :=
  RingQuot.mkAlgHom R _ (MonoidAlgebra.of R LinearChordDiagram D)

/-- Value: the product of `Aʳ` is the connected sum of diagrams. -/
theorem cls_concat (D E : LinearChordDiagram) : cls R (D.concat E) = cls R D * cls R E := by
  rw [cls, cls, cls, ← map_mul, ← of_concat]

/-- Value: the empty diagram is the unit of `Aʳ`. -/
theorem cls_empty : cls R empty = 1 := by
  rw [cls, of_empty, map_one]

/-- Value (1T): a diagram with an isolated chord is zero in `Aʳ`. -/
theorem cls_eq_zero_of_hasIsolatedChord {D : LinearChordDiagram} (h : D.HasIsolatedChord) :
    cls R D = 0 := by
  rw [cls, RingQuot.mkAlgHom_rel R (reducedRel.isolated h), map_zero]

/-- Value: the chord diagram with a single chord is zero in `Aʳ`, so that `Aʳ₁ = 0`. -/
theorem cls_theta : cls R theta = 0 := cls_eq_zero_of_hasIsolatedChord R hasIsolatedChord_theta

/-- Value: the nested diagram with two chords is zero in `Aʳ`. -/
theorem cls_nested : cls R nested = 0 := cls_eq_zero_of_hasIsolatedChord R hasIsolatedChord_nested

/-- Value: two cuts of the same diagram on the circle have the same class in `Aʳ`. -/
theorem cls_eq_of_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) :
    cls R D = cls R E :=
  RingQuot.mkAlgHom_rel R (reducedRel.rotate h)

/-- Value (4T): the four-term relation holds in `Aʳ`. -/
theorem cls_fourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄) :
    cls R D₂ + cls R D₄ = cls R D₁ + cls R D₃ := by
  simp only [cls, ← map_add]
  exact RingQuot.mkAlgHom_rel R (reducedRel.fourTerm h)

/-- Property: `Aʳ` is spanned, as a module, by the classes of chord diagrams. -/
theorem span_range_cls : Submodule.span R (Set.range (cls R)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (reducedRel R) x
  induction y using MonoidAlgebra.induction_on with
  | of D => exact Submodule.subset_span ⟨D, rfl⟩
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

end Algebra

/-- The partner of an endpoint below `2n` is again below `2n`. -/
theorem pair_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at this
  omega

/-- Value: a linear chord diagram with two chords is parallel, crossed or nested. -/
theorem degree_two_cases (D : LinearChordDiagram) (h : D.degree = 2) :
    (D.pair 0 = 1 ∧ D.pair 1 = 0 ∧ D.pair 2 = 3 ∧ D.pair 3 = 2) ∨
      (D.pair 0 = 2 ∧ D.pair 1 = 3 ∧ D.pair 2 = 0 ∧ D.pair 3 = 1) ∨
      (D.pair 0 = 3 ∧ D.pair 1 = 2 ∧ D.pair 2 = 1 ∧ D.pair 3 = 0) := by
  have key : ∀ i j, D.pair i = j → D.pair j = i := fun i j e => by rw [← e, D.pair_pair]
  have lt : ∀ i < 4, D.pair i < 4 := fun i hi => by
    have := pair_lt D (i := i) (by omega)
    omega
  have ne : ∀ i < 4, D.pair i ≠ i := fun i hi e => by
    have := (D.pair_eq_self i).1 e
    omega
  have l0 := lt 0 (by norm_num); have l1 := lt 1 (by norm_num)
  have l2 := lt 2 (by norm_num); have l3 := lt 3 (by norm_num)
  have n0 := ne 0 (by norm_num); have n1 := ne 1 (by norm_num)
  have n2 := ne 2 (by norm_num); have n3 := ne 3 (by norm_num)
  rcases (by omega : D.pair 0 = 1 ∨ D.pair 0 = 2 ∨ D.pair 0 = 3) with e | e | e
  · have e1 := key 0 1 e
    have k20 := key 2 0; have k21 := key 2 1; have k23 := key 2 3
    exact Or.inl (by omega)
  · have e1 := key 0 2 e
    have k10 := key 1 0; have k12 := key 1 2; have k13 := key 1 3
    exact Or.inr (Or.inl (by omega))
  · have e1 := key 0 3 e
    have k10 := key 1 0; have k12 := key 1 2; have k13 := key 1 3
    exact Or.inr (Or.inr (by omega))

/-- A diagram with two chords whose first chord is `{0, 2}` is crossed: it has no isolated
chord. -/
theorem not_hasIsolatedChord_of_pair_zero (D : LinearChordDiagram) (h : D.degree = 2)
    (h0 : D.pair 0 = 2) : ¬ D.HasIsolatedChord := by
  rintro ⟨i, hi, hk⟩
  rcases degree_two_cases D h with ⟨e, -⟩ | ⟨-, e1, e2, e3⟩ | ⟨e, -⟩
  · omega
  · by_cases h4 : i < 4
    · interval_cases i
      · have := (hk 1 (by norm_num) (by omega)).2
        omega
      · have := (hk 2 (by norm_num) (by omega)).1
        omega
      · omega
      · omega
    · have := (D.pair_eq_self i).2 (by omega)
      omega
  · omega

/-- The weight of a diagram in the dual numbers `ℚ[ε]`: `1` for a diagram without chords, `ε` for
a crossed diagram with two chords, `0` otherwise. -/
noncomputable def crossWeight (D : LinearChordDiagram) : DualNumber ℚ :=
  if D.degree = 0 then 1 else if D.degree = 2 ∧ D.pair 0 = 2 then DualNumber.eps else 0

/-- The algebra map `Aʳ → ℚ[ε]` that sends the empty diagram to `1`, the crossed diagram with two
chords to `ε` and every other diagram to `0`: a weight system of degree at most `2`. -/
noncomputable def crossHom : ReducedChordDiagramAlgebra ℚ →ₐ[ℚ] DualNumber ℚ :=
  RingQuot.liftAlgHom ℚ ⟨liftMul ℚ crossWeight (show crossWeight empty = 1 from if_pos rfl)
    (show ∀ D E, crossWeight (D.concat E) = crossWeight D * crossWeight E from fun D E => by
      have hd : (D.concat E).degree = D.degree + E.degree := rfl
      have hp : (D.concat E).pair 0 =
          if 0 < 2 * D.degree then D.pair 0 else E.pair (0 - 2 * D.degree) + 2 * D.degree := rfl
      unfold crossWeight
      rw [hd, hp]
      by_cases hD : D.degree = 0
      · simp [hD]
      · by_cases hE : E.degree = 0
        · simp [hD, hE, Nat.pos_of_ne_zero hD]
        · have h1 : ¬ (D.degree + E.degree = 0) := by omega
          have h2 : (0 : ℕ) < 2 * D.degree := by omega
          rw [if_neg hD, if_neg hE, if_neg h1, if_pos h2]
          have h3 : ¬ (D.degree + E.degree = 2 ∧ D.pair 0 = 2) := by
            rintro ⟨h4, h5⟩
            have := pair_lt D (i := 0) (by omega)
            omega
          rw [if_neg h3]
          split_ifs <;> simp [DualNumber.eps_mul_eps]), fun {x y} h => by
    refine reducedRel.map_eq _ ?_ ?_ ?_ h
    · intro D₁ D₂ D₃ D₄ hF
      simp only [liftMul_of]
      obtain ⟨h2, h3, h4, a, b, ha, hab, hb, e2, e3, e4⟩ := hF
      unfold crossWeight
      rw [h2, h3, h4]
      by_cases hd : D₁.degree = 2
      · have ha4 : a < 4 := by
          by_contra h'
          have := (D₁.pair_eq_self a).2 (by omega)
          omega
        have hb4 : b < 4 := by
          have := pair_lt D₁ (i := a) (by omega)
          omega
        rcases degree_two_cases D₁ hd with
            ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ <;>
          interval_cases a <;> interval_cases b <;>
          first
            | omega
            | simp [hd, e2, e3, e4, Equiv.swap_apply_def, p0, p1]
      · by_cases hd0 : D₁.degree = 0
        · simp [hd0]
        · simp [hd, hd0]
    · intro D E hr
      simp only [liftMul_of]
      unfold crossWeight
      rw [hr.1]
      by_cases hd : D.degree = 2
      · have h0 := hr.2 0 (by omega)
        rw [hd] at h0
        rcases degree_two_cases D hd with ⟨p0, p1, -, -⟩ | ⟨p0, p1, -, -⟩ | ⟨p0, p1, -, -⟩ <;>
          simp [hd, h0, p0, p1]
      · simp [hd]
    · intro D hD
      simp only [liftMul_of]
      unfold crossWeight
      have h0 : D.degree ≠ 0 := fun h0 => by
        obtain ⟨i, hi, -⟩ := hD
        have := (D.pair_eq_self i).2 (by omega)
        omega
      rw [if_neg h0, if_neg]
      rintro ⟨h2, h3⟩
      exact not_hasIsolatedChord_of_pair_zero D h2 h3 hD⟩

/-- Value of `crossHom` on the class of a diagram. -/
theorem crossHom_cls (D : LinearChordDiagram) : crossHom (cls ℚ D) = crossWeight D := by
  rw [crossHom, cls, RingQuot.liftAlgHom_mkAlgHom_apply, liftMul_of]

/-- Value: the crossed diagram with two chords is not zero in `Aʳ`; with `cls_theta` and
`cls_nested` this is the printed `Aʳ₁ = 0` and `Aʳ₂` spanned by the crossed diagram. -/
theorem cls_crossed_ne_zero : cls ℚ crossed ≠ 0 := fun h => by
  have h1 := congrArg crossHom h
  rw [crossHom_cls, map_zero] at h1
  have h2 : crossWeight crossed = DualNumber.eps := by
    unfold crossWeight
    rw [if_neg (by decide), if_pos ⟨rfl, by decide⟩]
  rw [h2] at h1
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h1 : (1 : ℚ) = 0)

/-- Value: the unit and the crossed diagram are linearly independent in `Aʳ` over `ℚ`. -/
theorem linearIndependent_one_cls_crossed :
    LinearIndependent ℚ ![(1 : ReducedChordDiagramAlgebra ℚ), cls ℚ crossed] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h1 := congrArg crossHom h
  have h2 : crossWeight crossed = DualNumber.eps := by
    unfold crossWeight
    rw [if_neg (by decide), if_pos ⟨rfl, by decide⟩]
  rw [map_add, map_smul, map_smul, map_one, crossHom_cls, h2, map_zero] at h1
  have hf := congrArg TrivSqZeroExt.fst h1
  have hs := congrArg TrivSqZeroExt.snd h1
  simp at hf hs
  exact ⟨hf, hs⟩

section LinearDiagram

/-- The partner map is injective: it is an involution. -/
theorem pair_injective (D : LinearChordDiagram) : Function.Injective D.pair :=
  Function.LeftInverse.injective D.pair_pair

/-- An endpoint below `2n` is not its own partner: the `2n` marked points are matched in pairs. -/
theorem pair_ne_self (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) : D.pair i ≠ i :=
  fun e => absurd ((D.pair_eq_self i).1 e) (by omega)

/-- The word of a diagram: label each endpoint by the smaller endpoint of its chord.  Each letter
occurs exactly twice, at the two endpoints of the chord. -/
theorem min_pair_eq_iff (D : LinearChordDiagram) (i j : ℕ) :
    min j (D.pair j) = min i (D.pair i) ↔ j = i ∨ j = D.pair i := by
  constructor
  · intro h
    have hj := D.pair_pair j
    have hi := D.pair_pair i
    rcases le_total j (D.pair j) with h1 | h1 <;> rcases le_total i (D.pair i) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2] at h
      exact Or.inl h
    · rw [min_eq_left h1, min_eq_right h2] at h
      exact Or.inr h
    · rw [min_eq_right h1, min_eq_left h2] at h
      right
      rw [← h, hj]
    · rw [min_eq_right h1, min_eq_right h2] at h
      exact Or.inl (pair_injective D h)
  · rintro (rfl | rfl)
    · rfl
    · rw [D.pair_pair, min_comm]

/-- A linear chord diagram is its number of chords together with the matching of the `2n`
endpoints. -/
theorem eq_of_pair_eq {D E : LinearChordDiagram} (hd : D.degree = E.degree)
    (h : ∀ i < 2 * D.degree, D.pair i = E.pair i) : D = E := by
  refine LinearChordDiagram.ext hd (funext fun i => ?_)
  by_cases hi : i < 2 * D.degree
  · exact h i hi
  · rw [(D.pair_eq_self i).2 (by omega), (E.pair_eq_self i).2 (by omega)]

/-- For every `n` there is a linear chord diagram with `n` chords, for instance `n` chords side
by side. -/
theorem exists_degree_eq (n : ℕ) : ∃ D : LinearChordDiagram, D.degree = n := by
  induction n with
  | zero => exact ⟨empty, rfl⟩
  | succ n ih =>
    obtain ⟨D, rfl⟩ := ih
    exact ⟨D.concat theta, rfl⟩

/-- Value: the only linear chord diagram without chords is the empty one. -/
theorem eq_empty_of_degree_eq_zero (D : LinearChordDiagram) (h : D.degree = 0) : D = empty :=
  eq_of_pair_eq h fun i hi => absurd hi (by omega)

/-- Value: a linear chord diagram with one chord matches the endpoints `0` and `1`. -/
theorem pair_of_degree_eq_one (D : LinearChordDiagram) (h : D.degree = 1) :
    D.pair 0 = 1 ∧ D.pair 1 = 0 := by
  have h0 := pair_lt D (i := 0) (by omega)
  have h1 := pair_lt D (i := 1) (by omega)
  have n0 := pair_ne_self D (i := 0) (by omega)
  have n1 := pair_ne_self D (i := 1) (by omega)
  omega

/-- Value: there is exactly one linear chord diagram with one chord. -/
theorem eq_theta_of_degree_eq_one (D : LinearChordDiagram) (h : D.degree = 1) : D = theta := by
  obtain ⟨h0, h1⟩ := pair_of_degree_eq_one D h
  refine eq_of_pair_eq h fun i hi => ?_
  have hi2 : i < 2 := by omega
  interval_cases i
  · exact h0
  · exact h1

/-- Value: the three linear chord diagrams with two chords are different. -/
theorem theta_concat_theta_ne_crossed_ne_nested :
    theta.concat theta ≠ crossed ∧ theta.concat theta ≠ nested ∧ crossed ≠ nested := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg (fun D : LinearChordDiagram => D.pair 0) h) (by decide)
  · exact absurd (congrArg (fun D : LinearChordDiagram => D.pair 0) h) (by decide)
  · exact absurd (congrArg (fun D : LinearChordDiagram => D.pair 0) h) (by decide)

end LinearDiagram

section Concat

/-- The empty diagram has no chords. -/
theorem degree_empty : empty.degree = 0 := rfl

/-- The number of chords is additive under concatenation. -/
theorem degree_concat (D E : LinearChordDiagram) : (D.concat E).degree = D.degree + E.degree :=
  rfl

/-- In `D · E` the endpoints of `D` come first and keep their matching. -/
theorem concat_pair_of_lt (D E : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    (D.concat E).pair i = D.pair i :=
  if_pos hi

/-- In `D · E` the endpoints of `E` follow those of `D`, matched as in `E`. -/
theorem concat_pair_add (D E : LinearChordDiagram) (i : ℕ) :
    (D.concat E).pair (2 * D.degree + i) = 2 * D.degree + E.pair i := by
  show (if 2 * D.degree + i < 2 * D.degree then _ else _) = _
  rw [if_neg (by omega), Nat.add_sub_cancel_left, add_comm]

/-- The empty diagram is a left unit for concatenation. -/
theorem empty_concat (D : LinearChordDiagram) : empty.concat D = D :=
  eq_of_pair_eq (Nat.zero_add _) fun i _ => by
    have h := concat_pair_add empty D i
    simp only [degree_empty, mul_zero, zero_add] at h
    exact h

/-- The empty diagram is a right unit for concatenation. -/
theorem concat_empty (D : LinearChordDiagram) : D.concat empty = D :=
  eq_of_pair_eq (Nat.add_zero _) fun i hi =>
    concat_pair_of_lt D empty (by simpa only [degree_concat, degree_empty, add_zero] using hi)

/-- Concatenation is associative. -/
theorem concat_assoc (D E F : LinearChordDiagram) :
    (D.concat E).concat F = D.concat (E.concat F) := by
  refine eq_of_pair_eq (Nat.add_assoc _ _ _) fun i _ => ?_
  by_cases h1 : i < 2 * D.degree
  · rw [concat_pair_of_lt _ _ (by rw [degree_concat]; omega), concat_pair_of_lt _ _ h1,
      concat_pair_of_lt _ _ h1]
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * D.degree + k := ⟨i - 2 * D.degree, by omega⟩
    rw [concat_pair_add D (E.concat F) k]
    by_cases h2 : k < 2 * E.degree
    · rw [concat_pair_of_lt _ _ (by rw [degree_concat]; omega), concat_pair_add,
        concat_pair_of_lt _ _ h2]
    · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * E.degree + l := ⟨k - 2 * E.degree, by omega⟩
      rw [concat_pair_add E F l]
      have e : 2 * D.degree + (2 * E.degree + l) = 2 * (D.concat E).degree + l := by
        rw [degree_concat]; omega
      rw [e, concat_pair_add, degree_concat]
      omega

/-- Value: in `Θ · X`, with `X` the crossed diagram, the first chord is that of `Θ`; in `X · Θ`
the first chord is the chord `{0, 2}` of `X`.  So concatenation is not commutative on
diagrams. -/
theorem theta_concat_crossed_ne :
    (theta.concat crossed).pair 0 = 1 ∧ (crossed.concat theta).pair 0 = 2 ∧
      theta.concat crossed ≠ crossed.concat theta := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  exact absurd (congrArg (fun D : LinearChordDiagram => D.pair 0) h) (by decide)

end Concat

section LineAlgebra

variable (R : Type) [CommSemiring R]

/-- The class in `A(↑)` of a linear chord diagram. -/
noncomputable def lcls (D : LinearChordDiagram) : LinearChordDiagramAlgebra R :=
  RingQuot.mkAlgHom R _ (MonoidAlgebra.of R LinearChordDiagram D)

/-- Value: the product of `A(↑)` is the concatenation of diagrams. -/
theorem lcls_concat (D E : LinearChordDiagram) : lcls R (D.concat E) = lcls R D * lcls R E := by
  rw [lcls, lcls, lcls, ← map_mul, ← of_concat]

/-- Value: the empty diagram is the unit of `A(↑)`. -/
theorem lcls_empty : lcls R empty = 1 := by
  rw [lcls, of_empty, map_one]

/-- Value (4T): the linear four-term relation holds in `A(↑)`. -/
theorem lcls_fourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄) :
    lcls R D₂ + lcls R D₄ = lcls R D₁ + lcls R D₃ := by
  simp only [lcls, ← map_add]
  exact RingQuot.mkAlgHom_rel R (Rel.fourTerm h)

/-- Property: two diagrams by themselves are never an instance of the relation: each of its
instances has two diagrams on either side. So neither the moving of the cut nor concatenation is
one of its instances. -/
theorem not_rel_of_of (R : Type) [CommRing R] [Nontrivial R] (D E : LinearChordDiagram) :
    ¬ Rel R (MonoidAlgebra.of R _ D) (MonoidAlgebra.of R _ E) := fun h => by
  generalize hx : MonoidAlgebra.of R LinearChordDiagram D = x at h
  generalize hy : MonoidAlgebra.of R LinearChordDiagram E = y at h
  obtain ⟨h⟩ := h
  have h2 := congrArg (liftMul R (fun _ : LinearChordDiagram => (1 : R)) rfl
    fun _ _ => (mul_one _).symm) hx
  simp only [map_add, liftMul_of] at h2
  exact one_ne_zero (left_eq_add.1 h2)

/-- Property: the one-term relation is no instance of the relation: no diagram by itself is
related to `0`. -/
theorem not_rel_of_zero (R : Type) [CommRing R] [Nontrivial R] (D : LinearChordDiagram) :
    ¬ Rel R (MonoidAlgebra.of R _ D) 0 := fun h => by
  generalize hx : MonoidAlgebra.of R LinearChordDiagram D = x at h
  generalize hy : (0 : MonoidAlgebra R LinearChordDiagram) = y at h
  obtain ⟨h⟩ := h
  have h2 := congrArg (liftMul R (fun _ : LinearChordDiagram => (1 : R)) rfl
    fun _ _ => (mul_one _).symm) hx
  simp only [map_add, liftMul_of] at h2
  exact one_ne_zero (left_eq_add.1 h2)

/-- The universal property of `A(↑)`: a function `w` on linear chord diagrams with values in an
`R`-algebra that is multiplicative for concatenation, sends the empty diagram to `1` and satisfies
the four-term relation extends to exactly one algebra homomorphism on `A(↑)`.  No other relation
holds in `A(↑)`. -/
theorem existsUnique_algHom_lcls {A : Type} [Semiring A] [Algebra R A]
    (w : LinearChordDiagram → A) (hc : ∀ D E, w (D.concat E) = w D * w E) (he : w empty = 1)
    (h4 : ∀ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ → w D₂ + w D₄ = w D₁ + w D₃) :
    ∃! f : LinearChordDiagramAlgebra R →ₐ[R] A, ∀ D, f (lcls R D) = w D := by
  refine ⟨RingQuot.liftAlgHom R ⟨liftMul R w he hc, fun {x y} h => ?_⟩, fun D => ?_,
    fun g hg => ?_⟩
  · refine h.map_eq _ fun D₁ D₂ D₃ D₄ h => ?_
    simp only [liftMul_of]
    exact h4 _ _ _ _ h
  · rw [lcls, RingQuot.liftAlgHom_mkAlgHom_apply, liftMul_of]
  · refine RingQuot.ringQuot_ext' R _ _ (MonoidAlgebra.algHom_ext (fun D => ?_)
      (Subsingleton.elim _ _))
    show g (RingQuot.mkAlgHom R _ (MonoidAlgebra.of R _ D)) = _
    rw [AlgHom.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
      ← MonoidAlgebra.of_apply, liftMul_of]
    exact hg D

/-- Value: the number of chords is well defined on `A(↑)`: there is an algebra homomorphism to
`R[X]` taking the class of a diagram with `n` chords to `X ^ n`. -/
theorem exists_algHom_lcls_eq_X_pow :
    ∃ f : LinearChordDiagramAlgebra R →ₐ[R] Polynomial R,
      ∀ D, f (lcls R D) = Polynomial.X ^ D.degree := by
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_lcls R
    (fun D : LinearChordDiagram => (Polynomial.X : Polynomial R) ^ D.degree)
    (fun D E => pow_add _ _ _) (pow_zero _)
    (fun D₁ D₂ D₃ D₄ h => by simp only [h.1, h.2.1, h.2.2.1])
  exact ⟨f, hf⟩

/-- Value: there is no one-term relation in `A(↑)`: the diagram with one chord, which vanishes in
the reduced algebra `Aʳ`, has nonzero powers here. -/
theorem lcls_theta_pow_ne_zero [Nontrivial R] (n : ℕ) : lcls R theta ^ n ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_algHom_lcls_eq_X_pow R
  intro h
  have h1 := congrArg f h
  rw [map_pow, hf, map_zero, ← pow_mul, Polynomial.X_pow_eq_monomial,
    Polynomial.monomial_eq_zero_iff] at h1
  exact one_ne_zero h1

/-- Property: the class of a diagram with `n` chords lies in the degree-`n` piece
`(𝒜^fr_n)^long` of `A(↑)`. -/
theorem lcls_mem_degreePart (D : LinearChordDiagram) :
    lcls R D ∈ LinearChordDiagramAlgebra.degreePart R D.degree :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- Property: closing the line into a circle gives an algebra homomorphism `A(↑) → A(○)` taking
the class of a linear diagram to the class of the same diagram on the circle. -/
theorem exists_algHom_lcls_eq_circle (R : Type) [CommRing R] :
    ∃ f : LinearChordDiagramAlgebra R →ₐ[R] ChordDiagramAlgebra R,
      ∀ D, f (lcls R D) = RingQuot.mkAlgHom R (circleRel R)
          (MonoidAlgebra.of R LinearChordDiagram D) := by
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_lcls R
    (fun D : LinearChordDiagram =>
      (RingQuot.mkAlgHom R (circleRel R)
          (MonoidAlgebra.of R LinearChordDiagram D) : ChordDiagramAlgebra R))
    (fun D E => by rw [← map_mul, ← of_concat])
    (by rw [of_empty, map_one])
    (fun D₁ D₂ D₃ D₄ h => by
      simp only [← map_add]
      exact RingQuot.mkAlgHom_rel R (circleRel.fourTerm h))
  exact ⟨f, hf⟩

end LineAlgebra

section FourTerm

/-- The diagram with the three chords given by the partners `l` of the endpoints `0, …, 5`. -/
def ofSix (l : Fin 6 → Fin 6) (h : ∀ i, l (l i) = i) (h' : ∀ i, l i ≠ i) : LinearChordDiagram where
  degree := 3
  pair i := if hi : i < 6 then l ⟨i, hi⟩ else i
  pair_pair i := by
    by_cases hi : i < 6
    · simp only [hi, ↓reduceDIte, Fin.is_lt, Fin.eta, h]
    · simp only [hi, ↓reduceDIte]
  pair_eq_self i := by
    show _ ↔ 2 * 3 ≤ i
    by_cases hi : i < 6
    · rw [dif_pos hi]
      exact ⟨fun e => absurd (Fin.ext e) (h' ⟨i, hi⟩), fun e => absurd hi (by omega)⟩
    · rw [dif_neg hi]
      exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- The chords `{0, 2}, {1, 4}, {3, 5}`. -/
def fourTermE : LinearChordDiagram := ofSix ![2, 4, 0, 5, 1, 3] (by decide) (by decide)

/-- The chords `{0, 4}, {1, 2}, {3, 5}`. -/
def fourTermS : LinearChordDiagram := ofSix ![4, 2, 1, 5, 0, 3] (by decide) (by decide)

/-- The chords `{0, 4}, {1, 3}, {2, 5}`. -/
def fourTermN : LinearChordDiagram := ofSix ![4, 3, 5, 1, 0, 2] (by decide) (by decide)

/-- The chords `{0, 3}, {1, 4}, {2, 5}`. -/
def fourTermW : LinearChordDiagram := ofSix ![3, 4, 5, 0, 1, 2] (by decide) (by decide)

/-- Beyond its endpoints the partner map of a diagram is the identity. -/
theorem pair_of_le (D : LinearChordDiagram) {i : ℕ} (hi : 2 * D.degree ≤ i) : D.pair i = i :=
  (D.pair_eq_self i).2 hi

/-- Example: a four-term quadruple with three chords. The chord `{1, 4}` is fixed; the chord
from `2` ends just before `1`, just after `1`, just before `4` and just after `4`. -/
theorem isFourTerm_three : IsFourTerm fourTermE fourTermS fourTermN fourTermW := by
  refine ⟨rfl, rfl, rfl, 1, 4, by decide, by decide, by decide, fun i => ?_, fun i => ?_,
    fun i => ?_⟩
  · by_cases hi : i < 6
    · interval_cases i <;> decide
    · have hs : Equiv.swap (1 - 1) 1 i = i :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      rw [hs, pair_of_le fourTermS (show 2 * 3 ≤ i by omega),
        pair_of_le fourTermE (show 2 * 3 ≤ i by omega), hs]
  · by_cases hi : i < 6
    · interval_cases i <;> decide
    · have hψ : (if i = 4 - 1 then 1 - 1 else if 1 - 1 ≤ i ∧ i < 4 - 1 then i + 1 else i) = i := by
        rw [if_neg (by omega), if_neg (by omega)]
      rw [hψ, pair_of_le fourTermN (show 2 * 3 ≤ i by omega),
        pair_of_le fourTermE (show 2 * 3 ≤ i by omega)]
      show i = if i = 1 - 1 then 4 - 1 else if 1 ≤ i ∧ i < 4 then i - 1 else i
      rw [if_neg (by omega), if_neg (by omega)]
  · by_cases hi : i < 6
    · interval_cases i <;> decide
    · have hs : Equiv.swap (4 - 1) 4 i = i :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      rw [hs, pair_of_le fourTermW (show 2 * 3 ≤ i by omega),
        pair_of_le fourTermN (show 2 * 3 ≤ i by omega), hs]

/-- Example: with two chords the four diagrams of a quadruple are the crossed and the nested
diagram, each twice, and the relation says nothing. -/
theorem isFourTerm_crossed : IsFourTerm crossed nested nested crossed := by
  refine ⟨rfl, rfl, rfl, 1, 3, by decide, by decide, by decide, fun i => ?_, fun i => ?_,
    fun i => ?_⟩
  · by_cases hi : i < 4
    · interval_cases i <;> decide
    · have hs : Equiv.swap (1 - 1) 1 i = i :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      rw [hs, pair_of_le nested (show 2 * 2 ≤ i by omega),
        pair_of_le crossed (show 2 * 2 ≤ i by omega), hs]
  · by_cases hi : i < 4
    · interval_cases i <;> decide
    · have hψ : (if i = 3 - 1 then 1 - 1 else if 1 - 1 ≤ i ∧ i < 3 - 1 then i + 1 else i) = i := by
        rw [if_neg (by omega), if_neg (by omega)]
      rw [hψ, pair_of_le nested (show 2 * 2 ≤ i by omega),
        pair_of_le crossed (show 2 * 2 ≤ i by omega)]
      show i = if i = 1 - 1 then 3 - 1 else if 1 ≤ i ∧ i < 3 then i - 1 else i
      rw [if_neg (by omega), if_neg (by omega)]
  · by_cases hi : i < 4
    · interval_cases i <;> decide
    · have hs : Equiv.swap (3 - 1) 3 i = i :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      rw [hs, pair_of_le crossed (show 2 * 2 ≤ i by omega),
        pair_of_le nested (show 2 * 2 ≤ i by omega), hs]

/-- Non-example: a quadruple needs a chord `{a, b}` with `0 < a` and a second chord ending at
`a - 1`, so it does not start at a diagram with at most one chord. -/
theorem not_isFourTerm_of_degree_le_one {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : D₁.degree ≤ 1) :
    ¬ IsFourTerm D₁ D₂ D₃ D₄ := by
  rintro ⟨-, -, -, a, b, ha, hab, hb, -⟩
  have hb2 : ¬ 2 * D₁.degree ≤ b := fun hle => by
    have h1 := pair_of_le D₁ hle
    rw [← hb, D₁.pair_pair] at h1
    omega
  have ha2 : ¬ 2 * D₁.degree ≤ a := fun hle => by
    have h1 := pair_of_le D₁ hle
    omega
  omega

/-- Non-example: the order of the four diagrams matters; with the last two exchanged the
quadruple of `isFourTerm_three` is not a four-term quadruple. -/
theorem not_isFourTerm_three_swap : ¬ IsFourTerm fourTermE fourTermS fourTermW fourTermN := by
  rintro ⟨-, -, -, a, b, ha, hab, hb, h2, h3, -⟩
  have ha6 : a < 6 := by
    by_contra hle
    have h1 := pair_of_le fourTermE (show 2 * 3 ≤ a by omega)
    omega
  interval_cases a
  · have e : b = 4 := by rw [← hb]; decide
    subst e
    have := h3 0
    revert this
    decide
  · have e : b = 0 := by rw [← hb]; decide
    omega
  · have e : b = 5 := by rw [← hb]; decide
    subst e
    have := h2 0
    revert this
    decide
  · have e : b = 1 := by rw [← hb]; decide
    omega
  · have e : b = 3 := by rw [← hb]; decide
    omega

end FourTerm

section LieWeight

attribute [local instance] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra (ι)

variable {K L I : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype I] [DecidableEq I]
  (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hBs : B.IsSymm) (hBi : B.lieInvariant L)
  (b : Module.Basis I K L)

/-- Property: the weight as a sum over the colourings of the chords. If `c` names the chord of
each endpoint (two endpoints have the same name exactly when they are equal or paired, and every
name is used), the weight is the sum over the colourings `g` of the names of the ordered products
with `b (g (c p))` at the first and its dual vector at the second endpoint of each chord: the
`m^n` summands of the construction. -/
theorem lieWeight_eq_sum_chords {κ : Type*} [Fintype κ] [DecidableEq κ] (D : LinearChordDiagram)
    (c : Fin (2 * D.degree) → κ) (s : κ → Fin (2 * D.degree)) (hcs : ∀ k, c (s k) = k)
    (hc : ∀ p q : Fin (2 * D.degree), c p = c q ↔ q = p ∨ (q : ℕ) = D.pair p) :
    D.lieWeight B hB hBs hBi b = ∑ g : κ → I, (List.ofFn fun p : Fin (2 * D.degree) =>
      ι K (if (p : ℕ) < D.pair p then b (g (c p)) else B.dualBasis hB b (g (c p)))).prod :=
  Finset.sum_filter_pair_eq_sum_comp D.pair c s hcs hc _

/-- Value: the empty diagram has weight `1`, the empty product. -/
theorem lieWeight_empty : empty.lieWeight B hB hBs hBi b = 1 := by
  rw [lieWeight_eq_sum_chords B hB hBs hBi b empty (κ := Empty) (fun p => (p : Fin 0).elim0)
    (fun k => k.elim) (fun k => k.elim) (fun p => (p : Fin 0).elim0), Fintype.sum_unique]
  rfl

/-- Value (the first example of §6.1.1): the weight of the diagram with one chord is the
quadratic Casimir element `c = ∑ eᵢ eᵢ*` of the form. -/
theorem lieWeight_oneChord : theta.lieWeight B hB hBs hBi b =
    ∑ i, ι K (b i) * ι K (B.dualBasis hB b i) := by
  rw [lieWeight_eq_sum_chords B hB hBs hBi b theta (fun _ => ()) (fun _ => ⟨0, by decide⟩)
    (fun _ => rfl) (by decide), ← (Equiv.funUnique Unit I).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (List.ofFn (n := 2) _).prod = _
  simp [List.ofFn_succ, theta]

/-- Value: the weight of the crossed diagram `{0, 2}, {1, 3}` is `∑ eᵢ eⱼ eᵢ* eⱼ*`. -/
theorem lieWeight_crossed : crossed.lieWeight B hB hBs hBi b =
    ∑ i, ∑ j, ι K (b i) * ι K (b j) * ι K (B.dualBasis hB b i) * ι K (B.dualBasis hB b j) := by
  rw [lieWeight_eq_sum_chords B hB hBs hBi b crossed (κ := Fin 2)
    (fun p => ⟨p % 2, Nat.mod_lt _ (by decide)⟩)
    (fun k => ⟨k, by have := k.2; show (k : ℕ) < 4; omega⟩)
    (by decide) (by decide), ← (piFinTwoEquiv fun _ => I).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (List.ofFn (n := 4) _).prod = _
  simp [List.ofFn_succ, crossed, mul_assoc]

/-- Value: the weight of the nested diagram `{0, 3}, {1, 2}` is `∑ eᵢ eⱼ eⱼ* eᵢ*`. -/
theorem lieWeight_nested : nested.lieWeight B hB hBs hBi b =
    ∑ i, ∑ j, ι K (b i) * ι K (b j) * ι K (B.dualBasis hB b j) * ι K (B.dualBasis hB b i) := by
  rw [lieWeight_eq_sum_chords B hB hBs hBi b nested (κ := Fin 2)
    (fun p => if (p : ℕ) = 0 ∨ (p : ℕ) = 3 then 0 else 1)
    (fun k => ⟨k, by have := k.2; show (k : ℕ) < 4; omega⟩)
    (by decide) (by decide), ← (piFinTwoEquiv fun _ => I).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (List.ofFn (n := 4) _).prod = _
  simp [List.ofFn_succ, nested, mul_assoc]

/-- The diagram `{0, 3}, {1, 5}, {2, 4}` with three chords of the second example of §6.1.1. -/
def threeChords : LinearChordDiagram where
  degree := 3
  pair
    | 0 => 3
    | 1 => 5
    | 2 => 4
    | 3 => 0
    | 4 => 2
    | 5 => 1
    | i => i
  pair_pair
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | _ + 6 => rfl
  pair_eq_self
    | 0 => by decide
    | 1 => by decide
    | 2 => by decide
    | 3 => by decide
    | 4 => by decide
    | 5 => by decide
    | i + 6 => ⟨fun _ => by omega, fun _ => rfl⟩

/-- Value (the second example of §6.1.1): the diagram with chords `{0, 3}, {1, 5}, {2, 4}` has
weight `∑ eᵢ eⱼ eₖ eᵢ* eₖ* eⱼ*`. -/
theorem lieWeight_threeChords : threeChords.lieWeight B hB hBs hBi b =
    ∑ i, ∑ j, ∑ k, ι K (b i) * ι K (b j) * ι K (b k) * ι K (B.dualBasis hB b i) *
      ι K (B.dualBasis hB b k) * ι K (B.dualBasis hB b j) := by
  rw [lieWeight_eq_sum_chords B hB hBs hBi b threeChords (κ := Fin 3)
    (fun p => if (p : ℕ) = 0 ∨ (p : ℕ) = 3 then 0 else if (p : ℕ) = 1 ∨ (p : ℕ) = 5 then 1 else 2)
    (fun k => ⟨k, by have := k.2; show (k : ℕ) < 6; omega⟩) (by decide) (by decide),
    ← (Fin.consEquiv fun _ : Fin 3 => I).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (piFinTwoEquiv fun _ => I).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  change (List.ofFn (n := 6) _).prod = _
  simp [List.ofFn_succ, threeChords, Fin.consEquiv, mul_assoc]
  rfl

/-- Property (Theorem 6.1.2 (2) of Chmutov–Duzhin–Mostovoy): the weight does not depend on the
basis of the Lie algebra. -/
theorem lieWeight_eq_of_basis {I' : Type*} [Fintype I'] [DecidableEq I']
    (b' : Module.Basis I' K L) (D : LinearChordDiagram) :
    D.lieWeight B hB hBs hBi b = D.lieWeight B hB hBs hBi b' :=
  LinearMap.BilinForm.sum_filter_prod_ofFn_dualBasis_eq B hB b b'
    (UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap D.pair D.pair_pair
    (fun _ hi => pair_lt D hi) (fun _ hi => pair_ne_self D hi)

/-- Property: for a symmetric form the Casimir element is also `∑ eᵢ* eᵢ`; the two endpoints of
the chord play the same role. -/
theorem lieWeight_oneChord_eq_sum_dualBasis_mul : theta.lieWeight B hB hBs hBi b =
    ∑ i, ι K (B.dualBasis hB b i) * ι K (b i) := by
  rw [lieWeight_eq_of_basis B hB hBs hBi b (B.dualBasis hB b) theta, lieWeight_oneChord,
    LinearMap.BilinForm.dualBasis_dualBasis hB hBs]

/-- Property (Theorem 6.1.2 (3) for one chord): the form being invariant, the Casimir element
commutes with the Lie algebra, so it lies in the centre of `U(𝔤)`. -/
theorem lieWeight_oneChord_commute (x : L) :
    ι K x * theta.lieWeight B hB hBs hBi b = theta.lieWeight B hB hBs hBi b * ι K x := by
  have hlie : ∀ y : L, ι K ⁅x, y⁆ = ι K x * ι K y - ι K y * ι K x := fun y => by
    rw [LieHom.map_lie, Ring.lie_def]
  have h1 : ∀ i, ι K ⁅x, b i⁆ = ∑ j, B (B.dualBasis hB b j) ⁅x, b i⁆ • ι K (b j) := fun i => by
    conv_lhs => rw [← b.sum_repr ⁅x, b i⁆]
    simp only [map_sum, map_smul, LinearMap.BilinForm.repr_eq_apply_dualBasis B hB b]
  have h2 : ∀ i, ι K ⁅x, B.dualBasis hB b i⁆ =
      ∑ j, B ⁅x, B.dualBasis hB b i⁆ (b j) • ι K (B.dualBasis hB b j) := fun i => by
    conv_lhs => rw [← (B.dualBasis hB b).sum_repr ⁅x, B.dualBasis hB b i⁆]
    simp only [map_sum, map_smul, LinearMap.BilinForm.dualBasis_repr_apply]
  have key : ∀ i, ι K x * (ι K (b i) * ι K (B.dualBasis hB b i)) -
      ι K (b i) * ι K (B.dualBasis hB b i) * ι K x =
      ι K ⁅x, b i⁆ * ι K (B.dualBasis hB b i) + ι K (b i) * ι K ⁅x, B.dualBasis hB b i⁆ :=
    fun i => by
      rw [hlie, hlie]
      noncomm_ring
  rw [lieWeight_oneChord, ← sub_eq_zero, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  simp_rw [key, h1, h2, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm]
  rw [Finset.sum_comm (f := fun i j => B ⁅x, B.dualBasis hB b i⁆ (b j) •
    (ι K (b i) * ι K (B.dualBasis hB b j))), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← add_smul, hBi x (B.dualBasis hB b j) (b i), add_neg_cancel, zero_smul]

/-- Property (Theorem 6.1.2 (3) of Chmutov–Duzhin–Mostovoy): the form being invariant, the weight
of every diagram commutes with the elements of the Lie algebra. -/
theorem lieWeight_commute (x : L) (D : LinearChordDiagram) :
    ι K x * D.lieWeight B hB hBs hBi b = D.lieWeight B hB hBs hBi b * ι K x :=
  LinearMap.BilinForm.mul_sum_filter_prod_ofFn_dualBasis_comm B hB b
    (UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap (LieAlgebra.ad K L x)
    (fun u v => hBi x u v) (ι K x)
    (fun y => by
      change ι K x * ι K y - ι K y * ι K x = ι K ⁅x, y⁆
      rw [LieHom.map_lie, Ring.lie_def]) D.pair D.pair_pair
    (fun _ hi => pair_lt D hi) (fun _ hi => pair_ne_self D hi)

/-- Property (Theorem 6.1.2 (3)): the weight of every diagram lies in the centre of `U(𝔤)`, the
invariant part of `U(𝔤)`; the Lie algebra generates `U(𝔤)`. -/
theorem lieWeight_mem_center (D : LinearChordDiagram) :
    D.lieWeight B hB hBs hBi b ∈ Subalgebra.center K (UniversalEnvelopingAlgebra K L) := by
  rw [Subalgebra.mem_center_iff]
  intro u
  have h := UniversalEnvelopingAlgebra.algHom_mem_of_forall_ι (AlgHom.id K _)
    (Subalgebra.centralizer K {D.lieWeight B hB hBs hBi b})
    (fun x => by
      rw [AlgHom.id_apply, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact (lieWeight_commute B hB hBs hBi b x D).symm) u
  rw [AlgHom.id_apply, Subalgebra.mem_centralizer_iff] at h
  exact (h _ rfl).symm

/-- Property (Theorem 6.1.2 (5)): the weight is multiplicative, the weight of a concatenation of
two diagrams being the product of their weights. -/
theorem lieWeight_concat (D E : LinearChordDiagram) :
    (D.concat E).lieWeight B hB hBs hBi b =
      D.lieWeight B hB hBs hBi b * E.lieWeight B hB hBs hBi b := by
  have h := Finset.sum_filter_pair_prod_ofFn_add (A := UniversalEnvelopingAlgebra K L)
    (M := 2 * D.degree) (N := 2 * E.degree) (K := 2 * (D.degree + E.degree)) (Nat.mul_add _ _ _)
    D.pair E.pair (fun _ hi => pair_lt D hi) (fun i => ι K (b i))
    (fun i => ι K (B.dualBasis hB b i))
  simp only [lieWeight, apply_ite (ι K)]
  exact h

/-- Instance: the nested diagram is the diagram of two chords side by side cut one endpoint
later, a change of the base point on the circle. -/
theorem isRotation_concat_theta_nested : (theta.concat theta).IsCutShift nested := by
  refine ⟨rfl, fun i hi => ?_⟩
  have hi' : i < 4 := hi
  interval_cases i <;> decide

/-- Property (an instance of Theorem 6.1.2 (1), the independence of the base point): the nested
diagram and the diagram of two chords side by side, which differ by the base point, have the
same weight `c²`, the Casimir element being central. -/
theorem lieWeight_nested_eq_concat : nested.lieWeight B hB hBs hBi b =
    (theta.concat theta).lieWeight B hB hBs hBi b := by
  have hc := fun i => lieWeight_oneChord_commute B hB hBs hBi b (b i)
  rw [lieWeight_concat, lieWeight_nested]
  rw [lieWeight_oneChord] at hc ⊢
  calc ∑ i, ∑ j, ι K (b i) * ι K (b j) * ι K (B.dualBasis hB b j) * ι K (B.dualBasis hB b i)
      = ∑ i, ι K (b i) * (∑ j, ι K (b j) * ι K (B.dualBasis hB b j)) *
          ι K (B.dualBasis hB b i) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ∑ i, (∑ j, ι K (b j) * ι K (B.dualBasis hB b j)) *
          (ι K (b i) * ι K (B.dualBasis hB b i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc i, mul_assoc]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Property: the weight of a diagram with `n` chords for the form `c • B` is `c⁻¹ ^ n` times its
weight for `B`, each chord carrying one vector of the dual basis. -/
theorem lieWeight_smul_form {c : K} (hc : c ≠ 0) (hcB : (c • B).Nondegenerate)
    (hcBs : (c • B).IsSymm) (hcBi : (c • B).lieInvariant L) (D : LinearChordDiagram) :
    D.lieWeight (c • B) hcB hcBs hcBi b = c⁻¹ ^ D.degree • D.lieWeight B hB hBs hBi b :=
  LinearMap.BilinForm.sum_filter_prod_ofFn_dualBasis_smul B hB hc hcB b
    (UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap D.pair D.pair_pair
    (fun _ hi => pair_lt D hi) (fun _ hi => pair_ne_self D hi)

/-- Property (Theorem 6.1.2 (1) of Chmutov–Duzhin–Mostovoy): the weight does not depend on the
base point; a diagram and the diagram cut one endpoint later have the same weight. -/
theorem lieWeight_eq_of_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) :
    D.lieWeight B hB hBs hBi b = E.lieWeight B hB hBs hBi b := by
  obtain ⟨dE, pE, h1, h2⟩ := E
  obtain ⟨hdeg, hrot⟩ := h
  simp only at hdeg hrot
  subst hdeg
  rcases Nat.eq_zero_or_pos D.degree with h0 | hpos
  · refine Finset.sum_congr (Finset.ext fun f => ?_) fun f _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ p => absurd p.2 (by omega), fun _ p => absurd p.2 (by omega)⟩
    · congr 2
      funext p
      exact absurd p.2 (by omega)
  · exact LinearMap.BilinForm.sum_filter_prod_ofFn_dualBasis_rotate B hB hBs
      (fun z x y => hBi z x y) b (UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap
      (fun x y => by
        change ι K x * ι K y - ι K y * ι K x = ι K ⁅x, y⁆
        rw [LieHom.map_lie, Ring.lie_def]) (by omega) D.pair pE D.pair_pair
      (fun _ hi => pair_lt D hi) (fun _ hi => pair_ne_self D hi) hrot

/-- Property: the weight is a function of the chord diagram on the circle, the class of the
linear diagram under the change of the base point. -/
theorem lieWeight_eq_of_mk_eq {D E : LinearChordDiagram}
    (h : ChordDiagram.mk D = ChordDiagram.mk E) :
    D.lieWeight B hB hBs hBi b = E.lieWeight B hB hBs hBi b := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact lieWeight_eq_of_isRotation B hB hBs hBi b h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

section Abelian

open LieAlgebra.DiagonalForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Value (an abelian example): on the abelian Lie algebra `n → K` with the diagonal form
`∑ wᵢ xᵢ yᵢ`, the character `x ↦ ∑ aᵢ xᵢ` takes the weight of the one-chord diagram to
`∑ aᵢ² / wᵢ`: the dual of the standard basis vector `eᵢ` is `eᵢ / wᵢ`. -/
theorem evalAt_lieWeight_theta {w : n → K} (hw : ∀ i, w i ≠ 0) (a : n → K) :
    evalAt a (theta.lieWeight (form w) (nondegenerate_form hw) (isSymm_form w)
      (lieInvariant_form w) (Pi.basisFun K n)) = ∑ i, a i ^ 2 / w i := by
  rw [lieWeight_oneChord, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, evalAt_ι, evalAt_ι, dualBasis_form hw]
  simp [Pi.single_apply, sq, div_eq_mul_inv, mul_assoc]

/-- Value (an abelian example): under a character the crossed diagram has the square of the
weight of one chord, the enveloping algebra being commutative. -/
theorem evalAt_lieWeight_crossed {w : n → K} (hw : ∀ i, w i ≠ 0) (a : n → K) :
    evalAt a (crossed.lieWeight (form w) (nondegenerate_form hw) (isSymm_form w)
      (lieInvariant_form w) (Pi.basisFun K n)) = (∑ i, a i ^ 2 / w i) ^ 2 := by
  rw [lieWeight_crossed, map_sum, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, evalAt_ι, dualBasis_form hw]
  simp [Pi.single_apply, sq, div_eq_mul_inv, mul_assoc, mul_left_comm]

/-- The weights `1, 2` are not zero. -/
theorem one_two_ne_zero : ∀ i : Fin 2, ![(1 : ℚ), 2] i ≠ 0 := by
  intro i
  fin_cases i <;> norm_num

/-- Value: on `ℚ²` with the form `x₀ y₀ + 2 x₁ y₁`, the character `x ↦ x₀ + x₁` takes the weight
of the one-chord diagram to `1 + 1/2`. -/
theorem evalAt_lieWeight_theta_example :
    evalAt ![1, 1] (theta.lieWeight (form ![(1 : ℚ), 2]) (nondegenerate_form one_two_ne_zero)
      (isSymm_form _) (lieInvariant_form _) (Pi.basisFun ℚ (Fin 2))) = 3 / 2 := by
  rw [evalAt_lieWeight_theta one_two_ne_zero]
  norm_num [Fin.sum_univ_two]

/-- Counterexample: the weight of a chord is neither the unit of `U(𝔤)` nor zero. -/
theorem lieWeight_theta_example_ne :
    theta.lieWeight (form ![(1 : ℚ), 2]) (nondegenerate_form one_two_ne_zero)
      (isSymm_form _) (lieInvariant_form _) (Pi.basisFun ℚ (Fin 2)) ≠ 1 ∧
    theta.lieWeight (form ![(1 : ℚ), 2]) (nondegenerate_form one_two_ne_zero)
      (isSymm_form _) (lieInvariant_form _) (Pi.basisFun ℚ (Fin 2)) ≠ 0 := by
  constructor <;> intro h <;> have h' := evalAt_lieWeight_theta_example <;> rw [h] at h' <;>
    norm_num at h'

end Abelian

section Sl2

open LieAlgebra.Sl2Chevalley LieAlgebra.SpecialLinear

variable [CharZero K]

/-- Instance (a metrized Lie algebra of the source's kind): `sl₂` with the trace form of the
defining representation. In every basis the weight of the one-chord diagram is the Casimir
element `h² / 2 + e f + f e`. -/
theorem lieWeight_theta_sl2 (b : Module.Basis I K (sl (Fin 2) K)) :
    theta.lieWeight (traceForm K) (nondegenerate_traceForm K) (isSymm_traceForm K)
      (lieInvariant_traceForm K) b =
      (2 : K)⁻¹ • (ι K (h K) * ι K (h K)) + ι K (e K) * ι K (f K) + ι K (f K) * ι K (e K) := by
  rw [lieWeight_eq_of_basis _ _ _ _ b hefBasis theta, lieWeight_oneChord, dualBasis_hefBasis,
    coe_hefBasis, Fin.sum_univ_three]
  simp

/-- Value: in the defining representation of `sl₂` the weight of one chord is the scalar `3/2`,
the value of the Casimir element. -/
theorem evalDefining_lieWeight_theta (b : Module.Basis I K (sl (Fin 2) K)) :
    evalDefining (theta.lieWeight (traceForm K) (nondegenerate_traceForm K) (isSymm_traceForm K)
      (lieInvariant_traceForm K) b) = (3 / 2 : K) • 1 := by
  rw [lieWeight_theta_sl2]
  simp only [map_add, map_smul, map_mul, evalDefining_ι, val_h, val_e, val_f]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Value: in the defining representation of `sl₂` the crossed diagram has weight `-3/4`:
`c² - 2c` at `c = 3/2`. -/
theorem evalDefining_lieWeight_crossed (b : Module.Basis I K (sl (Fin 2) K)) :
    evalDefining (crossed.lieWeight (traceForm K) (nondegenerate_traceForm K) (isSymm_traceForm K)
      (lieInvariant_traceForm K) b) = (-3 / 4 : K) • 1 := by
  rw [lieWeight_eq_of_basis _ _ _ _ b hefBasis crossed, lieWeight_crossed, dualBasis_hefBasis,
    coe_hefBasis]
  simp only [Fin.sum_univ_three, map_add, map_mul, evalDefining_ι, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    val_half_h, val_h, val_e, val_f]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Value: in the defining representation of `sl₂` the nested diagram has weight `9/4 = c²`, as
two chords side by side have; so the order of the endpoints matters, and the weight is not a
function of the number of chords. -/
theorem evalDefining_lieWeight_nested (b : Module.Basis I K (sl (Fin 2) K)) :
    evalDefining (nested.lieWeight (traceForm K) (nondegenerate_traceForm K) (isSymm_traceForm K)
      (lieInvariant_traceForm K) b) = (9 / 4 : K) • 1 := by
  rw [lieWeight_eq_of_basis _ _ _ _ b hefBasis nested, lieWeight_nested, dualBasis_hefBasis,
    coe_hefBasis]
  simp only [Fin.sum_univ_three, map_add, map_mul, evalDefining_ι, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    val_half_h, val_h, val_e, val_f]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Instance over the ground field of the source: for `sl₂(ℂ)` with its trace form, in every
basis, the crossed diagram has the weight `-3/4` and the nested one `9/4` in the defining
representation. -/
theorem evalDefining_lieWeight_complex (b : Module.Basis I ℂ (sl (Fin 2) ℂ)) :
    evalDefining (crossed.lieWeight (traceForm ℂ) (nondegenerate_traceForm ℂ) (isSymm_traceForm ℂ)
      (lieInvariant_traceForm ℂ) b) = (-3 / 4 : ℂ) • 1 ∧
    evalDefining (nested.lieWeight (traceForm ℂ) (nondegenerate_traceForm ℂ) (isSymm_traceForm ℂ)
      (lieInvariant_traceForm ℂ) b) = (9 / 4 : ℂ) • 1 :=
  ⟨evalDefining_lieWeight_crossed b, evalDefining_lieWeight_nested b⟩

omit [CharZero K] in
/-- The inner product `⟨x, y⟩ = -tr (ad x ∘ ad y)` on `sl₂`, the negative of the Killing form,
is `-4` times the trace form of the defining representation. -/
theorem neg_killingForm_sl2 :
    -killingForm K (sl (Fin 2) K) = (-4 : K) • traceForm K := by
  ext x y
  simp only [LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
    killingForm_apply_apply]
  rw [trace_ad_comp_ad_sl_two, traceForm_apply]
  ring

omit [CharZero K] in
/-- The negative of the Killing form of `sl₂` is symmetric. -/
theorem isSymm_neg_killingForm_sl2 : (-killingForm K (sl (Fin 2) K)).IsSymm :=
  LinearMap.BilinForm.IsSymm.neg ⟨LieModule.traceForm_comm K (sl (Fin 2) K) (sl (Fin 2) K)⟩

omit [CharZero K] in
/-- The negative of the Killing form of `sl₂` is invariant. -/
theorem lieInvariant_neg_killingForm_sl2 :
    (-killingForm K (sl (Fin 2) K)).lieInvariant (sl (Fin 2) K) := by
  intro x y z
  have h := LieModule.traceForm_lieInvariant K (sl (Fin 2) K) (sl (Fin 2) K) x y z
  simp only [LinearMap.neg_apply, neg_neg]
  rw [h, neg_neg]

/-- The negative of the Killing form of `sl₂` is nondegenerate in characteristic zero. -/
theorem nondegenerate_neg_killingForm_sl2 :
    (-killingForm K (sl (Fin 2) K)).Nondegenerate := by
  refine (isSymm_neg_killingForm_sl2 (K := K)).isRefl.nondegenerate_iff_separatingLeft.2
    fun x hx => ?_
  refine (isSymm_traceForm K).isRefl.nondegenerate_iff_separatingLeft.1
    (nondegenerate_traceForm K) x fun y => ?_
  have h := hx y
  rw [neg_killingForm_sl2] at h
  simpa using h

/-- Instance (the metric of the source's example of `sl₂`, `⟨x, y⟩ = -tr (ad x ∘ ad y)`): for
the negative of the Killing form the weight of a diagram with `n` chords is `(-1/4)ⁿ` times its
weight for the trace form. -/
theorem lieWeight_neg_killingForm_sl2 (b : Module.Basis I K (sl (Fin 2) K))
    (D : LinearChordDiagram) :
    D.lieWeight (-killingForm K (sl (Fin 2) K)) nondegenerate_neg_killingForm_sl2
      isSymm_neg_killingForm_sl2 lieInvariant_neg_killingForm_sl2 b =
      (-4 : K)⁻¹ ^ D.degree • D.lieWeight (traceForm K) (nondegenerate_traceForm K)
        (isSymm_traceForm K) (lieInvariant_traceForm K) b := by
  have key : ∀ (B' : LinearMap.BilinForm K (sl (Fin 2) K)) (hB' : B'.Nondegenerate)
      (hs : B'.IsSymm) (hi : B'.lieInvariant (sl (Fin 2) K)), B' = (-4 : K) • traceForm K →
      D.lieWeight B' hB' hs hi b = (-4 : K)⁻¹ ^ D.degree • D.lieWeight (traceForm K)
        (nondegenerate_traceForm K) (isSymm_traceForm K) (lieInvariant_traceForm K) b := by
    intro B' hB' hs hi h
    subst h
    exact lieWeight_smul_form (traceForm K) (nondegenerate_traceForm K) (isSymm_traceForm K)
      (lieInvariant_traceForm K) b (by norm_num) hB' hs hi D
  exact key _ _ _ _ neg_killingForm_sl2

/-- Value: for the inner product `⟨x, y⟩ = -tr (ad x ∘ ad y)` on `sl₂` the weight of one chord is
the scalar `-3/8` in the defining representation, and the crossed diagram has weight `-3/64`. -/
theorem evalDefining_lieWeight_neg_killingForm (b : Module.Basis I K (sl (Fin 2) K)) :
    evalDefining (theta.lieWeight (-killingForm K (sl (Fin 2) K))
      nondegenerate_neg_killingForm_sl2 isSymm_neg_killingForm_sl2
      lieInvariant_neg_killingForm_sl2 b) = (-3 / 8 : K) • 1 ∧
    evalDefining (crossed.lieWeight (-killingForm K (sl (Fin 2) K))
      nondegenerate_neg_killingForm_sl2 isSymm_neg_killingForm_sl2
      lieInvariant_neg_killingForm_sl2 b) = (-3 / 64 : K) • 1 := by
  rw [lieWeight_neg_killingForm_sl2, lieWeight_neg_killingForm_sl2, map_smul, map_smul,
    evalDefining_lieWeight_theta, evalDefining_lieWeight_crossed, smul_smul, smul_smul]
  constructor
  · congr 1
    norm_num [theta]
  · congr 1
    norm_num [crossed]

end Sl2

end LieWeight

section Circle

/-- Every chord diagram on the circle is a linear chord diagram closed up: cut the circle at a
point that is not an endpoint. -/
theorem mk_surjective : Function.Surjective ChordDiagram.mk := fun C => Quot.exists_rep C

/-- Value: closing a linear diagram keeps the number of chords. -/
theorem degree_mk (D : LinearChordDiagram) : (ChordDiagram.mk D).degree = D.degree := rfl

/-- Moving the cut past one endpoint does not change the diagram on the circle. -/
theorem mk_eq_of_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) :
    ChordDiagram.mk D = ChordDiagram.mk E := Quot.sound h

/-- Two linear diagrams close up to the same chord diagram exactly when they have the same number
`n` of chords and one matching is the other with the `2n` endpoints renumbered by a rotation
`i ↦ i + k` modulo `2n`: the identification is by the rotations of the circle, which are, on the
`2n` marked points, the orientation preserving diffeomorphisms. -/
theorem mk_eq_mk_iff_exists_shift (D E : LinearChordDiagram) :
    ChordDiagram.mk D = ChordDiagram.mk E ↔ E.degree = D.degree ∧ ∃ k, ∀ i < 2 * D.degree,
      (E.pair i + k) % (2 * D.degree) = D.pair ((i + k) % (2 * D.degree)) :=
  VassilievRealizationAgreement.mk_eq_mk_iff D E

/-- Value: the only chord diagram of order `0` is the circle without chords. -/
theorem eq_mk_empty_of_degree_eq_zero (C : ChordDiagram) (h : C.degree = 0) :
    C = ChordDiagram.mk empty := by
  obtain ⟨D, rfl⟩ := mk_surjective C
  rw [eq_empty_of_degree_eq_zero D h]

/-- Value: there is exactly one chord diagram of order `1`. -/
theorem eq_mk_theta_of_degree_eq_one (C : ChordDiagram) (h : C.degree = 1) :
    C = ChordDiagram.mk theta := by
  obtain ⟨D, rfl⟩ := mk_surjective C
  rw [eq_theta_of_degree_eq_one D h]

/-- Example: two chords side by side and two nested chords are the same diagram on the circle. -/
theorem mk_concat_theta_theta : ChordDiagram.mk (theta.concat theta) = ChordDiagram.mk nested :=
  mk_eq_of_isRotation isRotation_concat_theta_nested

/-- Non-example: the crossed and the nested diagram with two chords are different on the circle:
no rotation takes one to the other. -/
theorem mk_crossed_ne_mk_nested : ChordDiagram.mk crossed ≠ ChordDiagram.mk nested := by
  rw [Ne, mk_eq_mk_iff_exists_shift]
  rintro ⟨-, k, hk⟩
  have h0 := hk 0 (by decide)
  have e1 : nested.pair 0 = 3 := by decide
  have e2 : crossed.degree = 2 := rfl
  have e3 : crossed.pair (k % 4) = (k % 4 + 2) % 4 := by
    have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    show (if k % 4 < 4 then (k % 4 + 2) % 4 else k % 4) = _
    rw [if_pos this]
  rw [e1, e2, zero_add, e3] at h0
  omega

/-- Property: the number of chords does not determine a chord diagram on the circle: the crossed
and the nested diagram both have two chords. -/
theorem not_injective_degree : ¬ Function.Injective ChordDiagram.degree := fun h =>
  mk_crossed_ne_mk_nested (h (show (ChordDiagram.mk crossed).degree =
    (ChordDiagram.mk nested).degree from rfl))

/-- Value: there are exactly two chord diagrams of order `2`. -/
theorem eq_mk_crossed_or_nested_of_degree_eq_two (C : ChordDiagram) (h : C.degree = 2) :
    C = ChordDiagram.mk crossed ∨ C = ChordDiagram.mk nested := by
  obtain ⟨D, rfl⟩ := mk_surjective C
  have hd : D.degree = 2 := h
  rcases degree_two_cases D hd with ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩
  · right
    rw [← mk_concat_theta_theta]
    congr 1
    refine eq_of_pair_eq hd fun i hi => ?_
    have hi4 : i < 4 := by omega
    interval_cases i
    · rw [p0]; decide
    · rw [p1]; decide
    · rw [p2]; decide
    · rw [p3]; decide
  · left
    congr 1
    refine eq_of_pair_eq hd fun i hi => ?_
    have hi4 : i < 4 := by omega
    interval_cases i
    · rw [p0]; decide
    · rw [p1]; decide
    · rw [p2]; decide
    · rw [p3]; decide
  · right
    congr 1
    refine eq_of_pair_eq hd fun i hi => ?_
    have hi4 : i < 4 := by omega
    interval_cases i
    · rw [p0]; decide
    · rw [p1]; decide
    · rw [p2]; decide
    · rw [p3]; decide

/-- Connected sum on the circle does not depend on the order: `D · E` and `E · D` are two cuts of
the same chord diagram. -/
theorem mk_concat_comm (D E : LinearChordDiagram) :
    ChordDiagram.mk (D.concat E) = ChordDiagram.mk (E.concat D) := by
  rw [mk_eq_mk_iff_exists_shift]
  refine ⟨by simp only [degree_concat, add_comm], 2 * D.degree, fun i hi => ?_⟩
  rw [degree_concat] at hi ⊢
  by_cases h : i < 2 * E.degree
  · rw [concat_pair_of_lt E D h]
    have h1 := pair_lt E h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), add_comm i, concat_pair_add,
      add_comm]
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * E.degree + j := ⟨i - 2 * E.degree, by omega⟩
    have hj : j < 2 * D.degree := by omega
    have h1 := pair_lt D hj
    rw [concat_pair_add E D j]
    have e1 : (2 * E.degree + D.pair j + 2 * D.degree) % (2 * (D.degree + E.degree)) =
        D.pair j := by
      rw [show 2 * E.degree + D.pair j + 2 * D.degree = D.pair j + 2 * (D.degree + E.degree) by
        ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have e2 : (2 * E.degree + j + 2 * D.degree) % (2 * (D.degree + E.degree)) = j := by
      rw [show 2 * E.degree + j + 2 * D.degree = j + 2 * (D.degree + E.degree) by ring,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2, concat_pair_of_lt D E hj]

/-- Example (the two diagrams with three chords of §4.7): the linear diagrams
`{0, 2}, {1, 4}, {3, 5}` and `{0, 3}, {1, 5}, {2, 4}` are different, and the second is the first
cut one endpoint later, so that they close up to the same diagram on the circle. -/
theorem isRotation_fourTermE_threeChords :
    fourTermE ≠ threeChords ∧ fourTermE.IsCutShift threeChords ∧
      ChordDiagram.mk fourTermE = ChordDiagram.mk threeChords := by
  have h : fourTermE.IsCutShift threeChords := by
    refine ⟨rfl, fun i hi => ?_⟩
    have hi' : i < 6 := hi
    interval_cases i <;> decide
  exact ⟨fun e => absurd (congrArg (fun D : LinearChordDiagram => D.pair 0) e) (by decide), h,
    mk_eq_of_isRotation h⟩

end Circle

section Closing

variable (R : Type) [CommRing R]

/-- Property (§4.7: the preimages of a diagram on the circle are equal modulo the linear
four-term relations): a linear chord diagram and the same diagram cut one endpoint later have
the same class in `A(↑)`. -/
theorem lcls_eq_of_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) :
    lcls R D = lcls R E := by
  have hker : PrintQuotient.linFourTerm R ≤
      LinearMap.ker (Finsupp.linearCombination R (lcls R)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨A₁, A₂, A₃, A₄, hA, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    rw [lcls_fourTerm R hA]
    abel
  have h0 := hker (PrintQuotient.slideRotationZero R D E h)
  rw [LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul, sub_eq_zero] at h0
  exact h0

/-- Property (§4.7): all the linear diagrams that close up to one diagram on the circle have the
same class in `A(↑)`. -/
theorem lcls_eq_of_mk_eq {D E : LinearChordDiagram}
    (h : ChordDiagram.mk D = ChordDiagram.mk E) : lcls R D = lcls R E := by
  have h' : Relation.EqvGen LinearChordDiagram.IsCutShift D E := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel x y hxy => exact lcls_eq_of_isRotation R hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Example (§4.7): the two linear diagrams with three chords that close up to the same diagram
give the same element of `A(↑)`. -/
theorem lcls_fourTermE_eq_threeChords : lcls R fourTermE = lcls R threeChords :=
  lcls_eq_of_mk_eq R isRotation_fourTermE_threeChords.2.2

/-- Example (§4.7): the two linear diagrams with three chords that close up to the same diagram
both lie in the degree-`3` piece `(𝒜^fr_3)^long` of `A(↑)`, where they are equal. -/
theorem lcls_fourTermE_mem_degreePart_three :
    lcls R fourTermE ∈ LinearChordDiagramAlgebra.degreePart R 3 ∧
      lcls R threeChords ∈ LinearChordDiagramAlgebra.degreePart R 3 ∧
      lcls R fourTermE = lcls R threeChords :=
  ⟨lcls_mem_degreePart R fourTermE, lcls_mem_degreePart R threeChords,
    lcls_fourTermE_eq_threeChords R⟩

/-- Property: the order of concatenation does not matter modulo the four-term relations. -/
theorem lcls_concat_comm (D E : LinearChordDiagram) :
    lcls R (D.concat E) = lcls R (E.concat D) :=
  lcls_eq_of_mk_eq R (mk_concat_comm D E)

/-- Property: the classes of linear chord diagrams commute in `A(↑)`. -/
theorem lcls_mul_comm (D E : LinearChordDiagram) : lcls R D * lcls R E = lcls R E * lcls R D := by
  rw [← lcls_concat, ← lcls_concat, lcls_concat_comm]

/-- Property (the Proposition of §4.7): closing the line into the circle is an isomorphism of
algebras `A(↑) ≃ A(○)`. -/
theorem exists_algEquiv_lcls_eq_circle :
    ∃ e : LinearChordDiagramAlgebra R ≃ₐ[R] ChordDiagramAlgebra R,
      ∀ D, e (lcls R D) = RingQuot.mkAlgHom R (circleRel R)
          (MonoidAlgebra.of R LinearChordDiagram D) := by
  obtain ⟨f, hf⟩ := exists_algHom_lcls_eq_circle R
  let g : ChordDiagramAlgebra R →ₐ[R] LinearChordDiagramAlgebra R :=
    RingQuot.liftAlgHom R ⟨liftMul R (lcls R) (lcls_empty R) (lcls_concat R), fun {x y} h => by
      refine circleRel.map_eq _ ?_ ?_ h
      · intro D₁ D₂ D₃ D₄ h4
        simp only [liftMul_of]
        exact lcls_fourTerm R h4
      · intro D E hr
        simp only [liftMul_of]
        exact lcls_eq_of_isRotation R hr⟩
  have hg : ∀ D, g (RingQuot.mkAlgHom R (circleRel R)
      (MonoidAlgebra.of R LinearChordDiagram D)) = lcls R D :=
    fun D => by
      show RingQuot.liftAlgHom R _ _ = _
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, liftMul_of]
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · refine RingQuot.ringQuot_ext' _ _ _ (MonoidAlgebra.algHom_ext (fun D => ?_)
      (Subsingleton.elim _ _))
    show f (g (RingQuot.mkAlgHom R _ (MonoidAlgebra.of R _ D))) = _
    rw [hg, hf]
    rfl
  · refine RingQuot.ringQuot_ext' _ _ _ (MonoidAlgebra.algHom_ext (fun D => ?_)
      (Subsingleton.elim _ _))
    show g (f (lcls R D)) = _
    exact (congrArg g (hf D)).trans (hg D)

/-- Property (the space `(𝒜^fr)^long` of the page): as a module, `A(↑)` is the span of the linear
chord diagrams divided by the span of the linear four-term relations. -/
theorem exists_linearEquiv_lcls :
    ∃ e : ((LinearChordDiagram →₀ R) ⧸ Submodule.span R
        {x : LinearChordDiagram →₀ R | ∃ A₁ A₂ A₃ A₄ : LinearChordDiagram,
          IsFourTerm A₁ A₂ A₃ A₄ ∧
          x = Finsupp.single A₂ 1 + Finsupp.single A₄ 1 - Finsupp.single A₁ 1 -
            Finsupp.single A₃ 1}) ≃ₗ[R] LinearChordDiagramAlgebra R,
      ∀ D : LinearChordDiagram, e (Submodule.Quotient.mk (Finsupp.single D 1)) = lcls R D :=
  VassilievAgreement.exists_linearEquiv_quotient_span_fourTerm R

/-- Property (the space `(𝒜^fr_n)^long` of the page): the degree-`n` piece of `A(↑)` is the span
of the linear chord diagrams with `n` chords divided by the span of the linear four-term
relations among them. -/
theorem exists_linearEquiv_degreePart (n : ℕ) :
    ∃ e : (({D : LinearChordDiagram // D.degree = n} →₀ R) ⧸ Submodule.span R
        {x : {D : LinearChordDiagram // D.degree = n} →₀ R |
          ∃ A₁ A₂ A₃ A₄ : {D : LinearChordDiagram // D.degree = n},
            IsFourTerm A₁.1 A₂.1 A₃.1 A₄.1 ∧
            x = Finsupp.single A₂ 1 + Finsupp.single A₄ 1 - Finsupp.single A₁ 1 -
              Finsupp.single A₃ 1}) ≃ₗ[R] LinearChordDiagramAlgebra.degreePart R n,
      ∀ D : {D : LinearChordDiagram // D.degree = n},
        (e (Submodule.Quotient.mk (Finsupp.single D 1)) : LinearChordDiagramAlgebra R) =
          lcls R D.1 := by
  classical
  obtain ⟨E, hE⟩ := exists_linearEquiv_lcls R
  set Nn : Submodule R ({D : LinearChordDiagram // D.degree = n} →₀ R) := Submodule.span R
    {x : {D : LinearChordDiagram // D.degree = n} →₀ R |
      ∃ A₁ A₂ A₃ A₄ : {D : LinearChordDiagram // D.degree = n},
        IsFourTerm A₁.1 A₂.1 A₃.1 A₄.1 ∧
        x = Finsupp.single A₂ 1 + Finsupp.single A₄ 1 - Finsupp.single A₁ 1 -
          Finsupp.single A₃ 1} with hNn
  -- the class of a combination of diagrams with `n` chords
  let φ : ({D : LinearChordDiagram // D.degree = n} →₀ R) →ₗ[R] LinearChordDiagramAlgebra R :=
    Finsupp.linearCombination R fun D => lcls R D.1
  have hφ : ∀ D : {D : LinearChordDiagram // D.degree = n}, φ (Finsupp.single D 1) = lcls R D.1 :=
    fun D => by simp [φ]
  have hrange : LinearMap.range φ = LinearChordDiagramAlgebra.degreePart R n := by
    rw [Finsupp.range_linearCombination, LinearChordDiagramAlgebra.degreePart]
    congr 1
    ext x
    constructor
    · rintro ⟨D, rfl⟩
      exact ⟨D.1, D.2, rfl⟩
    · rintro ⟨D, hD, rfl⟩
      exact ⟨⟨D, hD⟩, rfl⟩
  -- a combination of all diagrams, with the diagrams of other degrees left out
  let w : LinearChordDiagram → ({D : LinearChordDiagram // D.degree = n} →₀ R) ⧸ Nn := fun D =>
    if h : D.degree = n then Submodule.Quotient.mk (Finsupp.single ⟨D, h⟩ 1) else 0
  let ψ : (LinearChordDiagram →₀ R) →ₗ[R] ({D : LinearChordDiagram // D.degree = n} →₀ R) ⧸ Nn :=
    Finsupp.linearCombination R w
  have hψ : ∀ x : {D : LinearChordDiagram // D.degree = n} →₀ R,
      ψ (Finsupp.mapDomain Subtype.val x) = Submodule.Quotient.mk x := by
    intro x
    have h1 : ψ ∘ₗ Finsupp.lmapDomain R R Subtype.val = Nn.mkQ := by
      refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Submodule.mkQ_apply, ψ, Finsupp.linearCombination_single,
        one_smul, w, dif_pos D.2]
    exact LinearMap.congr_fun h1 x
  have hE' : ∀ x : {D : LinearChordDiagram // D.degree = n} →₀ R,
      E (Submodule.Quotient.mk (Finsupp.mapDomain Subtype.val x)) = φ x := by
    intro x
    have h1 : E.toLinearMap ∘ₗ (Submodule.mkQ _) ∘ₗ Finsupp.lmapDomain R R Subtype.val = φ := by
      refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Submodule.mkQ_apply, LinearEquiv.coe_coe, hE, hφ]
    exact LinearMap.congr_fun h1 x
  have hker : LinearMap.ker φ = Nn := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, ← hE', LinearEquiv.map_eq_zero_iff,
        Submodule.Quotient.mk_eq_zero] at hx
      have h2 : ∀ y ∈ Submodule.span R {x : LinearChordDiagram →₀ R |
          ∃ A₁ A₂ A₃ A₄ : LinearChordDiagram, IsFourTerm A₁ A₂ A₃ A₄ ∧
            x = Finsupp.single A₂ 1 + Finsupp.single A₄ 1 - Finsupp.single A₁ 1 -
              Finsupp.single A₃ 1}, ψ y = 0 := by
        intro y hy
        refine Submodule.span_induction ?_ (map_zero _) (fun a b _ _ ha hb => by
          rw [map_add, ha, hb, add_zero]) (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hy
        rintro _ ⟨A₁, A₂, A₃, A₄, hA, rfl⟩
        simp only [map_sub, map_add, ψ, Finsupp.linearCombination_single, one_smul, w]
        by_cases h : A₁.degree = n
        · have h2 : A₂.degree = n := hA.1.trans h
          have h3 : A₃.degree = n := hA.2.1.trans h
          have h4 : A₄.degree = n := hA.2.2.1.trans h
          rw [dif_pos h, dif_pos h2, dif_pos h3, dif_pos h4, ← Submodule.Quotient.mk_add,
            ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub,
            Submodule.Quotient.mk_eq_zero]
          exact Submodule.subset_span ⟨⟨A₁, h⟩, ⟨A₂, h2⟩, ⟨A₃, h3⟩, ⟨A₄, h4⟩, hA, rfl⟩
        · have h2 : ¬ A₂.degree = n := fun e => h (hA.1.symm.trans e)
          have h3 : ¬ A₃.degree = n := fun e => h (hA.2.1.symm.trans e)
          have h4 : ¬ A₄.degree = n := fun e => h (hA.2.2.1.symm.trans e)
          rw [dif_neg h, dif_neg h2, dif_neg h3, dif_neg h4]
          simp
      have h3 := h2 _ hx
      rwa [hψ, Submodule.Quotient.mk_eq_zero] at h3
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨A₁, A₂, A₃, A₄, hA, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [map_sub, map_add, hφ]
      rw [lcls_fourTerm R hA]
      abel
  refine ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)), fun D => ?_⟩
  simp [hφ]

end Closing

section WeightSystem

/-- The coefficient of `ε` in `crossWeight`. -/
theorem snd_crossWeight (D : LinearChordDiagram) :
    TrivSqZeroExt.snd (crossWeight D) = if D.degree = 2 ∧ D.pair 0 = 2 then 1 else 0 := by
  unfold crossWeight
  by_cases h0 : D.degree = 0
  · rw [if_pos h0, if_neg (by omega)]
    rfl
  · rw [if_neg h0]
    by_cases h2 : D.degree = 2 ∧ D.pair 0 = 2
    · rw [if_pos h2, if_pos h2]
      exact DualNumber.snd_eps
    · rw [if_neg h2, if_neg h2]
      rfl

/-- The function on chord diagrams that is `1` on the crossed diagram with two chords and `0` on
every other diagram. -/
def crossFunctional : ChordDiagram → ℚ :=
  Quot.lift (fun D => if D.degree = 2 ∧ D.pair 0 = 2 then 1 else 0) fun D E h => by
    show (if D.degree = 2 ∧ D.pair 0 = 2 then (1 : ℚ) else 0) =
      if E.degree = 2 ∧ E.pair 0 = 2 then 1 else 0
    rw [← snd_crossWeight, ← snd_crossWeight, ← crossHom_cls, ← crossHom_cls,
      cls_eq_of_isRotation ℚ h]

/-- The function on chord diagrams that is `1` on the diagram without chords and `0` on every
other diagram. -/
def emptyFunctional (F : Type) [CommRing F] : ChordDiagram → F :=
  fun C => if C.degree = 0 then 1 else 0

/-- Value: `crossFunctional` is `1` on the crossed diagram. -/
theorem crossFunctional_mk_crossed : crossFunctional (ChordDiagram.mk crossed) = 1 :=
  show (if crossed.degree = 2 ∧ crossed.pair 0 = 2 then (1 : ℚ) else 0) = 1 from
    if_pos ⟨rfl, by decide⟩

/-- Value: `crossFunctional` is `0` on the nested diagram. -/
theorem crossFunctional_mk_nested : crossFunctional (ChordDiagram.mk nested) = 0 :=
  show (if nested.degree = 2 ∧ nested.pair 0 = 2 then (1 : ℚ) else 0) = 0 from
    if_neg (by decide)

/-- Example (degree `2`): the function that is `1` on the crossed diagram with two chords and `0`
elsewhere is a weight system of degree `2`. It vanishes on the diagram of two chords that do not
cross, where one chord is isolated, and the four-term relations with two chords say nothing. -/
theorem crossFunctional_mem : crossFunctional ∈ weightSystem ℚ 2 := by
  refine VassilievAgreement.mem_weightSystem_iff.2
    ⟨fun C hC => ?_, fun D hD => ?_, fun D₁ D₂ D₃ D₄ h => ?_⟩
  · obtain ⟨D, rfl⟩ := mk_surjective C
    exact if_neg fun h => hC h.1
  · exact if_neg fun h => not_hasIsolatedChord_of_pair_zero D h.1 h.2 hD
  · have e := congrArg (fun x => TrivSqZeroExt.snd (crossHom x)) (cls_fourTerm ℚ h)
    simp only [map_add, crossHom_cls, TrivSqZeroExt.snd_add, snd_crossWeight] at e
    exact e

/-- Value (degree `2`: the space of weight systems has dimension one): every weight system of
degree `2` is a multiple of `crossFunctional`. -/
theorem eq_smul_crossFunctional {W : ChordDiagram → ℚ} (hW : W ∈ weightSystem ℚ 2) :
    W = W (ChordDiagram.mk crossed) • crossFunctional := by
  obtain ⟨h1, h2, -⟩ := VassilievAgreement.mem_weightSystem_iff.1 hW
  funext C
  by_cases hC : C.degree = 2
  · rcases eq_mk_crossed_or_nested_of_degree_eq_two C hC with rfl | rfl
    · rw [Pi.smul_apply, crossFunctional_mk_crossed, smul_eq_mul, mul_one]
    · rw [Pi.smul_apply, crossFunctional_mk_nested, smul_eq_mul, mul_zero]
      exact h2 nested hasIsolatedChord_nested
  · rw [h1 C hC, Pi.smul_apply,
      (VassilievAgreement.mem_weightSystem_iff.1 crossFunctional_mem).1 C hC, smul_zero]

/-- Non-example (the degree is part of the notion): `crossFunctional` is not a weight system of
degree `3`. -/
theorem crossFunctional_not_mem : crossFunctional ∉ weightSystem ℚ 3 := fun h => by
  have h1 := (VassilievAgreement.mem_weightSystem_iff.1 h).1 (ChordDiagram.mk crossed) (by decide)
  rw [crossFunctional_mk_crossed] at h1
  exact one_ne_zero h1

variable (F : Type) [CommRing F]

/-- Degenerate case (degree `0`): the function `I₀` that is `1` on the diagram without chords is
a weight system of degree `0`. -/
theorem emptyFunctional_mem : emptyFunctional F ∈ weightSystem F 0 := by
  refine VassilievAgreement.mem_weightSystem_iff.2
    ⟨fun C hC => if_neg hC, fun D hD => if_neg fun h0 => ?_, fun D₁ D₂ D₃ D₄ h => ?_⟩
  · obtain ⟨i, hi, -, -⟩ := exists_lt_of_hasIsolatedChord D hD
    have h0' : D.degree = 0 := h0
    omega
  · show (if D₂.degree = 0 then (1 : F) else 0) + (if D₄.degree = 0 then 1 else 0) =
      (if D₁.degree = 0 then 1 else 0) + if D₃.degree = 0 then 1 else 0
    rw [h.1, h.2.1, h.2.2.1]

/-- Value (degree `0`): every weight system of degree `0` is a multiple of `I₀`. -/
theorem eq_smul_emptyFunctional {W : ChordDiagram → F} (hW : W ∈ weightSystem F 0) :
    W = W (ChordDiagram.mk empty) • emptyFunctional F := by
  funext C
  by_cases hC : C.degree = 0
  · rw [eq_mk_empty_of_degree_eq_zero C hC, Pi.smul_apply]
    show _ = _ • (if (ChordDiagram.mk empty).degree = 0 then (1 : F) else 0)
    rw [if_pos (show (ChordDiagram.mk empty).degree = 0 from rfl), smul_eq_mul, mul_one]
  · rw [(VassilievAgreement.mem_weightSystem_iff.1 hW).1 C hC, Pi.smul_apply]
    show _ = _ • (if C.degree = 0 then (1 : F) else 0)
    rw [if_neg hC, smul_zero]

/-- Degenerate case (degree `1`): the only weight system of degree `1` is zero, the one chord
of a diagram of order `1` being isolated. -/
theorem weightSystem_one : weightSystem F 1 = ⊥ := by
  rw [eq_bot_iff]
  intro W hW
  obtain ⟨h1, h2, -⟩ := VassilievAgreement.mem_weightSystem_iff.1 hW
  rw [Submodule.mem_bot]
  funext C
  by_cases hC : C.degree = 1
  · rw [eq_mk_theta_of_degree_eq_one C hC]
    exact h2 theta hasIsolatedChord_theta
  · exact h1 C hC

/-- A weight system of degree `m` in the sense of the page, a function on the chord diagrams of
degree `m` alone, is the same as a member of `weightSystem F m`: restriction to degree `m` is a
linear equivalence, the inverse being extension by zero. -/
theorem exists_linearEquiv_restrict (m : ℕ) :
    ∃ e : weightSystem F m ≃ₗ[F] VassilievAgreement.printedWeightSystem F m,
      ∀ (W : weightSystem F m) (C : {C : ChordDiagram // C.degree = m}), (e W).1 C = W.1 C.1 :=
  ⟨VassilievAgreement.weightSystemEquivPrinted F m, fun _ _ => rfl⟩

/-- Property: `𝒲` is graded by the degree: the spaces of weight systems of the different
degrees are independent, so that `𝒲` is their direct sum. -/
theorem iSupIndep_weightSystem : iSupIndep (weightSystem F) :=
  VassilievAgreement.iSupIndep_weightSystem F

end WeightSystem

section Orientation

/-- The diagram with the chords `{0, 1}`, `{2, 5}`, `{3, 7}`, `{4, 6}`, which no rotation of the
circle takes to its mirror image. -/
def chiral : LinearChordDiagram where
  degree := 4
  pair i := if hi : i < 8 then
    ((![1, 0, 5, 7, 6, 2, 4, 3] : Fin 8 → Fin 8) ⟨i, hi⟩ : ℕ) else i
  pair_pair i := by
    by_cases hi : i < 8
    · have h : ∀ j : Fin 8, (![1, 0, 5, 7, 6, 2, 4, 3] : Fin 8 → Fin 8)
          ((![1, 0, 5, 7, 6, 2, 4, 3] : Fin 8 → Fin 8) j) = j := by decide
      simp only [hi, ↓reduceDIte, Fin.is_lt, Fin.eta, h]
    · simp only [hi, ↓reduceDIte]
  pair_eq_self i := by
    by_cases hi : i < 8
    · rw [dif_pos hi]
      have h : ∀ j : Fin 8, (![1, 0, 5, 7, 6, 2, 4, 3] : Fin 8 → Fin 8) j ≠ j := by decide
      exact ⟨fun e => absurd (Fin.ext e) (h ⟨i, hi⟩), fun e => absurd hi (by omega)⟩
    · rw [dif_neg hi]
      exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- The partners of the endpoints of `chiral` after the eight rotations of the circle. -/
def chiralRotations : List (List ℕ) :=
  (List.range 8).map fun k =>
    (List.range 8).map fun i => (chiral.pair ((i + k) % 8) + 8 - k) % 8

/-- The function on chord diagrams that is `1` on the diagram `chiral` on the oriented circle and
`0` on every other diagram, its mirror image included. -/
def chiralFunctional : ChordDiagram → ℕ :=
  Quot.lift
    (fun D => if D.degree = 4 ∧ (List.range 8).map D.pair ∈ chiralRotations then 1 else 0)
    fun D E h => by
      refine if_congr ?_ rfl rfl
      rw [h.1]
      refine and_congr_right fun h4 => ?_
      have hE : ∀ i < 8, E.pair i = (D.pair ((i + 1) % 8) + 7) % 8 := fun i hi => by
        have := h.2 i (by omega)
        rwa [h4] at this
      have hD : ∀ i < 8, D.pair i < 8 := fun i hi => by
        by_contra hc
        have h2 := (D.pair_eq_self (D.pair i)).2 (by omega)
        rw [D.pair_pair] at h2
        exact absurd ((D.pair_eq_self _).1 h2.symm) (by omega)
      have key : ∀ l ∈ chiralRotations,
          (List.range 8).map (fun i => (l.getD ((i + 1) % 8) 0 + 7) % 8) ∈ chiralRotations ∧
          (List.range 8).map (fun i => (l.getD ((i + 7) % 8) 0 + 1) % 8) ∈ chiralRotations := by
        decide
      have eE : (List.range 8).map E.pair = (List.range 8).map
          (fun i => (((List.range 8).map D.pair).getD ((i + 1) % 8) 0 + 7) % 8) :=
        List.map_congr_left fun i hi => by
          rw [hE i (List.mem_range.1 hi)]
          simp [List.getD_eq_getElem?_getD, Nat.mod_lt]
      have eD : (List.range 8).map D.pair = (List.range 8).map
          (fun i => (((List.range 8).map E.pair).getD ((i + 7) % 8) 0 + 1) % 8) :=
        List.map_congr_left fun i hi => by
          have hi' := List.mem_range.1 hi
          have h7 := hE ((i + 7) % 8) (Nat.mod_lt _ (by norm_num))
          have hd := hD i hi'
          rw [show ((i + 7) % 8 + 1) % 8 = i by omega] at h7
          simp [List.getD_eq_getElem?_getD, Nat.mod_lt, h7]
          omega
      exact ⟨fun hl => eE ▸ (key _ hl).1, fun hl => eD ▸ (key _ hl).2⟩

/-- Value: closing a linear diagram keeps the orientation of the line: the closure of `chiral`
is recognised as that diagram on the oriented circle. -/
theorem chiralFunctional_mk_chiral : chiralFunctional (ChordDiagram.mk chiral) = 1 :=
  show (if chiral.degree = 4 ∧ (List.range 8).map chiral.pair ∈ chiralRotations then 1 else 0) = 1
    from if_pos (by decide)

end Orientation

section Realization

/-- The figure eight in the plane `x₂ = 0`: `e^{it}` goes to `(sin t, cos t sin t, 0)`. -/
noncomputable def figureEight (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  (z : ℂ).im • EuclideanSpace.single 0 1 +
    ((z : ℂ).re * (z : ℂ).im) • EuclideanSpace.single 1 1

theorem figureEight_exp (t : ℝ) : figureEight (Circle.exp t) =
    Real.sin t • EuclideanSpace.single 0 1 +
      (Real.cos t * Real.sin t) • EuclideanSpace.single 1 1 := by
  simp [figureEight, Circle.coe_exp, Complex.exp_re, Complex.exp_im]

theorem deriv_figureEight (t : ℝ) : deriv (fun t => figureEight (Circle.exp t)) t =
    Real.cos t • EuclideanSpace.single 0 1 +
      (Real.cos t * Real.cos t - Real.sin t * Real.sin t) • EuclideanSpace.single 1 1 := by
  simp only [figureEight_exp]
  refine (((Real.hasDerivAt_sin t).smul_const _).add ?_).deriv
  have h := ((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)).smul_const
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  exact h.congr_deriv (by rw [show -Real.sin t * Real.sin t + Real.cos t * Real.cos t =
    Real.cos t * Real.cos t - Real.sin t * Real.sin t by ring])

/-- The two preimages of the double point of the figure eight are `1` and `-1`. -/
theorem figureEight_eq_iff (z w : Circle) : figureEight z = figureEight w ↔
    z = w ∨ (z = Circle.exp 0 ∧ w = Circle.exp Real.pi) ∨
      (z = Circle.exp Real.pi ∧ w = Circle.exp 0) := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp [figureEight] at h0 h1
    have key : ∀ z : Circle, (z : ℂ).im = 0 → z = Circle.exp 0 ∨ z = Circle.exp Real.pi := by
      intro z hz
      have hn := Circle.normSq_coe z
      rw [Complex.normSq_apply, hz] at hn
      rcases mul_self_eq_one_iff.1 (show (z : ℂ).re * (z : ℂ).re = 1 by linarith) with h | h
      · left; ext; simp [Complex.ext_iff, h, hz]
      · right; ext; simp [Circle.coe_exp, Complex.ext_iff, h, hz]
    by_cases hw : (w : ℂ).im = 0
    · rcases key z (h0.trans hw) with ha | ha <;> rcases key w hw with hb | hb <;> simp [ha, hb]
    · left
      rw [h0] at h1
      exact Circle.ext (Complex.ext (mul_right_cancel₀ hw h1) h0)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [figureEight]

theorem linearIndependent_deriv_figureEight :
    LinearIndependent ℝ ![deriv (fun t => figureEight (Circle.exp t)) 0,
      deriv (fun t => figureEight (Circle.exp t)) Real.pi] ∧
    LinearIndependent ℝ ![deriv (fun t => figureEight (Circle.exp t)) Real.pi,
      deriv (fun t => figureEight (Circle.exp t)) 0] := by
  constructor <;>
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp [deriv_figureEight] at h0 h1
    constructor <;> linarith

/-- Instance: the figure eight realises the diagram with one chord. -/
theorem isRealizedBy_figureEight : (ChordDiagram.mk theta).IsRealizedBy figureEight := by
  refine ⟨?_, fun t h => ?_, theta, fun i => if i = 1 then Real.pi else 0, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [figureEight_exp]
    fun_prop
  · rw [deriv_figureEight] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp at h0 h1
    nlinarith [Real.sin_sq_add_cos_sq t]
  · intro i (hi : i < 2) j (hj : j < 2) hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp [Real.pi_pos]
  · intro i (hi : i < 2)
    interval_cases i <;> simp <;> linarith [Real.pi_pos]
  · intro z w
    rw [figureEight_eq_iff]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, by decide, by simp, by simp [theta]⟩
      · exact ⟨1, by decide, by simp, by simp [theta]⟩
    · rintro ⟨i, hi, rfl, rfl⟩
      change i < 2 at hi
      interval_cases i <;> simp [theta]
  · intro i (hi : i < 2)
    interval_cases i
    · simpa [theta] using linearIndependent_deriv_figureEight.1
    · simpa [theta] using linearIndependent_deriv_figureEight.2

/-- Non-example: the figure eight has one double point, so it does not realise two nested
chords. -/
theorem not_isRealizedBy_figureEight_nested :
    ¬ (ChordDiagram.mk nested).IsRealizedBy figureEight := by
  rintro ⟨-, -, D, θ, hD, hθ, h2π, hiff, -⟩
  obtain ⟨hdeg, -⟩ := (VassilievRealizationAgreement.mk_eq_mk_iff D nested).1 hD
  have hn : D.degree = 2 := hdeg.symm
  rw [hn] at hθ h2π hiff
  have hne : ∀ i < 4, D.pair i ≠ i := fun i hi e => by
    have := (D.pair_eq_self i).1 e; omega
  have hmem : ∀ i < 4, Circle.exp (θ i) = Circle.exp 0 ∨
      Circle.exp (θ i) = Circle.exp Real.pi := by
    intro i hi
    have hp : D.pair i < 4 := by
      by_contra hc
      have h2 := (D.pair_eq_self (D.pair i)).2 (by omega)
      rw [D.pair_pair] at h2
      exact hne i hi h2.symm
    have hK := (hiff _ _).2 (Or.inr ⟨i, hi, rfl, rfl⟩)
    rcases (figureEight_eq_iff _ _).1 hK with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd (ChordDiagramSymbolAgreement.eq_of_exp_eq hθ h2π hi hp h).symm (hne i hi)
    · exact .inl h
    · exact .inr h
  have hinj : ∀ i < 4, ∀ j < 4, Circle.exp (θ i) = Circle.exp (θ j) → i = j := fun i hi j hj =>
    ChordDiagramSymbolAgreement.eq_of_exp_eq hθ h2π hi hj
  rcases hmem 0 (by omega) with a | a <;> rcases hmem 1 (by omega) with b | b <;>
    rcases hmem 2 (by omega) with c | c <;>
    first
      | exact absurd (hinj 0 (by omega) 1 (by omega) (a.trans b.symm)) (by omega)
      | exact absurd (hinj 0 (by omega) 2 (by omega) (a.trans c.symm)) (by omega)
      | exact absurd (hinj 1 (by omega) 2 (by omega) (b.trans c.symm)) (by omega)

/-- Property: a map realises at most one chord diagram, so the cyclic order of its double points
is part of the notion. -/
theorem eq_of_isRealizedBy {C C' : ChordDiagram} {K : Circle → EuclideanSpace ℝ (Fin 3)}
    (h : C.IsRealizedBy K) (h' : C'.IsRealizedBy K) : C = C' := by
  obtain ⟨-, -, D, θ, rfl, hθ, h2, hiff, -⟩ := h
  obtain ⟨-, -, D', θ', rfl, hθ', h2', hiff', -⟩ := h'
  have key : ∀ (E : LinearChordDiagram) (φ : ℕ → ℝ), StrictMonoOn φ (Set.Iio (2 * E.degree)) →
      (∀ i < 2 * E.degree, φ i < φ 0 + 2 * Real.pi) →
      (∀ z w, K z = K w ↔ z = w ∨
        ∃ i < 2 * E.degree, z = Circle.exp (φ i) ∧ w = Circle.exp (φ (E.pair i))) →
      ChordDiagramSymbolAgreement.Marks (fun z w => z ≠ w ∧ K z = K w) E φ := by
    refine fun E φ hφ hφ2 hK => ⟨hφ, hφ2, fun z w => ⟨fun h => ?_, ?_⟩⟩
    · exact ((hK z w).1 h.2).resolve_left h.1
    · rintro ⟨i, hi, rfl, rfl⟩
      exact ⟨fun e => ChordDiagramSymbolAgreement.pair_ne E hi
          (ChordDiagramSymbolAgreement.eq_of_exp_eq hφ hφ2 hi
            (ChordDiagramSymbolAgreement.pair_lt E hi) e).symm,
        (hK _ _).2 (.inr ⟨i, hi, rfl, rfl⟩)⟩
  exact ChordDiagramSymbolAgreement.mk_eq_of_marks (key D θ hθ h2 hiff) (key D' θ' hθ' h2' hiff')

open VassilievWitness in
/-- Instance in degree two: `twoLoops` realises the crossed diagram. -/
theorem isRealizedBy_twoLoops : (ChordDiagram.mk crossed).IsRealizedBy twoLoops := by
  refine ⟨contDiff_twoLoops, deriv_twoLoops_ne_zero, crossed, quarter, rfl,
    strictMono_quarter.strictMonoOn _, quarter_lt, fun z w => ?_, fun i hi => ?_⟩
  · rw [twoLoops_eq_iff]
    refine or_congr_right (exists_congr fun i => and_congr_right fun hi => ?_)
    simp [crossed, hi]
  · change i < 4 at hi
    simpa [crossed, hi] using linearIndependent_deriv_twoLoops hi

/-- Non-example: the map that realises the crossed diagram does not realise the nested one, which
has the same number of chords. -/
theorem not_isRealizedBy_twoLoops_nested :
    ¬ (ChordDiagram.mk nested).IsRealizedBy VassilievWitness.twoLoops := fun h => by
  obtain ⟨-, k, hk⟩ := (VassilievRealizationAgreement.mk_eq_mk_iff crossed nested).1
    (eq_of_isRealizedBy isRealizedBy_twoLoops h)
  have h0 := hk 0 (show 0 < 4 by omega)
  have h1 := hk 1 (show 1 < 4 by omega)
  simp [crossed, nested, Nat.mod_lt] at h0 h1
  omega

/-- A figure eight whose two branches are tangent: `e^{it}` goes to
`(sin t, cos t sin² t, 0)`. -/
noncomputable def tangentEight (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  (z : ℂ).im • EuclideanSpace.single 0 1 +
    ((z : ℂ).re * (z : ℂ).im * (z : ℂ).im) • EuclideanSpace.single 1 1

theorem deriv_tangentEight (t : ℝ) : deriv (fun t => tangentEight (Circle.exp t)) t =
    Real.cos t • EuclideanSpace.single 0 1 +
      (2 * Real.cos t * Real.cos t * Real.sin t - Real.sin t * Real.sin t * Real.sin t) •
        EuclideanSpace.single 1 1 := by
  simp only [tangentEight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  refine (((Real.hasDerivAt_sin t).smul_const _).add ?_).deriv
  have h := (((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)).mul
    (Real.hasDerivAt_sin t)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  exact h.congr_deriv (by congr 1; simp only [Pi.mul_apply]; ring)

/-- Non-example (transversality): the immersed curve `tangentEight` has one double point, where
its branches are tangent, and realises no chord diagram. -/
theorem not_isRealizedBy_tangentEight (C : ChordDiagram) : ¬ C.IsRealizedBy tangentEight := by
  rintro ⟨-, -, D, θ, -, hθ, h2π, hiff, hli⟩
  have him : ∀ z w : Circle, tangentEight z = tangentEight w → z ≠ w → (z : ℂ).im = 0 := by
    intro z w h hne
    by_contra hz
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp [tangentEight] at h0 h1
    rw [← h0] at h1
    exact hne (Circle.ext (Complex.ext (mul_right_cancel₀ hz (mul_right_cancel₀ hz h1)) h0))
  rcases Nat.eq_zero_or_pos D.degree with hd | hd
  · rcases (hiff (Circle.exp 0) (Circle.exp Real.pi)).1 (by simp [tangentEight]) with
      h | ⟨i, hi, -⟩
    · have h1 := congrArg (fun z : Circle => ((z : ℂ)).re) h
      simp [Circle.coe_exp] at h1
      linarith
    · omega
  · have hi : 0 < 2 * D.degree := by omega
    have hp := ChordDiagramSymbolAgreement.pair_lt D hi
    have he := (hiff _ _).2 (.inr ⟨0, hi, rfl, rfl⟩)
    have hne : Circle.exp (θ 0) ≠ Circle.exp (θ (D.pair 0)) := fun e =>
      ChordDiagramSymbolAgreement.pair_ne D hi
        (ChordDiagramSymbolAgreement.eq_of_exp_eq hθ h2π hi hp e).symm
    have ha : Real.sin (θ 0) = 0 := by simpa [Circle.coe_exp] using him _ _ he hne
    have hb : Real.sin (θ (D.pair 0)) = 0 := by
      simpa [Circle.coe_exp] using him _ _ he.symm hne.symm
    have hc : Real.cos (θ (D.pair 0)) ≠ 0 := fun hc => by
      simpa [hb, hc] using Real.sin_sq_add_cos_sq (θ (D.pair 0))
    refine hc (LinearIndependent.pair_iff.1 (hli 0 hi) (Real.cos (θ (D.pair 0)))
      (-Real.cos (θ 0)) ?_).1
    rw [deriv_tangentEight, deriv_tangentEight, ha, hb]
    simp [smul_smul, mul_comm]

/-- An injective closed curve with a cusp: `e^{it}` goes to `(cos t, sin t (1 - cos t), 0)`. -/
noncomputable def cuspCurve (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  (z : ℂ).re • EuclideanSpace.single 0 1 +
    ((z : ℂ).im * (1 - (z : ℂ).re)) • EuclideanSpace.single 1 1

theorem deriv_cuspCurve_zero : deriv (fun t => cuspCurve (Circle.exp t)) 0 = 0 := by
  simp only [cuspCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  refine HasDerivAt.deriv ?_
  have h := ((Real.hasDerivAt_cos 0).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (((Real.hasDerivAt_sin 0).mul ((Real.hasDerivAt_cos 0).const_sub 1)).smul_const
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
  exact h.congr_deriv (by simp)

/-- Non-example (immersion): a smooth injective curve with a cusp realises no chord diagram, the
empty one included. -/
theorem not_isRealizedBy_cuspCurve (C : ChordDiagram) : ¬ C.IsRealizedBy cuspCurve :=
  fun h => h.2.1 0 deriv_cuspCurve_zero

open scoped Classical in
/-- Link to `Knot.IsEmbeddingOfChords`: a map that realises the diagram `C` embeds the finite
set of chords joining the marked points of some cut of `C`. -/
theorem exists_isEmbeddingOfChords_of_isRealizedBy {C : ChordDiagram}
    {K : Circle → EuclideanSpace ℝ (Fin 3)} (h : C.IsRealizedBy K) :
    ∃ (D : LinearChordDiagram) (θ : ℕ → ℝ), ChordDiagram.mk D = C ∧
      Knot.IsEmbeddingOfChords
        ((Finset.range (2 * D.degree)).image fun i =>
          s(Circle.exp (θ i), Circle.exp (θ (D.pair i)))) K := by
  obtain ⟨hsm, him, D, θ, hC, hθ, h2π, hiff, hli⟩ := h
  refine ⟨D, θ, hC, ?_, ?_, Manifold.contMDiff_circle_of_contDiff_comp_exp hsm, ?_, fun z w => ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    rw [Sym2.mk_isDiag_iff]
    exact fun e => ChordDiagramSymbolAgreement.pair_ne D (Finset.mem_range.1 hi)
      (ChordDiagramSymbolAgreement.eq_of_exp_eq hθ h2π (Finset.mem_range.1 hi)
        (ChordDiagramSymbolAgreement.pair_lt D (Finset.mem_range.1 hi)) e).symm
  · intro c hc c' hc' z hz hz'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc'
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_range.1 hj
    have hpi := ChordDiagramSymbolAgreement.pair_lt D hi'
    have hpj := ChordDiagramSymbolAgreement.pair_lt D hj'
    have inj : ∀ {a b : ℕ}, a < 2 * D.degree → b < 2 * D.degree →
        Circle.exp (θ a) = Circle.exp (θ b) → a = b :=
      fun ha hb => ChordDiagramSymbolAgreement.eq_of_exp_eq hθ h2π ha hb
    rcases Sym2.mem_iff.1 hz with rfl | rfl <;> rcases Sym2.mem_iff.1 hz' with e | e
    · rw [inj hi' hj' e]
    · rw [inj hi' hpj e, D.pair_pair, Sym2.eq_swap]
    · rw [show j = D.pair i from (inj hpi hj' e).symm, D.pair_pair, Sym2.eq_swap]
    · rw [show j = i by simpa [D.pair_pair] using congrArg D.pair (inj hpi hpj e).symm]
  · refine Knot.hasOnlyDoublePoints_of_comp_circleExp hsm him fun z w hzw hK => ?_
    obtain ⟨i, hi, rfl, rfl⟩ := ((hiff z w).1 hK).resolve_left hzw
    refine (Manifold.isDoublePoint_circle_iff
      (Manifold.mdifferentiable_circle_of_contDiff_comp_exp hsm) _).2
      ⟨θ i, θ (D.pair i), hzw, Set.ext fun v => ⟨fun hv => ?_, ?_⟩, hli i hi⟩
    · rcases (hiff (Circle.exp (θ i)) v).1 (Eq.symm hv) with e | ⟨j, hj, e, rfl⟩
      · exact .inl e.symm
      · rw [ChordDiagramSymbolAgreement.eq_of_exp_eq hθ h2π hi hj e]
        exact .inr rfl
    · rintro (rfl | rfl)
      exacts [rfl, hK.symm]
  · rw [hiff]
    refine or_congr_right ⟨?_, fun h => ?_⟩
    · rintro ⟨i, hi, rfl, rfl⟩
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
    · obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, Finset.mem_range.1 hi, rfl, rfl⟩
      · exact ⟨D.pair i, ChordDiagramSymbolAgreement.pair_lt D (Finset.mem_range.1 hi), rfl,
          by rw [D.pair_pair]⟩

end Realization

section ReducedLink

/-- A chord over the diagram `B`: the new chord `{0, 2n + 1}` with `B` between its ends. -/
def cover (B : LinearChordDiagram) : LinearChordDiagram where
  degree := B.degree + 1
  pair i := if i = 0 then 2 * B.degree + 1 else if i = 2 * B.degree + 1 then 0
    else if i < 2 * B.degree + 1 then B.pair (i - 1) + 1 else i
  pair_pair i := by
    by_cases h0 : i = 0
    · subst h0; simp
    by_cases h1 : i = 2 * B.degree + 1
    · subst h1; simp
    by_cases h : i < 2 * B.degree + 1
    · have := pair_lt B (show i - 1 < 2 * B.degree by omega)
      simp only [h0, h1, h, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        add_tsub_cancel_right, B.pair_pair, add_lt_add_iff_right, this,
        show B.pair (i - 1) + 1 ≠ 2 * B.degree + 1 by omega]
      omega
    · simp only [h0, h1, h, ↓reduceIte]
  pair_eq_self i := by
    have := B.pair_eq_self (i - 1)
    split_ifs <;> omega

/-- A diagram whose chord at `0` is met by no other chord is that chord over a diagram, followed
by another diagram. -/
theorem exists_eq_cover_concat (D : LinearChordDiagram) (h0 : 0 < D.pair 0)
    (hiso : ∀ k, 0 < k → k < D.pair 0 → 0 < D.pair k ∧ D.pair k < D.pair 0) :
    ∃ B C, D = (cover B).concat C := by
  have hn : 0 < D.degree := by
    by_contra h
    have := pair_of_le D (show 2 * D.degree ≤ 0 by omega)
    omega
  have hj := pair_lt D (show 0 < 2 * D.degree by omega)
  have hin : ∀ k, 0 < k → k < D.pair 0 → D.pair k ≠ k := fun k _ hk =>
    pair_ne_self D (by omega)
  -- the endpoints under the chord are even in number
  obtain ⟨m, hm⟩ : ∃ m, D.pair 0 = 2 * m + 1 := by
    have hev : Even (Finset.Ioo 0 (D.pair 0)).card := by
      have hsum : (∑ _k ∈ Finset.Ioo 0 (D.pair 0), (1 : ZMod 2)) = 0 :=
        Finset.sum_involution (fun k _ => D.pair k) (fun _ _ => by decide)
          (fun k hk _ => hin k (Finset.mem_Ioo.1 hk).1 (Finset.mem_Ioo.1 hk).2)
          (fun k hk => Finset.mem_Ioo.2 (hiso k (Finset.mem_Ioo.1 hk).1 (Finset.mem_Ioo.1 hk).2))
          (fun k _ => D.pair_pair k)
      rw [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even] at hsum
      exact hsum
    rw [Nat.card_Ioo] at hev
    obtain ⟨m, hm⟩ := hev
    exact ⟨m, by omega⟩
  have hbi : ∀ k < 2 * m, 0 < D.pair (k + 1) ∧ D.pair (k + 1) < 2 * m + 1 := fun k hk => by
    have := hiso (k + 1) (by omega) (by omega)
    omega
  have hci : ∀ k, 2 * m + 1 < k → 2 * m + 1 < D.pair k := fun k hk => by
    by_contra hc
    rcases Nat.eq_zero_or_pos (D.pair k) with e | e
    · have := D.pair_pair k
      rw [e, hm] at this
      omega
    · by_cases e' : D.pair k = 2 * m + 1
      · have := D.pair_pair k
        rw [e', ← hm, D.pair_pair] at this
        omega
      · have := hiso (D.pair k) e (by omega)
        rw [D.pair_pair] at this
        omega
  let B : LinearChordDiagram :=
    { degree := m
      pair := fun k => if k < 2 * m then D.pair (k + 1) - 1 else k
      pair_pair := fun k => by
        by_cases hk : k < 2 * m
        · have := hbi k hk
          simp only [hk, ↓reduceIte, show D.pair (k + 1) - 1 < 2 * m by omega,
            show D.pair (k + 1) - 1 + 1 = D.pair (k + 1) by omega, D.pair_pair]
          omega
        · simp only [hk, ↓reduceIte]
      pair_eq_self := fun k => by
        by_cases hk : k < 2 * m
        · have := hbi k hk
          have := hin (k + 1) (by omega) (by omega)
          simp only [hk, ↓reduceIte]
          omega
        · simp only [hk, ↓reduceIte]
          exact ⟨fun _ => by omega, fun _ => trivial⟩ }
  let C : LinearChordDiagram :=
    { degree := D.degree - (m + 1)
      pair := fun k => D.pair (k + (2 * m + 2)) - (2 * m + 2)
      pair_pair := fun k => by
        have := hci (k + (2 * m + 2)) (by omega)
        simp only [show D.pair (k + (2 * m + 2)) - (2 * m + 2) + (2 * m + 2) =
          D.pair (k + (2 * m + 2)) by omega, D.pair_pair]
        omega
      pair_eq_self := fun k => by
        have := hci (k + (2 * m + 2)) (by omega)
        have hne := D.pair_eq_self (k + (2 * m + 2))
        have hne' : D.pair (k + (2 * m + 2)) ≠ 2 * m + 2 + k + 0 ∨
            2 * D.degree ≤ k + (2 * m + 2) := by
          rcases em (D.pair (k + (2 * m + 2)) = k + (2 * m + 2)) with e | e
          · exact Or.inr (hne.1 e)
          · exact Or.inl (by omega)
        constructor
        · intro e
          omega
        · intro e
          have := hne.2 (by omega)
          omega }
  have hd : D.degree = ((cover B).concat C).degree := by
    show D.degree = B.degree + 1 + (D.degree - (m + 1))
    show D.degree = m + 1 + (D.degree - (m + 1))
    omega
  refine ⟨B, C, eq_of_pair_eq hd fun i hi => ?_⟩
  show D.pair i = if i < 2 * (m + 1) then
      (if i = 0 then 2 * m + 1 else if i = 2 * m + 1 then 0
        else if i < 2 * m + 1 then (if i - 1 < 2 * m then D.pair (i - 1 + 1) - 1 else i - 1) + 1
        else i)
    else D.pair (i - 2 * (m + 1) + (2 * m + 2)) - (2 * m + 2) + 2 * (m + 1)
  by_cases h1 : i < 2 * (m + 1)
  · rw [if_pos h1]
    by_cases e : i = 0
    · rw [if_pos e, e, hm]
    by_cases e' : i = 2 * m + 1
    · rw [if_neg e, if_pos e', e', ← hm, D.pair_pair]
    · have := hbi (i - 1) (by omega)
      rw [if_neg e, if_neg e', if_pos (by omega), if_pos (by omega),
        show i - 1 + 1 = i by omega] at *
      omega
  · rw [if_neg h1, show i - 2 * (m + 1) + (2 * m + 2) = i by omega]
    have := hci i (by omega)
    omega

variable (R : Type) [CommRing R]

/-- The class in `A(○)`. -/
noncomputable def ccls (D : LinearChordDiagram) : ChordDiagramAlgebra R :=
  RingQuot.mkAlgHom R _ (MonoidAlgebra.of R LinearChordDiagram D)

/-- Cutting the circle elsewhere keeps the class. -/
theorem ccls_eq_of_mk_eq {D E : LinearChordDiagram}
    (h : ChordDiagram.mk D = ChordDiagram.mk E) : ccls R D = ccls R E := by
  obtain ⟨f, hf⟩ := exists_algHom_lcls_eq_circle R
  rw [ccls, ccls, ← hf, ← hf, lcls_eq_of_mk_eq R h]

/-- Connected sum. -/
theorem ccls_concat (D E : LinearChordDiagram) : ccls R (D.concat E) = ccls R D * ccls R E := by
  rw [ccls, ccls, ccls, ← map_mul, ← of_concat]

/-- `A(○)` is commutative. -/
theorem ccls_mul_comm (x y : ChordDiagramAlgebra R) : x * y = y * x := by
  have h : ∀ D E, ccls R D * ccls R E = ccls R E * ccls R D := fun D E => by
    rw [← ccls_concat, ← ccls_concat, ccls_eq_of_mk_eq R (mk_concat_comm D E)]
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective R _ y
  induction a using MonoidAlgebra.induction_on with
  | of D =>
    induction b using MonoidAlgebra.induction_on with
    | of E => exact h D E
    | add u v hu hv => rw [map_add, mul_add, add_mul, hu, hv]
    | smul r u hu => rw [map_smul, mul_smul_comm, smul_mul_assoc, hu]
  | add u v hu hv => rw [map_add, mul_add, add_mul, hu, hv]
  | smul r u hu => rw [map_smul, mul_smul_comm, smul_mul_assoc, hu]

/-- Value: `A(○)` is framed: the diagram with one chord, zero in `Aʳ`, is not zero here. -/
theorem ccls_theta_ne_zero [Nontrivial R] : ccls R theta ≠ 0 := by
  obtain ⟨e, he⟩ := exists_algEquiv_lcls_eq_circle R
  intro h
  rw [ccls, ← he, map_eq_zero_iff e e.injective] at h
  exact lcls_theta_pow_ne_zero R 1 (by rw [pow_one, h])

/-- A diagram with an isolated chord is a multiple of the one-chord diagram in `A(○)`. -/
theorem ccls_theta_dvd_of_hasIsolatedChord {D : LinearChordDiagram} (h : D.HasIsolatedChord) :
    ∃ y, ccls R D = ccls R theta * y := by
  obtain ⟨i, hi, hk⟩ := h
  have hi2 : i < 2 * D.degree := by
    by_contra hc
    have := pair_of_le D (show 2 * D.degree ≤ i by omega)
    omega
  have hp := pair_lt D hi2
  -- cut the circle at the start of the isolated chord
  let E := (VassilievRealizationAgreement.rotStep)^[i] D
  have hE : ChordDiagram.mk D = ChordDiagram.mk E :=
    (VassilievRealizationAgreement.mk_eq_mk_iff_exists_iterate D E).2 ⟨i, rfl⟩
  obtain ⟨hd, hsp⟩ := VassilievRealizationAgreement.iterate_rotStep_spec D i
  change E.degree = D.degree at hd
  have hEp : ∀ k < 2 * D.degree, (E.pair k + i) % (2 * D.degree) =
      D.pair ((k + i) % (2 * D.degree)) := hsp
  have hE0 : E.pair 0 = D.pair i - i := by
    have h1 := hEp 0 (by omega)
    rw [zero_add, Nat.mod_eq_of_lt hi2] at h1
    have h2 := pair_lt E (show 0 < 2 * E.degree by omega)
    by_cases h3 : E.pair 0 + i < 2 * D.degree
    · rw [Nat.mod_eq_of_lt h3] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  obtain ⟨B, C, hBC⟩ := exists_eq_cover_concat E (by omega) fun k hk0 hk1 => by
    rw [hE0] at hk1 ⊢
    have h1 := hEp k (by omega)
    rw [Nat.mod_eq_of_lt (show k + i < 2 * D.degree by omega)] at h1
    have h2 := hk (k + i) (by omega) (by omega)
    have h3 := pair_lt E (show k < 2 * E.degree by omega)
    by_cases h4 : E.pair k + i < 2 * D.degree
    · rw [Nat.mod_eq_of_lt h4] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hrot : ChordDiagram.mk (cover B) = ChordDiagram.mk (B.concat theta) := by
    refine mk_eq_of_isRotation ⟨?_, fun k hk => ?_⟩
    · rfl
    · show (if k < 2 * B.degree then B.pair k else theta.pair (k - 2 * B.degree) + 2 * B.degree) =
        ((if (k + 1) % (2 * (B.degree + 1)) = 0 then 2 * B.degree + 1
          else if (k + 1) % (2 * (B.degree + 1)) = 2 * B.degree + 1 then 0
          else if (k + 1) % (2 * (B.degree + 1)) < 2 * B.degree + 1 then
            B.pair ((k + 1) % (2 * (B.degree + 1)) - 1) + 1
          else (k + 1) % (2 * (B.degree + 1))) + (2 * (B.degree + 1) - 1)) % (2 * (B.degree + 1))
      have hk' : k < 2 * (B.degree + 1) := hk
      by_cases h1 : k < 2 * B.degree
      · have := pair_lt B h1
        rw [if_pos h1, Nat.mod_eq_of_lt (show k + 1 < 2 * (B.degree + 1) by omega), if_neg
            (by omega),
          if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel,
          show B.pair k + 1 + (2 * (B.degree + 1) - 1) = B.pair k + 2 * (B.degree + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rcases (by omega : k = 2 * B.degree ∨ k = 2 * B.degree + 1) with rfl | rfl
      · rw [if_neg h1, Nat.mod_eq_of_lt (show 2 * B.degree + 1 < 2 * (B.degree + 1) by omega),
          if_neg (by omega), if_pos rfl, zero_add, Nat.mod_eq_of_lt (by omega), Nat.sub_self]
        show 1 + 2 * B.degree = _
        omega
      · rw [if_neg h1, show 2 * B.degree + 1 + 1 = 2 * (B.degree + 1) by ring, Nat.mod_self,
          if_pos rfl, show 2 * B.degree + 1 + (2 * (B.degree + 1) - 1) =
            2 * B.degree + 2 * (B.degree + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]
        show 0 + 2 * B.degree = _
        omega
  refine ⟨ccls R B * ccls R C, ?_⟩
  rw [ccls_eq_of_mk_eq R hE, hBC, ccls_concat, ccls_eq_of_mk_eq R hrot, ccls_concat,
    ccls_mul_comm R (ccls R B), mul_assoc]

/-- **The two presentations of `Aʳ`.**  The natural map `A(○) → Aʳ` is onto and its kernel is
the ideal generated by the diagram with one chord: setting every diagram with an isolated chord
to zero is the quotient of the algebra of chord diagrams by that ideal. -/
theorem exists_algHom_circle_reduced :
    ∃ f : ChordDiagramAlgebra R →ₐ[R] ReducedChordDiagramAlgebra R,
      (∀ D, f (ccls R D) = cls R D) ∧ Function.Surjective f ∧
        ∀ x, f x = 0 ↔ ∃ y, x = ccls R theta * y := by
  let f : ChordDiagramAlgebra R →ₐ[R] ReducedChordDiagramAlgebra R :=
    RingQuot.liftAlgHom R ⟨RingQuot.mkAlgHom R (reducedRel R), fun {x y} h => by
      rcases h with h | ⟨D, E, h, rfl, rfl⟩
      · obtain ⟨h⟩ := h
        exact RingQuot.mkAlgHom_rel R (reducedRel.fourTerm h)
      · exact RingQuot.mkAlgHom_rel R (reducedRel.rotate h)⟩
  have hf : ∀ a, f (RingQuot.mkAlgHom R (circleRel R) a) =
      RingQuot.mkAlgHom R (reducedRel R) a := fun a =>
    RingQuot.liftAlgHom_mkAlgHom_apply R _ _ a
  refine ⟨f, fun D => hf _, fun z => ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ z
    exact ⟨_, hf a⟩
  · let I : TwoSidedIdeal (ChordDiagramAlgebra R) :=
      TwoSidedIdeal.mk' {z | ∃ y, z = ccls R theta * y} ⟨0, (mul_zero _).symm⟩
        (by rintro _ _ ⟨u, rfl⟩ ⟨w, rfl⟩; exact ⟨u + w, (mul_add _ _ _).symm⟩)
        (by rintro _ ⟨u, rfl⟩; exact ⟨-u, (eq_neg_of_add_eq_zero_left (by
          rw [← mul_add, neg_add_cancel, mul_zero])).symm⟩)
        (by rintro z _ ⟨u, rfl⟩; exact ⟨z * u, by rw [← mul_assoc, ccls_mul_comm R z, mul_assoc]⟩)
        (by rintro _ z ⟨u, rfl⟩; exact ⟨u * z, mul_assoc _ _ _⟩)
    have hI : ∀ z, z ∈ I ↔ ∃ y, z = ccls R theta * y := fun z => by
      simp [I]
    let π : ChordDiagramAlgebra R →+* I.ringCon.Quotient := I.ringCon.mk'
    let g : ReducedChordDiagramAlgebra R →+* I.ringCon.Quotient :=
      RingQuot.lift ⟨π.comp (RingQuot.mkAlgHom R (circleRel R)).toRingHom, fun {a b} h => by
        show π (RingQuot.mkAlgHom R (circleRel R) a) =
          π (RingQuot.mkAlgHom R (circleRel R) b)
        rcases h with h | ⟨D, hD, rfl, rfl⟩
        · rw [RingQuot.mkAlgHom_rel R h]
        · rw [map_zero]
          refine (RingCon.eq _).2 ?_
          have : (ccls R D : ChordDiagramAlgebra R) - 0 ∈ I := by
            rw [sub_zero]
            exact (hI _).2 (ccls_theta_dvd_of_hasIsolatedChord R hD)
          exact (TwoSidedIdeal.rel_iff I _ _).2 this⟩
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
    rw [hf] at hx
    have h1 : π (RingQuot.mkAlgHom R (circleRel R) a) = π 0 := by
      have h2 := congrArg g hx
      rw [map_zero] at h2 ⊢
      rw [← h2]
      show _ = g (RingQuot.mkAlgHom R (reducedRel R) a)
      rw [← AlgHom.coe_toRingHom (RingQuot.mkAlgHom R (reducedRel R)), RingQuot.mkAlgHom_coe]
      exact (RingQuot.lift_mkRingHom_apply (π.comp
        (RingQuot.mkAlgHom R (circleRel R)).toRingHom) _ a).symm
    have := (TwoSidedIdeal.rel_iff I _ _).1 ((RingCon.eq _).1 h1)
    rw [sub_zero] at this
    exact (hI _).1 this
  · rintro ⟨y, rfl⟩
    rw [map_mul, show f (ccls R theta) = cls R theta from hf _, cls_theta, zero_mul]

/-- As a module `A(○)` is the span of all chord diagrams on the circle divided by the span of
the four-term relations alone: neither the product nor the identification of the cuts of one
circle divides out more. -/
theorem exists_linearEquiv_circle :
    ∃ e : ((ChordDiagram →₀ R) ⧸ Submodule.span R {x : ChordDiagram →₀ R |
        ∃ A₁ A₂ A₃ A₄ : LinearChordDiagram, IsFourTerm A₁ A₂ A₃ A₄ ∧
          x = Finsupp.single (ChordDiagram.mk A₂) 1 + Finsupp.single (ChordDiagram.mk A₄) 1 -
            Finsupp.single (ChordDiagram.mk A₁) 1 - Finsupp.single (ChordDiagram.mk A₃) 1}) ≃ₗ[R]
        ChordDiagramAlgebra R,
      ∀ D : LinearChordDiagram,
        e (Submodule.Quotient.mk (Finsupp.single (ChordDiagram.mk D) 1)) = ccls R D :=
  ⟨PrintQuotient.printEquivOf R PrintQuotient.fourTermConcatLeft
      PrintQuotient.fourTermConcatRight PrintQuotient.slideRotation,
    fun D => PrintQuotient.printEquivOf_mk R _ _ _ D⟩

end ReducedLink

section DegreeThree

/-- The partners of the endpoints `0, …, 5`. -/
def six (D : LinearChordDiagram) : List ℕ := (List.range 6).map D.pair

/-- The fifteen matchings of six endpoints. -/
def sixAll : List (List ℕ) :=
  [[1, 0, 3, 2, 5, 4], [1, 0, 4, 5, 2, 3], [1, 0, 5, 4, 3, 2], [2, 3, 0, 1, 5, 4],
    [2, 4, 0, 5, 1, 3], [2, 5, 0, 4, 3, 1], [3, 2, 1, 0, 5, 4], [3, 4, 5, 0, 1, 2],
    [3, 5, 4, 0, 2, 1], [4, 2, 1, 5, 0, 3], [4, 3, 5, 1, 0, 2], [4, 5, 3, 2, 0, 1],
    [5, 2, 1, 4, 3, 0], [5, 3, 4, 1, 2, 0], [5, 4, 3, 2, 1, 0]]

set_option synthInstance.maxSize 2000 in
/-- Every diagram with three chords is one of the fifteen matchings. -/
theorem six_mem {D : LinearChordDiagram} (h : D.degree = 3) : six D ∈ sixAll := by
  have lt : ∀ i < 6, D.pair i < 6 := fun i hi => by
    have := pair_lt D (i := i) (by omega)
    omega
  have key : ∀ a : Fin 6, a ≠ 0 → ∀ b : Fin 6, b ≠ 1 → b ≠ a → ∀ c : Fin 6, c ≠ 2 ∧ c ≠ a ∧
      c ≠ b → ∀ d : Fin 6, d ≠ 3 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c → ∀ e : Fin 6, e ≠ 4 ∧ e ≠ a ∧ e ≠ b ∧
      e ≠ c ∧ e ≠ d → ∀ f : Fin 6, f ≠ 5 ∧ f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ f ≠ e ∧
      (∀ i : Fin 6, ![a, b, c, d, e, f] (![a, b, c, d, e, f] i) = i) →
        [(a : ℕ), b, c, d, e, f] ∈ sixAll := by
    decide +kernel
  set p : Fin 6 → Fin 6 := fun i => ⟨D.pair i, lt i i.2⟩ with hp
  have hne : ∀ i : Fin 6, p i ≠ i := fun i e =>
    absurd (congrArg Fin.val e) (pair_ne_self D (by omega))
  have hinj : ∀ i j : Fin 6, i ≠ j → p i ≠ p j := fun i j hij e =>
    hij (Fin.ext (pair_injective D (congrArg Fin.val e)))
  have hv : (![p 0, p 1, p 2, p 3, p 4, p 5] : Fin 6 → Fin 6) = p := by
    funext i
    fin_cases i <;> rfl
  exact key (p 0) (hne 0) (p 1) (hne 1) (hinj 1 0 (by decide))
    (p 2) ⟨hne 2, hinj 2 0 (by decide), hinj 2 1 (by decide)⟩
    (p 3) ⟨hne 3, hinj 3 0 (by decide), hinj 3 1 (by decide), hinj 3 2 (by decide)⟩
    (p 4) ⟨hne 4, hinj 4 0 (by decide), hinj 4 1 (by decide), hinj 4 2 (by decide),
      hinj 4 3 (by decide)⟩
    (p 5) ⟨hne 5, hinj 5 0 (by decide), hinj 5 1 (by decide), hinj 5 2 (by decide),
      hinj 5 3 (by decide), hinj 5 4 (by decide),
      fun i => by rw [hv]; exact Fin.ext (D.pair_pair i)⟩

/-- `2` on three pairwise crossing chords, `1` on a chord crossed by two chords that do not
cross, `0` on the matchings with an isolated chord. -/
def threeValue (l : List ℕ) : ℤ :=
  if l = [3, 4, 5, 0, 1, 2] then 2
  else if l ∈ [[2, 4, 0, 5, 1, 3], [3, 5, 4, 0, 2, 1], [4, 3, 5, 1, 0, 2]] then 1 else 0

/-- The weight system of degree three on linear diagrams. -/
def threeLinear (D : LinearChordDiagram) : ℤ :=
  if D.degree = 3 then threeValue (six D) else 0

/-- `six` read at an endpoint. -/
theorem six_getD (D : LinearChordDiagram) {i : ℕ} (hi : i < 6) :
    (six D).getD i 0 = D.pair i := by
  simp [six, List.getD_eq_getElem?_getD, hi]

/-- The function of degree three on chord diagrams on the circle. -/
def threeFunctional (F : Type) [CommRing F] : ChordDiagram → F :=
  Quot.lift (fun D => (threeLinear D : F)) fun D E h => by
    refine congrArg (Int.cast (R := F)) ?_
    unfold threeLinear
    rw [h.1]
    by_cases hd : D.degree = 3
    · rw [if_pos hd, if_pos hd]
      have e : six E = (List.range 6).map fun i => ((six D).getD ((i + 1) % 6) 0 + 5) % 6 :=
        List.map_congr_left fun i hi => by
          rw [six_getD D (Nat.mod_lt _ (by norm_num))]
          have := h.2 i (by rw [hd]; exact List.mem_range.1 hi)
          rw [hd] at this
          exact this
      have key : ∀ l ∈ sixAll, threeValue l =
          threeValue ((List.range 6).map fun i => (l.getD ((i + 1) % 6) 0 + 5) % 6) := by
        decide +kernel
      rw [e]
      exact key _ (six_mem hd)
    · rw [if_neg hd, if_neg hd]

/-- The three diagrams that a four-term quadruple builds from the first, on the matchings of six
endpoints. -/
theorem threeValue_fourTerm : ∀ l ∈ sixAll, ∀ a ∈ List.range 6, 0 < a → a < l.getD a 0 →
    let b := l.getD a 0
    let s := fun (x y i : ℕ) => if i = x then y else if i = y then x else i
    let l₂ := (List.range 6).map fun i => s (a - 1) a (l.getD (s (a - 1) a i) 0)
    let l₃ := (List.range 6).map fun i =>
      (fun j => if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j)
        (l.getD (if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i) 0)
    let l₄ := (List.range 6).map fun i => s (b - 1) b (l₃.getD (s (b - 1) b i) 0)
    threeValue l₂ + threeValue l₄ = threeValue l + threeValue l₃ := by
  decide +kernel

/-- Example (degree `3`): the function that is `2` on three pairwise crossing chords, `1` on a
chord crossed by two parallel ones and `0` on the diagrams with an isolated chord is a weight
system of degree `3`. -/
theorem threeFunctional_mem (F : Type) [CommRing F] :
    threeFunctional F ∈ weightSystem F 3 := by
  refine VassilievAgreement.mem_weightSystem_iff.2
    ⟨fun C hC => ?_, fun D hD => ?_, fun D₁ D₂ D₃ D₄ h => ?_⟩
  · obtain ⟨D, rfl⟩ := mk_surjective C
    show ((threeLinear D : ℤ) : F) = 0
    unfold threeLinear
    rw [if_neg (show ¬ D.degree = 3 from hC), Int.cast_zero]
  · show ((threeLinear D : ℤ) : F) = 0
    unfold threeLinear
    by_cases hd : D.degree = 3
    · rw [if_pos hd]
      have key : ∀ l ∈ sixAll, threeValue l ≠ 0 → ∀ i ∈ List.range 6, i < l.getD i 0 →
          ∃ k ∈ List.range 6, i < k ∧ k < l.getD i 0 ∧
            ¬ (i < l.getD k 0 ∧ l.getD k 0 < l.getD i 0) := by
        decide +kernel
      by_contra hv
      obtain ⟨i, hi, hk⟩ := hD
      have hi6 : i < 6 := by
        by_contra hc
        have := pair_of_le D (show 2 * D.degree ≤ i by omega)
        omega
      obtain ⟨k, hk6, hik, hkb, hn⟩ := key _ (six_mem hd)
        (fun e => hv (by rw [e, Int.cast_zero])) i (List.mem_range.2 hi6)
        (by rw [six_getD D hi6]; exact hi)
      rw [six_getD D hi6] at hkb hn
      rw [six_getD D (List.mem_range.1 hk6)] at hn
      exact hn (hk k hik hkb)
    · rw [if_neg hd, Int.cast_zero]
  · show ((threeLinear D₂ : ℤ) : F) + (threeLinear D₄ : ℤ) =
      (threeLinear D₁ : ℤ) + (threeLinear D₃ : ℤ)
    rw [← Int.cast_add, ← Int.cast_add]
    refine congrArg (Int.cast (R := F)) ?_
    obtain ⟨h2, h3, h4, a, b, ha, hab, hb, e2, e3, e4⟩ := h
    unfold threeLinear
    rw [h2, h3, h4]
    by_cases hd : D₁.degree = 3
    · simp only [if_pos hd]
      have ha6 : a < 6 := by
        by_contra hc
        have := pair_of_le D₁ (show 2 * D₁.degree ≤ a by omega)
        omega
      have hb6 : b < 6 := by
        have := pair_lt D₁ (show a < 2 * D₁.degree by omega)
        omega
      have key := threeValue_fourTerm _ (six_mem hd) a (List.mem_range.2 ha6) ha
        (by rw [six_getD D₁ ha6, hb]; exact hab)
      simp only [six_getD D₁ ha6, hb] at key
      have hs : ∀ x y i : ℕ, Equiv.swap x y i = if i = x then y else if i = y then x else i :=
        fun x y i => Equiv.swap_apply_def x y i
      have l3 : six D₃ = (List.range 6).map fun i =>
          (fun j => if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j)
            ((six D₁).getD
              (if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i) 0) :=
        List.map_congr_left fun i hi => by
          have := List.mem_range.1 hi
          rw [six_getD D₁ (by split_ifs <;> omega)]
          exact e3 i
      rw [show six D₂ = (List.range 6).map fun i =>
          (fun j => if j = a - 1 then a else if j = a then a - 1 else j) ((six D₁).getD
            (if i = a - 1 then a else if i = a then a - 1 else i) 0) from
        List.map_congr_left fun i hi => by
          have := List.mem_range.1 hi
          rw [six_getD D₁ (by split_ifs <;> omega), e2 i, hs, hs],
        show six D₄ = (List.range 6).map fun i =>
          (fun j => if j = b - 1 then b else if j = b then b - 1 else j) ((six D₃).getD
            (if i = b - 1 then b else if i = b then b - 1 else i) 0) from
        List.map_congr_left fun i hi => by
          have := List.mem_range.1 hi
          rw [six_getD D₃ (by split_ifs <;> omega), e4 i, hs, hs], l3]
      exact key
    · simp only [if_neg hd, add_zero]

/-- The linear diagrams with three chords of the same partners are equal. -/
theorem eq_of_six_eq {D E : LinearChordDiagram} (hD : D.degree = 3) (hE : E.degree = 3)
    (h : six D = six E) : D = E :=
  eq_of_pair_eq (hD.trans hE.symm) fun i hi => by
    rw [← six_getD D (by omega), ← six_getD E (by omega), h]

/-- Value (degree `3`: the space of weight systems has dimension one, and three pairwise
crossing chords count twice a chord crossed by two parallel ones): every weight system of degree
`3` is a multiple of `threeFunctional`. -/
theorem eq_smul_threeFunctional {F : Type} [CommRing F] {W : ChordDiagram → F}
    (hW : W ∈ weightSystem F 3) :
    W = W (ChordDiagram.mk threeChords) • threeFunctional F := by
  obtain ⟨h1, h2, h4⟩ := VassilievAgreement.mem_weightSystem_iff.1 hW
  have hN : ChordDiagram.mk fourTermN = ChordDiagram.mk threeChords := by
    refine (mk_eq_of_isRotation (show threeChords.IsCutShift fourTermN from
      ⟨rfl, fun i hi => ?_⟩)).symm
    have hi' : i < 6 := hi
    interval_cases i <;> decide
  have hiso : fourTermS.HasIsolatedChord := ⟨1, by decide, fun k hk hk' => by
    have : fourTermS.pair 1 = 2 := by decide
    omega⟩
  have hW6 : W (ChordDiagram.mk fourTermW) = 2 * W (ChordDiagram.mk threeChords) := by
    have := h4 _ _ _ _ isFourTerm_three
    rw [h2 _ hiso, isRotation_fourTermE_threeChords.2.2, hN, zero_add] at this
    rw [this, two_mul]
  funext C
  obtain ⟨D, rfl⟩ := mk_surjective C
  show W _ = W (ChordDiagram.mk threeChords) * ((threeLinear D : ℤ) : F)
  by_cases hd : D.degree = 3
  swap
  · unfold threeLinear
    rw [if_neg hd, Int.cast_zero, mul_zero]
    exact h1 _ hd
  unfold threeLinear
  rw [if_pos hd]
  have key : ∀ l ∈ sixAll,
      (∃ i ∈ List.range 6, i < l.getD i 0 ∧ ∀ k ∈ List.range 6, i < k → k < l.getD i 0 →
          i < l.getD k 0 ∧ l.getD k 0 < l.getD i 0) ∧ threeValue l = 0 ∨
        l = six fourTermE ∧ threeValue l = 1 ∨ l = six threeChords ∧ threeValue l = 1 ∨
        l = six fourTermN ∧ threeValue l = 1 ∨ l = six fourTermW ∧ threeValue l = 2 := by
    decide +kernel
  rcases key _ (six_mem hd) with ⟨⟨i, hi6, hi, hk⟩, v⟩ | ⟨e, v⟩ | ⟨e, v⟩ | ⟨e, v⟩ | ⟨e, v⟩
  · rw [v, Int.cast_zero, mul_zero]
    have hi6' := List.mem_range.1 hi6
    rw [six_getD D hi6'] at hi
    have hp6 : D.pair i < 6 := by have := pair_lt D (show i < 2 * D.degree by omega); omega
    refine h2 D ⟨i, hi, fun k hik hkb => ?_⟩
    have := hk k (List.mem_range.2 (by omega)) hik (by rwa [six_getD D hi6'])
    rwa [six_getD D hi6', six_getD D (by omega)] at this
  · rw [v, eq_of_six_eq hd rfl e, isRotation_fourTermE_threeChords.2.2, Int.cast_one, mul_one]
  · rw [v, eq_of_six_eq hd rfl e, Int.cast_one, mul_one]
  · rw [v, eq_of_six_eq hd rfl e, hN, Int.cast_one, mul_one]
  · rw [v, eq_of_six_eq hd rfl e, hW6, Int.cast_ofNat]
    ring

/-- Value: the weight systems of degree `3` form a free module of rank `1`. -/
theorem exists_linearEquiv_weightSystem_three (F : Type) [CommRing F] :
    ∃ e : weightSystem F 3 ≃ₗ[F] F, ∀ W, e W = W.1 (ChordDiagram.mk threeChords) := by
  have h1 : threeFunctional F (ChordDiagram.mk threeChords) = 1 := by
    show ((threeLinear threeChords : ℤ) : F) = 1
    rw [show threeLinear threeChords = 1 by decide +kernel, Int.cast_one]
  refine ⟨LinearEquiv.ofLinearMap ((LinearMap.proj (ChordDiagram.mk threeChords)).comp
      (weightSystem F 3).subtype)
    (LinearMap.toSpanSingleton F _ ⟨_, threeFunctional_mem F⟩) ?_ ?_, fun W => rfl⟩
  · ext
    simp [h1]
  · refine LinearMap.ext fun W => Subtype.ext ?_
    simpa using (eq_smul_threeFunctional W.2).symm

end DegreeThree

section OnCirclesLink

open LinearChordDiagram

/-- The diagram in `ChordDiagram.OnCircles 1` of a linear chord diagram. -/
def toCircles (D : LinearChordDiagram) : ChordDiagram.OnCircles 1 :=
  ChordDiagram.OnCircles.mk _ (isCode_namedWord D.isNaming_min)

theorem mem_flat_namedWord {D : LinearChordDiagram} {a : ℕ}
    (ha : a ∈ ChordDiagram.flat (D.namedWord fun j => min j (D.pair j))) :
    a < 2 * D.degree ∧ a ≤ D.pair a := by
  obtain ⟨c, hc⟩ := ChordDiagram.mem_flat.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
  rw [List.mem_range] at hj
  rcases min_choice j (D.pair j) with h | h <;> simp only [h]
  · exact ⟨hj, by omega⟩
  · exact ⟨D.pair_lt_numFeet hj, by rw [D.pair_pair]; omega⟩

theorem toCircles_eq_iff (D E : LinearChordDiagram) :
    toCircles E = toCircles D ↔ E.degree = D.degree ∧ ∃ k, ∀ i < 2 * D.degree,
      (E.pair i + k) % (2 * D.degree) = D.pair ((i + k) % (2 * D.degree)) := by
  set N := 2 * D.degree with hN
  rw [toCircles, toCircles, ChordDiagram.OnCircles.mk_eq_mk_iff]
  constructor
  · rintro ⟨r, f, hf, h⟩
    have h0 := h 0
    have hlen : E.degree = D.degree := by
      have := congrArg List.length h0
      simp [namedWord] at this
      omega
    refine ⟨hlen, r 0, fun i hi => ?_⟩
    have hN0 : 0 < N := by omega
    have hget : ∀ q < N, min q (E.pair q) =
        f (min ((q + r 0) % N) (D.pair ((q + r 0) % N))) := by
      intro q hq
      have := congrArg (·[q]?) h0
      simpa [namedWord, List.getElem?_map, List.getElem?_rotate, List.getElem?_range,
        Nat.mod_lt _ hN0, hlen, ← hN, hq] using this
    have hj : E.pair i < N := by
      have := E.pair_lt_numFeet (i := i) (by omega); omega
    have hij : E.pair i ≠ i := E.pair_ne_of_lt (by omega)
    have e := hget i hi
    have e' := hget _ hj
    rw [E.pair_pair, min_comm] at e'
    have hflat : ∀ p < N, min p (D.pair p) ∈
        ChordDiagram.flat (D.namedWord fun j => min j (D.pair j)) := fun p hp =>
      ChordDiagram.mem_flat.2 ⟨0, List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩⟩
    have hp := hf _ (hflat _ (Nat.mod_lt _ hN0)) _ (hflat _ (Nat.mod_lt _ hN0)) (e.symm.trans e')
    rcases (D.isNaming_min _ (Nat.mod_lt _ hN0) _ (Nat.mod_lt _ hN0)).1 hp with h1 | h1
    · have := Nat.ModEq.add_right_cancel' (r 0) (show E.pair i + r 0 ≡ i + r 0 [MOD N] from h1)
      unfold Nat.ModEq at this
      rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at this
      exact absurd this hij
    · exact h1
  · rintro ⟨hlen, k, hk⟩
    -- `back p` is the position of `E` at the position `p` of `D`
    set back : ℕ → ℕ := fun p => (p + (N - k % N)) % N with hback
    have hshift : ∀ q < N, back ((q + k) % N) = q := by
      intro q hq
      have h1 : k % N < N := Nat.mod_lt _ (by omega)
      have h2 : (q + k) + (N - k % N) = q + N * (k / N + 1) := by
        have := Nat.mod_add_div k N
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hback]
      simp only [Nat.mod_add_mod, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
    refine ⟨fun _ => k, fun a => min (back a) (E.pair (back a)), fun a ha b hb hab => ?_,
      fun c => ?_⟩
    · obtain ⟨ha, ha'⟩ := mem_flat_namedWord ha
      obtain ⟨hb, hb'⟩ := mem_flat_namedWord hb
      have hfwd : ∀ x < N, (back x + k) % N = x := by
        intro x hx
        have h1 : k % N < N := Nat.mod_lt _ (by omega)
        have h2 : x + (N - k % N) + k = x + N * (k / N + 1) := by
          have := Nat.mod_add_div k N
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [hback]
        simp only [Nat.mod_add_mod, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hb2 : back b < N := Nat.mod_lt _ (by omega)
      have ha2 : back a < N := Nat.mod_lt _ (by omega)
      rcases (E.isNaming_min _ (by omega) _ (by omega)).1 hab with h | h
      · rw [← hfwd a ha, ← hfwd b hb, h]
      · have hbp : b = D.pair a := by
          rw [← hfwd b hb, h, hk _ ha2, hfwd a ha]
        rw [hbp, D.pair_pair] at hb'
        omega
    · obtain rfl : c = 0 := Subsingleton.elim c 0
      refine List.ext_getElem (by simp [namedWord, hlen]) fun q hq1 hq2 => ?_
      have hq : q < N := by
        simp [namedWord, hlen] at hq1
        omega
      have hp : (q + k) % N < N := Nat.mod_lt _ (by omega)
      simp [namedWord, List.getElem_rotate, ← hN]
      rcases min_choice ((q + k) % N) (D.pair ((q + k) % N)) with h | h <;> rw [h]
      · rw [hshift q hq]
      · have hj : E.pair q < N := by
          have := E.pair_lt_numFeet (i := q) (by omega); omega
        rw [← hk q hq, hshift _ hj, E.pair_pair, min_comm]

theorem exists_toCircles_eq (C : ChordDiagram.OnCircles 1) : ∃ D, toCircles D = C := by
  classical
  obtain ⟨w, hw, rfl⟩ := C.exists_mk
  set l := w 0 with hl
  set S : ℕ → Finset ℕ := fun j => (Finset.range l.length).filter fun x => l[x]? = l[j]? with hS
  have hcard : ∀ j < l.length, ∃ q, q ≠ j ∧ S j = {j, q} := by
    intro j hj
    have h := hw 0 l[j] (List.getElem_mem hj)
    rw [Fin.sum_univ_one, ← hl, List.count_eq_countP] at h
    have h2 : (S j).card = 2 := by
      rw [← h, List.countP_eq_length_filter]
      have : l = (List.range l.length).map fun x => l.getD x 0 :=
        List.ext_getElem (by simp) fun x h1 h2 => by simp [List.getD_eq_getElem?_getD, h1]
      obtain ⟨v, hv⟩ : ∃ v, v = l[j] := ⟨_, rfl⟩
      rw [← hv]
      conv_rhs => rw [this, List.filter_map, List.length_map,
        ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      subst hv
      refine congrArg Finset.card (Finset.ext fun x => ?_)
      simp only [hS, Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
        List.mem_range, Function.comp_apply, beq_iff_eq]
      refine and_congr_right fun hx => ?_
      simp [List.getD_eq_getElem?_getD, hx, hj]
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h2
    have hjm : j ∈ ({a, b} : Finset ℕ) := by
      rw [← he, hS]; simp [hj]
    rcases Finset.mem_insert.1 hjm with rfl | hjb
    · exact ⟨b, hab.symm, he⟩
    · rw [Finset.mem_singleton] at hjb
      subst hjb
      exact ⟨a, hab, by rw [he, Finset.pair_comm]⟩
  choose pr hne hpr using hcard
  have hmem : ∀ j (hj : j < l.length), pr j hj < l.length ∧ l[pr j hj]? = l[j]? := fun j hj => by
    have : pr j hj ∈ S j := by rw [hpr j hj]; simp
    simpa [hS] using this
  have huniq : ∀ j (hj : j < l.length), ∀ x < l.length, l[x]? = l[j]? →
      x = j ∨ x = pr j hj := fun j hj x hx h => by
    have : x ∈ S j := Finset.mem_filter.2 ⟨Finset.mem_range.2 hx, h⟩
    rwa [hpr j hj, Finset.mem_insert, Finset.mem_singleton] at this
  have heven : 2 * (l.length / 2) = l.length := by
    have h := ChordDiagram.IsCode.length_flat hw
    rw [ChordDiagram.flat_fin_one, ← hl] at h
    omega
  let D : LinearChordDiagram :=
    { degree := l.length / 2
      pair := fun j => if h : j < l.length then pr j h else j
      pair_pair := fun j => by
        by_cases h : j < l.length
        · rw [dif_pos h, dif_pos (hmem j h).1]
          rcases huniq _ (hmem j h).1 j h (hmem j h).2.symm with e | e
          · exact absurd e (hne j h).symm
          · exact e.symm
        · rw [dif_neg h, dif_neg h]
      pair_eq_self := fun j => by
        rw [heven]
        by_cases h : j < l.length
        · rw [dif_pos h]
          exact ⟨fun e => absurd e (hne j h), fun e => absurd e (not_le.2 h)⟩
        · rw [dif_neg h]
          exact ⟨fun _ => not_lt.1 h, fun _ => rfl⟩ }
  refine ⟨D, ((ChordDiagram.OnCircles.mk_eq_mk_iff (isCode_namedWord D.isNaming_min) hw).2
    ⟨fun _ => 0, fun a => l.getD a 0, fun a ha b hb hab => ?_, fun c => ?_⟩).symm⟩
  · obtain ⟨ha, ha'⟩ := mem_flat_namedWord ha
    obtain ⟨hb, hb'⟩ := mem_flat_namedWord hb
    have hal : a < l.length := by simpa [D, heven] using ha
    have hbl : b < l.length := by simpa [D, heven] using hb
    rcases huniq a hal b hbl (by simpa [List.getD_eq_getElem?_getD, hal, hbl] using hab.symm)
      with e | e
    · exact e.symm
    · have e' : b = D.pair a := by simp [D, hal, e]
      rw [e', D.pair_pair] at hb'
      omega
  · obtain rfl : c = 0 := Subsingleton.elim c 0
    refine List.ext_getElem (by simp [namedWord, D, heven, ← hl]) fun q hq _ => ?_
    rw [← hl] at hq
    simp [namedWord, D, hq, ← hl]
    rcases min_choice q (pr q hq) with h | h
    · simp [h]
    · have h2 := (hmem q hq).2
      simp [(hmem q hq).1, hq] at h2
      simp [h, h2]

/-- Link to `ChordDiagram.OnCircles 1`: the two renderings of chord diagrams on the circle are in
bijection, a diagram going to the diagram of its Gauss code, with the same number of chords. -/
theorem exists_equiv_onCircles :
    ∃ e : ChordDiagram ≃ ChordDiagram.OnCircles 1,
      (∀ D : LinearChordDiagram, e (.mk D) =
        ChordDiagram.OnCircles.mk (D.namedWord fun j => min j (D.pair j))
          (isCode_namedWord D.isNaming_min)) ∧
      ∀ C, (e C).order = C.degree := by
  have key : ∀ D E, toCircles E = toCircles D ↔ ChordDiagram.mk D = ChordDiagram.mk E :=
    fun D E => (toCircles_eq_iff D E).trans (VassilievRealizationAgreement.mk_eq_mk_iff D E).symm
  let f : ChordDiagram → ChordDiagram.OnCircles 1 :=
    Quot.lift toCircles fun D E h => ((key D E).2 (Quot.sound h)).symm
  have hf : Function.Bijective f :=
    ⟨fun C C' h => by
      induction C using Quot.ind with | _ D => induction C' using Quot.ind with | _ E =>
      exact ((key E D).1 h).symm,
    fun C => (exists_toCircles_eq C).elim fun D hD => ⟨ChordDiagram.mk D, hD⟩⟩
  refine ⟨Equiv.ofBijective f hf, fun D => rfl, fun C => ?_⟩
  induction C using Quot.ind with | _ D =>
  show (toCircles D).order = D.degree
  rw [toCircles, ChordDiagram.OnCircles.order_mk, Fin.sum_univ_one, namedWord, List.length_map,
    List.length_range]
  omega

end OnCirclesLink

end VassilievSanity
