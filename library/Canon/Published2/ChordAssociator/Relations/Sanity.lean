import Mathlib.Data.Complex.Basic
import Canon.Associator.Hexagon
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.ChordIndependence
import Canon.Lemmas.StrandChord.FramingFactor
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.StrandChord.TwistAssociator
import Canon.Published2.ChordAssociator.Relations
import Canon.Published2.HorizontalChords.Sanity
import Canon.StrandChord.Associator

/-!
# Tests for the relations of an associator

The relations together are the library's notion of an associator.  The values of the two sides of
the pentagon relation and of the hexagon relation on chords; the second hexagon relation in the
form in which the source prints it, and its proof for every associator.  A series in two variables
with the pentagon equation gives an element with the pentagon relation.  Elements that satisfy all
the relations but one: the unit has no hexagon relation, an associator times the framing factor has
no pentagon relation, `-1` is skew symmetric but not strongly invertible, and `1 + u₁₂ u₂₃` is
strongly invertible but not skew symmetric.  The element `0` satisfies the pentagon relation and the
hexagon relations alone.  In the formulas `u_ij` is the chord joining the strands `i` and `j`, and
the strands are numbered from `1`.
-/

namespace Published2.ChordAssociator.RelationsTests

open StrandChord CompletedChordAlgebra Diagram

/-- A cabling map along which a diagram has one lifting sends it to this lifting. -/
theorem pull_ofDiagram_one {n m : ℕ} {f : Fin m → Option (Fin n)} {D : Diagram (Fin n)}
    {E : Diagram (Fin m)} (h : lifts f D = {E}) : pull ℚ f (ofDiagram ℚ D) = ofDiagram ℚ E := by
  rw [pull_ofDiagram, h]
  exact Multiset.sum_singleton _

/-- A cabling map along which a diagram has two liftings sends it to their sum. -/
theorem pull_ofDiagram_two {n m : ℕ} {f : Fin m → Option (Fin n)} {D : Diagram (Fin n)}
    {E F : Diagram (Fin m)} (h : lifts f D = {E, F}) :
    pull ℚ f (ofDiagram ℚ D) = ofDiagram ℚ E + ofDiagram ℚ F := by
  rw [pull_ofDiagram, h]
  exact Multiset.sum_pair _ _

section Sides

/-- `u₁₂ ⊗ id = u₁₂`. -/
theorem tensorId_chord :
    tensorId ℚ (ofDiagram ℚ (chord (0 : Fin 2) 1)) = ofDiagram ℚ (chord (0 : Fin 3) 1) :=
  pull_ofDiagram_one (by decide)

/-- `id ⊗ u₁₂ = u₂₃`. -/
theorem idTensor_chord :
    idTensor ℚ (ofDiagram ℚ (chord (0 : Fin 2) 1)) = ofDiagram ℚ (chord (1 : Fin 3) 2) :=
  pull_ofDiagram_one (by decide)

/-- Deleting the strand that was added behind gives back the element. -/
theorem delete_last_tensorId (R : Type*) [CommRing R] {n : ℕ}
    (x : CompletedChordAlgebra R (Fin n)) : delete R (Fin.last n) (tensorId R x) = x :=
  delete_addStrand R _ x

/-- Deleting the strand that was added in front gives back the element. -/
theorem delete_zero_idTensor (R : Type*) [CommRing R] {n : ℕ}
    (x : CompletedChordAlgebra R (Fin n)) : delete R 0 (idTensor R x) = x :=
  delete_addStrand R _ x

/-- The left-hand side of the pentagon relation at the chord `u₁₃` is `u₂₄ · u₁₄ · u₁₃`. -/
theorem pentagonLeft_chord :
    pentagonLeft ℚ (ofDiagram ℚ (chord (0 : Fin 3) 2)) =
      ofDiagram ℚ (chord (1 : Fin 4) 3) * ofDiagram ℚ (chord (0 : Fin 4) 3) *
        ofDiagram ℚ (chord (0 : Fin 4) 2) :=
  congrArg₂ _ (congrArg₂ _ (pull_ofDiagram_one (by decide)) (pull_ofDiagram_one (by decide)))
    (pull_ofDiagram_one (by decide))

/-- The right-hand side of the pentagon relation at the chord `u₁₃` is
`(u₁₃ + u₁₄) · (u₁₄ + u₂₄)`. -/
theorem pentagonRight_chord :
    pentagonRight ℚ (ofDiagram ℚ (chord (0 : Fin 3) 2)) =
      (ofDiagram ℚ (chord (0 : Fin 4) 2) + ofDiagram ℚ (chord (0 : Fin 4) 3)) *
        (ofDiagram ℚ (chord (0 : Fin 4) 3) + ofDiagram ℚ (chord (1 : Fin 4) 3)) :=
  congrArg₂ _ (pull_ofDiagram_two (by decide)) (pull_ofDiagram_two (by decide))

/-- The left-hand side of the hexagon relation at `S = u₁₂` and `Φ = u₁₃` is
`u₁₂ · (u₁₂ + u₁₃) · u₁₃`. -/
theorem hexagonLeft_chord :
    hexagonLeft ℚ (ofDiagram ℚ (chord (0 : Fin 2) 1)) (ofDiagram ℚ (chord (0 : Fin 3) 2)) =
      ofDiagram ℚ (chord (0 : Fin 3) 1) *
        (ofDiagram ℚ (chord (0 : Fin 3) 1) + ofDiagram ℚ (chord (0 : Fin 3) 2)) *
        ofDiagram ℚ (chord (0 : Fin 3) 2) :=
  congrArg (· * _)
    (congrArg₂ _ (pull_ofDiagram_one (by decide)) (pull_ofDiagram_two (by decide)))

/-- The right-hand side of the hexagon relation at `S = u₁₂` and `Φ = u₁₃` is
`u₁₃ · u₂₃ · u₁₂`. -/
theorem hexagonRight_chord :
    hexagonRight ℚ (ofDiagram ℚ (chord (0 : Fin 2) 1)) (ofDiagram ℚ (chord (0 : Fin 3) 2)) =
      ofDiagram ℚ (chord (0 : Fin 3) 2) * ofDiagram ℚ (chord (1 : Fin 3) 2) *
        ofDiagram ℚ (chord (0 : Fin 3) 1) := by
  have h1 : addStrand ℚ 1 (ofDiagram ℚ (chord (0 : Fin 2) 1)) = ofDiagram ℚ (chord (0 : Fin 3) 2) :=
    pull_ofDiagram_one (by decide)
  have h2 : permute ℚ (Equiv.swap 0 1) (ofDiagram ℚ (chord (0 : Fin 3) 2)) =
      ofDiagram ℚ (chord (1 : Fin 3) 2) := pull_ofDiagram_one (by decide)
  unfold hexagonRight
  rw [h1, h2, tensorId_chord]

/-- At `S = 1` the right-hand side of the hexagon relation is `Φ²¹³`, which is `u₂₃` for
`Φ = u₁₃`. -/
theorem hexagonRight_one_chord :
    hexagonRight ℚ 1 (ofDiagram ℚ (chord (0 : Fin 3) 2)) = ofDiagram ℚ (chord (1 : Fin 3) 2) := by
  unfold hexagonRight
  rw [map_one, map_one, one_mul, mul_one]
  exact pull_ofDiagram_one (by decide)

end Sides

section Hexagon

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- For the crossing `R = exp(u / 2)` the right-hand side of the hexagon relation is
`R₁₃ · Φ²¹³ · R₁₂` with `R_ij = exp(u_ij / 2)`. -/
theorem hexagonRight_rMatrix (Φ : CompletedChordAlgebra R (Fin 3)) :
    hexagonRight R (rMatrix R 0 1).val Φ =
      (rMatrix R 0 2).val * permute R (Equiv.swap 0 1) Φ * (rMatrix R 0 1).val := by
  have h1 : addStrand R 1 (rMatrix R (0 : Fin 2) 1).val = (rMatrix R (0 : Fin 3) 2).val :=
    pull_rMatrix_of_lifts R (by decide)
  have h2 : tensorId R (rMatrix R (0 : Fin 2) 1).val = (rMatrix R (0 : Fin 3) 1).val :=
    pull_rMatrix_of_lifts R (by decide)
  unfold hexagonRight
  rw [h1, h2]

/-- A cabling map that sends `R_ij` to `R_ab` sends the inverse to the inverse. -/
theorem pull_rMatrix_inv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    {f : κ → Option ι} {i j : ι} {a b : κ} (h : lifts f (chord i j) = {chord a b}) :
    pull R f (rMatrix R i j)⁻¹.val = (rMatrix R a b)⁻¹.val :=
  Units.eq_inv_of_mul_eq_one_right (by
    rw [← pull_rMatrix_of_lifts R h, pull_inv_mul_pull])

/-- For the inverse crossing the right-hand side of the hexagon relation is
`R₁₃⁻¹ · Φ²¹³ · R₁₂⁻¹`. -/
theorem hexagonRight_rMatrix_inv (Φ : CompletedChordAlgebra R (Fin 3)) :
    hexagonRight R (rMatrix R 0 1)⁻¹.val Φ =
      (rMatrix R 0 2)⁻¹.val * permute R (Equiv.swap 0 1) Φ * (rMatrix R 0 1)⁻¹.val := by
  have h1 : addStrand R 1 (rMatrix R (0 : Fin 2) 1)⁻¹.val = (rMatrix R (0 : Fin 3) 2)⁻¹.val :=
    pull_rMatrix_inv R (by decide)
  have h2 : tensorId R (rMatrix R (0 : Fin 2) 1)⁻¹.val = (rMatrix R (0 : Fin 3) 1)⁻¹.val :=
    pull_rMatrix_inv R (by decide)
  unfold hexagonRight
  rw [h1, h2]

/-- The library's associators are the elements that satisfy the four relations. -/
theorem isAssociator_iff (Φ : CompletedChordAlgebra R (Fin 3)) :
    IsAssociator R Φ ↔ IsStronglyInvertible R Φ ∧ IsSkewSymmetric R Φ ∧
      SatisfiesPentagon R Φ ∧ SatisfiesHexagon R Φ := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ⟨h.mul_permute, h.permute_mul⟩, h.pentagon, ?_⟩
    · fin_cases i
      · exact h.delete_zero
      · exact h.delete_one
      · exact h.delete_two
    · exact h.hexagon.trans (hexagonRight_rMatrix R Φ).symm
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1 0, h1 1, h1 2, h2.1, h2.2, h3, h4.trans (hexagonRight_rMatrix R Φ)⟩

/-- Every associator satisfies the second hexagon relation. -/
theorem satisfiesInverseHexagon_of_isAssociator {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsAssociator R Φ) : SatisfiesInverseHexagon R Φ :=
  (h.hexagon_inv R).trans (hexagonRight_rMatrix_inv R Φ).symm

/-- The second hexagon relation in the form of the source: for an invertible `Φ` it says
`(Φ³¹²)⁻¹ · Δ₁R · Φ⁻¹ = R₁₃ · (Φ¹³²)⁻¹ · R₂₃`. -/
theorem satisfiesInverseHexagon_iff (Φ : (CompletedChordAlgebra R (Fin 3))ˣ) :
    SatisfiesInverseHexagon R Φ.val ↔
      permute R (finRotate 3)⁻¹ Φ⁻¹.val * double R 0 (rMatrix R 0 1).val * Φ⁻¹.val =
        (rMatrix R 0 2).val * permute R (Equiv.swap 1 2) Φ⁻¹.val * (rMatrix R 1 2).val := by
  have hinj : Function.Injective (permute R (finRotate 3)) := fun x y h => by
    have h1 := congrArg (permute R (finRotate 3)⁻¹) h
    rwa [permute_permute, permute_permute, inv_mul_cancel, permute_one, permute_one] at h1
  -- both sides of the relation for the inverse crossing are units
  let L := Units.map (permute R (finRotate 3)).toMonoidHom Φ *
    (Units.map (double R (1 : Fin 2)).toMonoidHom (rMatrix R 0 1))⁻¹ * Φ
  let M := (rMatrix R (0 : Fin 3) 2)⁻¹ *
    Units.map (permute R (Equiv.swap 0 1)).toMonoidHom Φ * (rMatrix R (0 : Fin 3) 1)⁻¹
  have h1 : SatisfiesInverseHexagon R Φ.val ↔ L⁻¹ = M⁻¹ := by
    rw [inv_inj, Units.ext_iff]
    unfold SatisfiesInverseHexagon
    rw [hexagonRight_rMatrix_inv]
    rfl
  have hr : permute R (Equiv.swap 0 1) (rMatrix R (0 : Fin 2) 1).val = (rMatrix R 0 1).val :=
    pull_rMatrix_of_lifts R (by decide)
  have h2 : permute R (finRotate 3) (double R 0 (rMatrix R 0 1).val) =
      double R 1 (rMatrix R 0 1).val := by
    conv_rhs => rw [← hr]
    unfold permute double
    rw [pull_pull, pull_pull]
    exact congrArg (fun f => pull R f (rMatrix R (0 : Fin 2) 1).val) (by decide)
  have h3 : permute R (finRotate 3) (rMatrix R (0 : Fin 3) 2).val = (rMatrix R 0 1).val :=
    pull_rMatrix_of_lifts R (by decide)
  have h4 : permute R (finRotate 3) (rMatrix R (1 : Fin 3) 2).val = (rMatrix R 0 2).val :=
    pull_rMatrix_of_lifts R (by decide)
  rw [h1, ← hinj.eq_iff, map_mul, map_mul, map_mul, map_mul, h2, h3, h4, permute_permute,
    permute_permute, mul_inv_cancel, permute_one,
    show finRotate 3 * Equiv.swap 1 2 = Equiv.swap 0 1 by decide, Units.ext_iff]
  simp only [L, M, mul_inv_rev, inv_inv, mul_assoc]
  rfl

end Hexagon

section Series

open ChordDiagram HorizontalChords

variable {R : Type*} [CommRing R] {φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}

/-- A cabling of the element `φ(u₁₂, u₂₃)` is the value of the series `φ` at the cablings of the two
chords. -/
theorem coe_pull_associatorOfSeries (f : Fin 4 → Option (Fin 3)) {a b : HorizontalAlgebra R 4}
    (ha : toChordAlgebra R 4 a = ChordAlgebra.pull R f (ChordAlgebra.of R _ (chord 0 1)))
    (hb : toChordAlgebra R 4 b = ChordAlgebra.pull R f (ChordAlgebra.of R _ (chord 1 2))) :
    (pull R f (associatorOfSeries R φ) : PowerSeries (ChordAlgebra R (Fin 4))) =
      PowerSeries.map (toChordAlgebra R 4).toRingHom (Associator.eval φ a b) := by
  ext d
  refine DFunLike.congr_fun (f := (ChordAlgebra.pull R f).comp (FreeAlgebra.lift R _))
    (g := (toChordAlgebra R 4).comp (FreeAlgebra.lift R _)) (FreeAlgebra.hom_ext ?_)
    (PowerSeries.coeff d φ.1)
  funext x
  fin_cases x
  · simp [ha]
  · simp [hb]

/-- A series `φ(A, B)` that satisfies the pentagon equation in the algebra of horizontal chord
diagrams gives an element `φ(u₁₂, u₂₃)` that satisfies the pentagon relation. -/
theorem satisfiesPentagon_associatorOfSeries (h : Associator.SatisfiesPentagon φ) :
    SatisfiesPentagon R (associatorOfSeries R φ) := by
  refine Subtype.ext ?_
  unfold pentagonLeft pentagonRight idTensor tensorId addStrand double
  simp only [MulMemClass.coe_mul]
  rw [coe_pull_associatorOfSeries (a := HorizontalAlgebra.chord R 1 2 (by decide))
      (b := HorizontalAlgebra.chord R 2 3 (by decide)),
    coe_pull_associatorOfSeries
      (a := HorizontalAlgebra.chord R 0 1 (by decide) + HorizontalAlgebra.chord R 0 2 (by decide))
      (b := HorizontalAlgebra.chord R 1 3 (by decide) + HorizontalAlgebra.chord R 2 3 (by decide)),
    coe_pull_associatorOfSeries (a := HorizontalAlgebra.chord R 0 1 (by decide))
      (b := HorizontalAlgebra.chord R 1 2 (by decide)),
    coe_pull_associatorOfSeries (a := HorizontalAlgebra.chord R 0 1 (by decide))
      (b := HorizontalAlgebra.chord R 1 2 (by decide) + HorizontalAlgebra.chord R 1 3 (by decide)),
    coe_pull_associatorOfSeries
      (a := HorizontalAlgebra.chord R 0 2 (by decide) + HorizontalAlgebra.chord R 1 2 (by decide))
      (b := HorizontalAlgebra.chord R 2 3 (by decide)), ← map_mul, ← map_mul, ← map_mul]
  · exact congrArg _ h.symm
  all_goals
    rw [ChordAlgebra.pull_of_chord _ _ (by decide)]
    simp (decide := true) only [map_add, Tests.toChordAlgebra_chord, Finset.sum_filter,
      Fin.sum_univ_four, if_true, if_false, add_zero, zero_add]

end Series

section Examples

/-- The example of the source: the Knizhnik–Zamolodchikov associator satisfies the relations. -/
theorem kz_relations (Φ : CompletedChordAlgebra ℂ (Fin 3))
    (hΦ : Φ = KZAssociator.kzPhi
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2)) :
    IsStronglyInvertible ℂ Φ ∧ IsSkewSymmetric ℂ Φ ∧ SatisfiesPentagon ℂ Φ ∧
      SatisfiesHexagon ℂ Φ ∧ SatisfiesInverseHexagon ℂ Φ := by
  have h : IsAssociator ℂ Φ := by
    rw [hΦ]
    refine isAssociator_kzPhi_chordPart_of ?_
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [Complex.I_ne_zero]
  obtain ⟨h1, h2, h3, h4⟩ := (isAssociator_iff ℂ Φ).mp h
  exact ⟨h1, h2, h3, h4, satisfiesInverseHexagon_of_isAssociator ℂ h⟩

/-- The unit is strongly invertible, skew symmetric and satisfies the pentagon relation. -/
theorem one_relations (R : Type*) [CommRing R] :
    IsStronglyInvertible R 1 ∧ IsSkewSymmetric R 1 ∧ SatisfiesPentagon R 1 := by
  refine ⟨fun i => map_one _, ⟨?_, ?_⟩, ?_⟩
  · rw [map_one, mul_one]
  · rw [map_one, mul_one]
  · unfold SatisfiesPentagon pentagonLeft pentagonRight
    simp only [map_one, mul_one]

/-- If `exp (x + y) = exp y * exp x`, then the terms of degree one of `x` and `y` commute. -/
theorem component_one_commute {x y : CompletedChordAlgebra ℚ (Fin 3)}
    (hx : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 x = 0)
    (hy : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 y = 0)
    (h : GradedCompletion.exp (x + y) = GradedCompletion.exp y * GradedCompletion.exp x) :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 y *
        GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 x =
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 x *
        GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 y := by
  have h2 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 2) h
  rw [GradedCompletion.component_two_exp (by rw [map_add, hx, hy, add_zero]),
    GradedCompletion.component_mul,
    show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h2
  simp only [GradedCompletion.component_zero_exp, GradedCompletion.component_one_exp,
    GradedCompletion.component_two_exp hx, GradedCompletion.component_two_exp hy, map_add, one_mul,
    mul_one, add_mul, mul_add, Algebra.algebraMap_self, RingHom.id_apply] at h2
  linear_combination (norm := module) (-2 : ℚ) • h2

/-- For `S = exp(c u)` with `c ≠ 0` the unit does not satisfy the hexagon relation: in degree two
the relation would make the chords `u₁₂` and `u₁₃` commute. -/
theorem hexagonLeft_one_ne (c : ℚ) (hc : c ≠ 0) :
    hexagonLeft ℚ (GradedCompletion.exp (c • ofDiagram ℚ (chord (0 : Fin 2) 1))) 1 ≠
      hexagonRight ℚ (GradedCompletion.exp (c • ofDiagram ℚ (chord (0 : Fin 2) 1))) 1 := by
  have hexp (f : Fin 3 → Option (Fin 2)) {x : CompletedChordAlgebra ℚ (Fin 3)}
      (h : pull ℚ f (ofDiagram ℚ (chord (0 : Fin 2) 1)) = x) :
      pull ℚ f (GradedCompletion.exp (c • ofDiagram ℚ (chord (0 : Fin 2) 1))) =
        GradedCompletion.exp (c • x) := by
    rw [← h, ← map_smul]
    exact GradedCompletion.map_exp _ (ChordAlgebra.pull_mem_degreePart ℚ f) _
  have h0 (x : CompletedChordAlgebra ℚ (Fin 3))
      (hx : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 x = 0) :
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 (c • x) = 0 := by
    rw [map_smul, hx, smul_zero]
  have h1 : lifts (fun a : Fin 3 => some ((1 : Fin 2).predAbove a)) (chord (0 : Fin 2) 1) =
      {chord (0 : Fin 3) 1, chord (0 : Fin 3) 2} := by decide
  have h2 : lifts (Fin.insertNth (1 : Fin 3) none fun a : Fin 2 => some a) (chord (0 : Fin 2) 1) =
      {chord (0 : Fin 3) 2} := by decide
  unfold hexagonLeft hexagonRight
  rw [map_one, map_one, one_mul, mul_one, mul_one,
    show double ℚ 1 _ = _ from hexp _ (pull_ofDiagram_two h1),
    show addStrand ℚ 1 _ = _ from hexp _ (pull_ofDiagram_one h2),
    show tensorId ℚ _ = _ from hexp _ tensorId_chord, smul_add]
  intro h
  have h4 := component_one_commute (h0 _ (by rw [component_ofDiagram]; rfl))
    (h0 _ (by rw [component_ofDiagram]; rfl)) h
  simp only [map_smul, component_ofDiagram, degree_chord, if_true, smul_mul_smul_comm] at h4
  exact ChordAlgebra.chord_mul_chord_ne ℚ (smul_right_injective _ (mul_ne_zero hc hc) h4)

/-- The unit does not satisfy the hexagon relation. -/
theorem not_satisfiesHexagon_one : ¬ SatisfiesHexagon ℚ 1 :=
  hexagonLeft_one_ne (algebraMap ℚ ℚ 2⁻¹) (by norm_num)

/-- The unit does not satisfy the second hexagon relation. -/
theorem not_satisfiesInverseHexagon_one : ¬ SatisfiesInverseHexagon ℚ 1 := by
  have h := hexagonLeft_one_ne (-algebraMap ℚ ℚ 2⁻¹) (by norm_num)
  rwa [neg_smul] at h

/-- An associator times the framing factor, a central exponential, satisfies all the relations but
the pentagon relation. -/
theorem mul_framingFactor_relations (R : Type) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) :
    IsStronglyInvertible R (Φ * framingFactor R) ∧ IsSkewSymmetric R (Φ * framingFactor R) ∧
      SatisfiesHexagon R (Φ * framingFactor R) ∧ ¬ SatisfiesPentagon R (Φ * framingFactor R) := by
  refine ⟨fun i => ?_, ⟨mul_framingFactor_permute R h.mul_permute,
    permute_mul_framingFactor R h.permute_mul⟩, ?_, ?_⟩
  · rw [map_mul, delete_framingFactor, mul_one]
    exact ((isAssociator_iff R Φ).mp h).1 i
  · exact (hexagon_mul_framingFactor R h.hexagon).trans (hexagonRight_rMatrix R _).symm
  · exact not_pentagon_mul_framingFactor R
      (component_zero_eq_one_of_pull_eq_one R _ h.delete_zero) h.pentagon

/-- The power series that counts chords has the value `X ^ d` at a diagram with `d` chords. -/
theorem chargeSeries_ofDiagram {ι : Type*} [DecidableEq ι] (D : Diagram ι) :
    chargeSeries ℚ (ofDiagram ℚ D) = PowerSeries.X ^ D.degree := by
  ext d
  rw [coeff_chargeSeries, component_ofDiagram, PowerSeries.coeff_X_pow]
  split_ifs
  · exact ChordAlgebra.augmentation_of ℚ ι _
  · exact map_zero _

/-- The chord `u₁₃` does not satisfy the pentagon relation: the two sides have three and two
chords. -/
theorem not_satisfiesPentagon_chord :
    ¬ SatisfiesPentagon ℚ (ofDiagram ℚ (chord (0 : Fin 3) 2)) := by
  intro h
  have h1 := congrArg (fun x => PowerSeries.coeff 2 (chargeSeries ℚ x))
    ((pentagonLeft_chord.symm.trans h).trans pentagonRight_chord)
  simp only [map_mul, map_add, chargeSeries_ofDiagram, degree_chord] at h1
  rw [show (PowerSeries.X ^ 1 * PowerSeries.X ^ 1 * PowerSeries.X ^ 1 : PowerSeries ℚ) =
      PowerSeries.X ^ 3 by ring,
    show ((PowerSeries.X ^ 1 + PowerSeries.X ^ 1) * (PowerSeries.X ^ 1 + PowerSeries.X ^ 1) :
      PowerSeries ℚ) = PowerSeries.C 4 * PowerSeries.X ^ 2 by rw [map_ofNat]; ring] at h1
  simp [PowerSeries.coeff_X_pow] at h1

/-- The element `0` satisfies the pentagon relation and both hexagon relations, but it is neither
strongly invertible nor skew symmetric. -/
theorem zero_relations :
    (SatisfiesPentagon ℚ 0 ∧ SatisfiesHexagon ℚ 0 ∧ SatisfiesInverseHexagon ℚ 0) ∧
      ¬ IsStronglyInvertible ℚ 0 ∧ ¬ IsSkewSymmetric ℚ 0 := by
  have h01 (n : ℕ) : (0 : CompletedChordAlgebra ℚ (Fin n)) ≠ 1 := fun h =>
    zero_ne_one (((map_zero (chargeSeries ℚ)).symm.trans (congrArg _ h)).trans (map_one _))
  refine ⟨⟨?_, ?_, ?_⟩, fun h => h01 2 ((map_zero _).symm.trans (h 0)), fun h => h01 3 ?_⟩
  · simp only [SatisfiesPentagon, pentagonLeft, pentagonRight, map_zero, mul_zero]
  · simp only [SatisfiesHexagon, hexagonLeft, hexagonRight, map_zero, mul_zero, zero_mul]
  · simp only [SatisfiesInverseHexagon, hexagonLeft, hexagonRight, map_zero, mul_zero, zero_mul]
  · exact (zero_mul _).symm.trans h.1

/-- The element `exp(u₁₂ - u₂₃)` is skew symmetric. -/
theorem isSkewSymmetric_exp : IsSkewSymmetric ℚ (GradedCompletion.exp
    (ofDiagram ℚ (chord (0 : Fin 3) 1) - ofDiagram ℚ (chord (1 : Fin 3) 2))) := by
  have h3 : permute ℚ (Equiv.swap 0 2) (GradedCompletion.exp
      (ofDiagram ℚ (chord (0 : Fin 3) 1) - ofDiagram ℚ (chord (1 : Fin 3) 2))) =
      GradedCompletion.exp
        (-(ofDiagram ℚ (chord (0 : Fin 3) 1) - ofDiagram ℚ (chord (1 : Fin 3) 2))) := by
    refine (GradedCompletion.map_exp _ (ChordAlgebra.pull_mem_degreePart ℚ _) _).trans
      (congrArg GradedCompletion.exp ?_)
    rw [neg_sub]
    exact (map_sub (permute ℚ (Equiv.swap 0 2)) _ _).trans
      (congrArg₂ _ (pull_ofDiagram_one (by decide)) (pull_ofDiagram_one (by decide)))
  have h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0
      (ofDiagram ℚ (chord (0 : Fin 3) 1) - ofDiagram ℚ (chord (1 : Fin 3) 2)) = 0 := by
    rw [map_sub, component_ofDiagram, component_ofDiagram]
    exact sub_self _
  have h4 := GradedCompletion.exp_mul_exp_neg
    (x := -(ofDiagram ℚ (chord (0 : Fin 3) 1) - ofDiagram ℚ (chord (1 : Fin 3) 2)))
    (by rw [map_neg, h0, neg_zero])
  rw [neg_neg] at h4
  unfold IsSkewSymmetric
  rw [h3]
  exact ⟨GradedCompletion.exp_mul_exp_neg h0, h4⟩

/-- The element `-1` is skew symmetric but not strongly invertible. -/
theorem neg_one_relations : IsSkewSymmetric ℚ (-1) ∧ ¬ IsStronglyInvertible ℚ (-1) := by
  refine ⟨?_, fun h => ?_⟩
  · unfold IsSkewSymmetric
    rw [map_neg, map_one, and_self]
    exact (neg_mul_neg (1 : CompletedChordAlgebra ℚ (Fin 3)) 1).trans (one_mul 1)
  have h1 := congrArg (fun x => PowerSeries.coeff 0 (chargeSeries ℚ x)) (h 0)
  simp only [map_neg, map_one] at h1
  norm_num at h1

/-- The element `1 + u₁₂` is not strongly invertible, although deleting the first strand or the
second one sends it to `1`. -/
theorem not_isStronglyInvertible_one_add :
    ¬ IsStronglyInvertible ℚ (1 + ofDiagram ℚ (chord (0 : Fin 3) 1)) := by
  intro h
  have h1 := congrArg (fun x => PowerSeries.coeff 1 (chargeSeries ℚ x)) (h 2)
  have h2 : delete ℚ 2 (ofDiagram ℚ (chord (0 : Fin 3) 1)) = ofDiagram ℚ (chord (0 : Fin 2) 1) :=
    pull_ofDiagram_one (by decide)
  simp only [map_add, map_one, h2, chargeSeries_ofDiagram, degree_chord] at h1
  simp [PowerSeries.coeff_one] at h1

/-- The element `1 + u₁₂ u₂₃` is strongly invertible but not skew symmetric. -/
theorem one_add_relations :
    IsStronglyInvertible ℚ
        (1 + ofDiagram ℚ (chord (0 : Fin 3) 1) * ofDiagram ℚ (chord (1 : Fin 3) 2)) ∧
      ¬ IsSkewSymmetric ℚ
        (1 + ofDiagram ℚ (chord (0 : Fin 3) 1) * ofDiagram ℚ (chord (1 : Fin 3) 2)) := by
  rw [← ofDiagram_mul]
  constructor
  · intro i
    rw [map_add, map_one, delete_ofDiagram_of_count_ne_zero ℚ i (by revert i; decide), add_zero]
  · intro h
    have hp : permute ℚ (Equiv.swap 0 2) (ofDiagram ℚ (chord (0 : Fin 3) 1 * chord 1 2)) =
        ofDiagram ℚ (chord (1 : Fin 3) 2 * chord (0 : Fin 3) 1) := pull_ofDiagram_one (by decide)
    have h1 := congrArg (fun x => PowerSeries.coeff 2 (chargeSeries ℚ x)) h.1
    simp only [map_add, map_one, hp] at h1
    simp only [map_mul, map_add, map_one, chargeSeries_ofDiagram, degree_mul, degree_chord] at h1
    rw [show (1 + PowerSeries.X ^ (1 + 1)) * (1 + PowerSeries.X ^ (1 + 1)) =
      (1 + PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 : PowerSeries ℚ) by
        rw [map_ofNat]; ring] at h1
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one] at h1

end Examples

end Published2.ChordAssociator.RelationsTests
