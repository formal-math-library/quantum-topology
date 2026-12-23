/-
Tests of the numbered matrices and crossing relations of the generalised Alexander polynomial.
-/
import Canon.StandardForms.VirtualAlexander
import Canon.Virtual.GeneralizedAlexander.Sanity
import Mathlib.Tactic.FinCases

/-!
# Tests: the numbered generalised Alexander polynomial
-/

namespace StandardForms.VirtualAlexander.Sanity

open Virtual Virtual.OrientedDiagram Virtual.Witnesses Virtual.GeneralizedAlexanderSanity

variable {R : Type} [CommRing R]

/-- The switch of the Alexander biquandle at `s`, `t`. -/
abbrev alexanderSwitch (s t : R) : Matrix (Fin 2) (Fin 2) R :=
  !![t, 1 - s * t; 0, s]

/-- The two classical crossings of the virtual trefoil, both positive, in their given order. -/
def trefoilNumbering : Fin 2 ≃ virtualTrefoil.ClassicalCrossing where
  toFun := ![⟨⟨0, by decide⟩, by decide⟩, ⟨⟨1, by decide⟩, by decide⟩]
  invFun c := ⟨c.1.val % 2, Nat.mod_lt _ two_pos⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The one classical crossing of the virtual Hopf link, a negative one. -/
def hopfNumbering : Fin 1 ≃ virtualHopf.ClassicalCrossing where
  toFun := ![⟨⟨0, by decide⟩, by decide⟩]
  invFun _ := 0
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The classical crossings of the knot with crossings of both signs, the positive one first. -/
def mixedNumbering : Fin 2 ≃ mixedSigns.ClassicalCrossing where
  toFun := ![⟨⟨0, by decide⟩, by decide⟩, ⟨⟨3, by decide⟩, by decide⟩]
  invFun c := ⟨c.1.val / 3 % 2, Nat.mod_lt _ two_pos⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The one classical crossing of the curl with a negative crossing. -/
def kinkNumbering : Fin 1 ≃ kinkNegative.ClassicalCrossing where
  toFun := ![⟨⟨0, by decide⟩, by decide⟩]
  invFun _ := 0
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The same crossings, the negative one first. -/
def mixedNumberingSwapped : Fin 2 ≃ mixedSigns.ClassicalCrossing :=
  (Equiv.swap 0 1).trans mixedNumbering

/-- A diagram has a numbering by `n` numbers exactly when it has `n` classical crossings; the
virtual crossing of the virtual trefoil gets none. -/
theorem nonempty_numbering_iff (X : OrientedDiagram) (n : ℕ) :
    (Nonempty (Numbering X n) ↔ Fintype.card X.ClassicalCrossing = n) ∧
      (Nonempty (Numbering virtualTrefoil 2) ∧ ¬ Nonempty (Numbering virtualTrefoil 3)) := by
  refine ⟨⟨fun ⟨ν⟩ => by simpa using (Fintype.card_congr ν).symm,
    fun h => ⟨(Fintype.equivFinOfCardEq h).symm⟩⟩, ⟨trefoilNumbering⟩, fun ⟨ν⟩ => ?_⟩
  have h2 : Fintype.card virtualTrefoil.ClassicalCrossing = 2 := by decide +kernel
  have h3 := Fintype.card_congr ν
  rw [h2, Fintype.card_fin] at h3
  omega

/-! ### The numbers of the short arcs -/

/-- At a positive crossing the odd number is the arc arriving under and the even one the arc
arriving over; at a negative crossing it is the other way round. -/
theorem shortArc_values :
    shortArc mixedSigns mixedNumbering (0, 0) = (mixedNumbering 0, false) ∧
      shortArc mixedSigns mixedNumbering (0, 1) = (mixedNumbering 0, true) ∧
      shortArc mixedSigns mixedNumbering (1, 0) = (mixedNumbering 1, true) ∧
      shortArc mixedSigns mixedNumbering (1, 1) = (mixedNumbering 1, false) := by
  decide +kernel

/-- Every passage gets exactly one number. -/
theorem shortArc_bijective (X : OrientedDiagram) {n : ℕ} (ν : Fin n ≃ X.ClassicalCrossing) :
    Function.Bijective (shortArc X ν) := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : i = j := ν.injective h1
    fin_cases a <;> fin_cases b <;> simp [shortArc] at h2 ⊢
  · rintro ⟨c, o⟩
    by_cases hp : IsPositiveAt X ν (ν.symm c)
    · refine ⟨(ν.symm c, if o then 1 else 0), ?_⟩
      cases o <;> simp [shortArc, hp]
    · refine ⟨(ν.symm c, if o then 0 else 1), ?_⟩
      cases o <;> simp [shortArc, hp]

/-! ### The matrices -/

/-- For every numbering the numbered matrix is the library's `M - P` with its rows and columns
renamed. -/
theorem crossingBlocks_sub_successorMatrix (X : OrientedDiagram) {n : ℕ}
    (ν : Fin n ≃ X.ClassicalCrossing) (s t : Rˣ) :
    crossingBlocks X ν s t - successorMatrix X ν =
      (X.squareMatrix s t).submatrix (shortArc X ν) (shortArc X ν) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> by_cases hp : IsPositiveAt X ν i <;>
      simp [crossingBlocks, successorMatrix, squareMatrix, relationMatrix, shortArc, hp,
        show X.code.sign X.orientation ↑(ν i) = 1 ↔ IsPositiveAt X ν i from Iff.rfl]
  · simp [crossingBlocks, successorMatrix, squareMatrix, relationMatrix, shortArc, hij]

/-- The blocks of the knot with crossings of both signs. -/
theorem crossingBlocks_mixed (s t : Rˣ) :
    crossingBlocks mixedSigns mixedNumbering s t (0, 0) (0, 1) = 1 - (((s * t)⁻¹ : Rˣ) : R) ∧
      crossingBlocks mixedSigns mixedNumbering s t (0, 1) (0, 1) = ((s⁻¹ : Rˣ) : R) ∧
      crossingBlocks mixedSigns mixedNumbering s t (1, 0) (1, 0) = (s : R) ∧
      crossingBlocks mixedSigns mixedNumbering s t (1, 1) (1, 0) = 1 - (s : R) * t ∧
      crossingBlocks mixedSigns mixedNumbering s t (0, 1) (1, 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [crossingBlocks]

/-- Along the virtual trefoil the short arcs follow one another in one cycle of four, read from
row to column. -/
theorem successorMatrix_trefoil :
    successorMatrix virtualTrefoil trefoilNumbering (R := ℤ) (0, 1) (1, 0) = 1 ∧
      successorMatrix virtualTrefoil trefoilNumbering (R := ℤ) (1, 0) (0, 0) = 1 ∧
      successorMatrix virtualTrefoil trefoilNumbering (R := ℤ) (0, 0) (1, 1) = 1 ∧
      successorMatrix virtualTrefoil trefoilNumbering (R := ℤ) (1, 1) (0, 1) = 1 ∧
      successorMatrix virtualTrefoil trefoilNumbering (R := ℤ) (1, 0) (0, 1) = 0 := by
  decide +kernel

/-- Each row and each column of the successor matrix has one `1`. -/
theorem successorMatrix_permutation :
    (∀ j, ∑ k, successorMatrix mixedSigns mixedNumbering (R := ℤ) j k = 1) ∧
      ∀ k, ∑ j, successorMatrix mixedSigns mixedNumbering (R := ℤ) j k = 1 := by
  decide +kernel

/-- The relations of the virtual Hopf link, whose crossing is negative: `b - s b'` and
`a - t a' - (1 - st) b'`, each component following itself. -/
theorem crossingRelations_hopf (s t : Rˣ) :
    let G := crossingRelations virtualHopf hopfNumbering (alexanderSwitch (s : R) t)
    G (0, 0) (0, 0) = 1 - (s : R) ∧
      G (0, 0) (0, 1) = 0 ∧
      G (0, 1) (0, 0) = -(1 - (s : R) * t) ∧
      G (0, 1) (0, 1) = 1 - (t : R) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp +decide [crossingRelations, incoming, outgoing]

/-- The relations at the first crossing of the virtual trefoil: `b' - s b` and
`a' - t a - (1 - st) b`. -/
theorem crossingRelations_trefoil (s t : Rˣ) :
    let G := crossingRelations virtualTrefoil trefoilNumbering (alexanderSwitch (s : R) t)
    G (0, 0) (1, 0) = 1 ∧
      G (0, 0) (0, 1) = -(s : R) ∧
      G (0, 1) (1, 1) = 1 ∧
      G (0, 1) (0, 0) = -(t : R) ∧
      G (0, 1) (0, 1) =
        -(1 - (s : R) * t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp +decide [crossingRelations, incoming, outgoing]

/-- At a negative curl the arc leaving over arrives under, so `a'` and `b'` are `b` and `a`. -/
theorem crossingRelations_kink (s t : Rˣ) :
    let G := crossingRelations kinkNegative kinkNumbering (alexanderSwitch (s : R) t)
    G (0, 0) (0, 0) = 1 ∧
      G (0, 0) (0, 1) = -(s : R) ∧
      G (0, 1) (0, 0) = -(t : R) ∧
      G (0, 1) (0, 1) =
        1 - (1 - (s : R) * t) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp +decide [crossingRelations, incoming, outgoing]

/-- At the inverse variables the relations of a crossing are invertible combinations of its two
rows of `M - P`: minus the two rows exchanged at a positive crossing, and a triangular combination
at a negative one. -/
theorem crossingRelations_inv_eq (X : OrientedDiagram) {n : ℕ}
    (ν : Fin n ≃ X.ClassicalCrossing) (s t : Rˣ) (i : Fin n) (k : Fin n × Fin 2) :
    let A := crossingBlocks X ν s t - successorMatrix X ν
    let G := crossingRelations X ν (alexanderSwitch ((s⁻¹ : Rˣ) : R) ↑t⁻¹)
    (X.code.sign X.orientation (ν i) = 1 → G (i, 0) k = -A (i, 1) k ∧ G (i, 1) k = -A (i, 0) k) ∧
      (X.code.sign X.orientation (ν i) ≠ 1 → G (i, 0) k = ((s⁻¹ : Rˣ) : R) * A (i, 0) k ∧
        G (i, 1) k = (1 - ((s⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R)) * A (i, 0) k +
          ((t⁻¹ : Rˣ) : R) * A (i, 1) k) := by
  intro A G
  have hs : ((s⁻¹ : Rˣ) : R) * s = 1 := s.inv_mul
  have ht : ((t⁻¹ : Rˣ) : R) * t = 1 := t.inv_mul
  simp only [A, G, crossingBlocks_sub_successorMatrix, crossingRelations, incoming, outgoing,
    Matrix.submatrix_apply, squareMatrix, relationMatrix, id_eq]
  generalize shortArc X ν k = v
  obtain ⟨d, o⟩ := v
  refine ⟨fun hp' => ?_, fun hp' => ?_⟩
  all_goals
    first
      | have hp : IsPositiveAt X ν i := hp'
      | have hp : ¬ IsPositiveAt X ν i := hp'
    rcases eq_or_ne (ν i) d with rfl | hd
    · cases o <;> constructor <;> simp [shortArc, hp, hp', mul_comm] <;> grind
    · cases o <;> constructor <;> simp [shortArc, hp, hd, mul_comm] <;> grind

/-- A switch with four arbitrary entries at the first crossing of the virtual trefoil: the first
row is that of the over strand and takes the second row of the switch. -/
theorem crossingRelations_trefoil_switch (p q u v : R) :
    let G := crossingRelations virtualTrefoil trefoilNumbering !![p, q; u, v]
    G (0, 0) (1, 0) = 1 ∧ G (0, 0) (0, 0) = -u ∧ G (0, 0) (0, 1) = -v ∧
      G (0, 1) (1, 1) = 1 ∧ G (0, 1) (0, 0) = -p ∧ G (0, 1) (0, 1) = -q := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp +decide [crossingRelations, incoming, outgoing]

/-- A switch with four arbitrary entries at the negative crossing of the virtual Hopf link, each
component following itself: the equations are those of a fixed point of the switch. -/
theorem crossingRelations_hopf_switch (p q u v : R) :
    let G := crossingRelations virtualHopf hopfNumbering !![p, q; u, v]
    G (0, 0) (0, 0) = 1 - v ∧ G (0, 0) (0, 1) = -u ∧ G (0, 1) (0, 0) = -q ∧
      G (0, 1) (0, 1) = 1 - p := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp +decide [crossingRelations, incoming, outgoing]

/-! ### The numbers of crossings and the determinants -/

theorem numPositive_numNegative :
    (numPositive virtualTrefoil = 2 ∧ numNegative virtualTrefoil = 0) ∧
      (numPositive virtualHopf = 0 ∧ numNegative virtualHopf = 1) ∧
      (numPositive mixedSigns = 1 ∧ numNegative mixedSigns = 1) ∧
      (numPositive kinkVirtual = 0 ∧ numNegative kinkVirtual = 0) := by
  decide +kernel

/-- Both classical crossings of the virtual trefoil are positive, and its virtual crossing is not
counted. -/
theorem numPositive_numNegative_trefoil :
    numPositive virtualTrefoil = 2 ∧ numNegative virtualTrefoil = 0 := by
  decide +kernel

/-- Every classical crossing is of one of the two signs, and their difference is the writhe. -/
theorem numPositive_sub_numNegative (X : OrientedDiagram) :
    numPositive X + numNegative X = Fintype.card X.ClassicalCrossing ∧
      (numPositive X : ℤ) - numNegative X = X.writhe := by
  have key : ∀ c : X.ClassicalCrossing,
      X.code.sign X.orientation c = -1 ↔ ¬ X.code.sign X.orientation c = 1 := fun c => by
    unfold Diagram.PD.sign; split <;> simp
  have hn : numNegative X = (Finset.univ.filter fun c : X.ClassicalCrossing =>
      ¬ X.code.sign X.orientation c = 1).card := by
    simp only [numNegative, key]
  refine ⟨?_, ?_⟩
  · rw [hn]; exact Finset.card_filter_add_card_filter_not _
  · rw [hn, numPositive, OrientedDiagram.writhe,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun c : X.ClassicalCrossing => X.code.sign X.orientation c = 1)]
    rw [Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.1 hc).2),
      Finset.sum_congr rfl (fun c hc => (key c).2 (Finset.mem_filter.1 hc).2)]
    simp [sub_eq_add_neg]

/-- In the field with seven elements at `s = 2`, `t = 3`, for two numberings of the knot with
crossings of both signs, and for the virtual trefoil. -/
theorem det_values :
    let s : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
    let t : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    (crossingBlocks mixedSigns mixedNumbering s t - successorMatrix mixedSigns mixedNumbering).det
        = 5 ∧
      (crossingBlocks mixedSigns mixedNumberingSwapped s t -
        successorMatrix mixedSigns mixedNumberingSwapped).det = 5 ∧
      mixedSigns.generalizedAlexanderPolynomial s t = 5 ∧
      relationDeterminant mixedSigns mixedNumbering
        (alexanderSwitch ((s⁻¹ : (ZMod 7)ˣ) : ZMod 7) ↑t⁻¹) = 5 ∧
      relationDeterminant virtualHopf hopfNumbering (alexanderSwitch (s : ZMod 7) t) = 2 ∧
      relationDeterminant virtualTrefoil trefoilNumbering
          (alexanderSwitch ((s⁻¹ : (ZMod 7)ˣ) : ZMod 7) ↑t⁻¹) =
        virtualTrefoil.generalizedAlexanderPolynomial s t := by
  decide +kernel

/-- The determinant of the relations of the virtual Hopf link. -/
theorem relationDeterminant_hopf (s t : Rˣ) :
    relationDeterminant virtualHopf hopfNumbering (alexanderSwitch (s : R) t) =
      (1 - (s : R)) * (1 - t) := by
  rw [relationDeterminant, if_pos numCrossingFreeComponents_examples.2.2.2.2.1,
    ← Matrix.det_submatrix_equiv_self
      (⟨![((0, 0) : Fin 1 × Fin 2), (0, 1)], fun j => j.2, by decide, by decide⟩ :
        Fin 2 ≃ Fin 1 × Fin 2),
    Matrix.det_fin_two]
  simp +decide [crossingRelations, incoming, outgoing]

/-- For any switch the determinant of the virtual Hopf link is that of `1 - S`. -/
theorem relationDeterminant_hopf_switch (S : Matrix (Fin 2) (Fin 2) R) :
    relationDeterminant virtualHopf hopfNumbering S = (1 - S).det := by
  rw [relationDeterminant, if_pos numCrossingFreeComponents_examples.2.2.2.2.1,
    ← Matrix.det_submatrix_equiv_self
      (⟨![((0, 0) : Fin 1 × Fin 2), (0, 1)], fun j => j.2, by decide, by decide⟩ :
        Fin 2 ≃ Fin 1 × Fin 2),
    Matrix.det_fin_two, Matrix.det_fin_two]
  simp +decide [crossingRelations, incoming, outgoing]
  ring

/-- It vanishes when a component meets no classical crossing, whatever the other components. -/
theorem relationDeterminant_withCircle (s t : Rˣ)
    (ν : Fin 1 ≃ virtualHopfWithCircle.ClassicalCrossing) :
    relationDeterminant virtualHopfWithCircle ν (alexanderSwitch (s : R) t) = 0 :=
  if_neg (by decide +kernel)

/-- It is not zero at the generic point. -/
theorem relationDeterminant_ne_zero :
    relationDeterminant virtualHopf hopfNumbering
      (alexanderSwitch (sUnit : AlexanderRing) tUnit) ≠ 0 := by
  intro h
  let two : ℚˣ := Units.mk0 2 two_ne_zero
  have h' := congrArg (evalAt two two) h
  rw [relationDeterminant_hopf, map_zero, map_mul, map_sub, map_sub, map_one, evalAt_sUnit,
    evalAt_tUnit] at h'
  norm_num [two] at h'

/-! ### Further values on the diagrams of the library -/

/-- The numbers at the two positive crossings of the virtual trefoil. -/
theorem shortArc_trefoil :
    shortArc virtualTrefoil trefoilNumbering (0, 0) = (trefoilNumbering 0, false) ∧
      shortArc virtualTrefoil trefoilNumbering (0, 1) = (trefoilNumbering 0, true) ∧
      shortArc virtualHopf hopfNumbering (0, 0) = (hopfNumbering 0, true) := by
  decide +kernel

/-- The block of the negative crossing of the virtual Hopf link is lower triangular. -/
theorem crossingBlocks_hopf :
    let s : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
    let t : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    crossingBlocks virtualHopf hopfNumbering s t (0, 1) (0, 0) = 1 - 2 * 3 ∧
      crossingBlocks virtualHopf hopfNumbering s t (0, 0) (0, 1) = 0 := by
  decide +kernel

/-- A circle with a virtual curl alone: no relation, and the determinant is set to zero. -/
theorem relationDeterminant_kinkVirtual (ν : Fin 0 ≃ kinkVirtual.ClassicalCrossing) :
    relationDeterminant kinkVirtual ν (1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 :=
  if_neg (by decide +kernel)

/-- Values of the relations of the virtual Hopf link in the field with seven elements. -/
theorem crossingRelations_hopf_values :
    let s : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
    let t : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    crossingRelations virtualHopf hopfNumbering (alexanderSwitch (s : ZMod 7) t) (0, 0) (0, 0) =
      -1 := by
  decide +kernel

/-- A positive block in the field with seven elements: the under arc gets `1/t`. -/
theorem crossingBlocks_trefoil :
    let s : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
    let t : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    crossingBlocks virtualTrefoil trefoilNumbering s t (0, 0) (0, 0) = 5 := by
  decide +kernel

end StandardForms.VirtualAlexander.Sanity
