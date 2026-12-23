import Mathlib.Data.Complex.Basic
import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.ChordSum
import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.StrandChord.FramingFactor
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.StrandChord.RationalPart
import Canon.Lemmas.StrandChord.TwistInduction
import Canon.StrandChord.Associator
import Canon.StrandChord.KZAssociator

/-!
# Tests for associators, twists and rational elements

The insertion of a strand without end points, which gives `id ⊗ Φ` and `Φ ⊗ id`, on a chord.
Elements that are not associators; first consequences of the axioms: an associator has the unit
as term of degree zero and is invertible, two of the three strong invertibility conditions
follow from the other axioms, and the hexagon relation with the inverses holds; the
Knizhnik–Zamolodchikov associator is an associator.  The twist by the unit, by a product and by
an inverse; the first term of a twist; the twist by `R = exp(u / 2)`, which changes no element;
the twist of any element by the exponential of half a chord on the first strand, an element
that is not symmetric; twists of associators by symmetric elements are associators, and any two
associators are related by such a twist.  Rational elements: diagrams, rational multiples,
sums, products and the elements `R_ij`; non-rational elements in degree zero and one; a
rational associator.
-/

namespace StrandChord

open CompletedChordAlgebra Diagram

section AddStrand

/-- Adding a strand in front of two strands moves the chord joining them to the last two of the
three strands: `id ⊗ u₁₂ = u₂₃` in the numbering from `1`. -/
theorem addStrand_zero_chord :
    addStrand ℚ 0 (ofDiagram ℚ (chord (0 : Fin 2) 1)) = ofDiagram ℚ (chord (1 : Fin 3) 2) := by
  unfold addStrand
  rw [pull_ofDiagram, show lifts (Fin.insertNth (0 : Fin 3) none fun a : Fin 2 => some a)
    (chord (0 : Fin 2) 1) = {chord (1 : Fin 3) 2} by decide]
  show ofDiagram ℚ (chord (1 : Fin 3) 2) + 0 = _
  rw [add_zero]

/-- Adding a strand behind two strands keeps the chord joining them: `u₁₂ ⊗ id = u₁₂`. -/
theorem addStrand_two_chord :
    addStrand ℚ 2 (ofDiagram ℚ (chord (0 : Fin 2) 1)) = ofDiagram ℚ (chord (0 : Fin 3) 1) := by
  unfold addStrand
  rw [pull_ofDiagram, show lifts (Fin.insertNth (2 : Fin 3) none fun a : Fin 2 => some a)
    (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 1} by decide]
  show ofDiagram ℚ (chord (0 : Fin 3) 1) + 0 = _
  rw [add_zero]

/-- Deleting a strand that was added gives back the element. -/
theorem delete_addStrand_self (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n + 1))
    (x : CompletedChordAlgebra R (Fin n)) : delete R i (addStrand R i x) = x :=
  delete_addStrand R i x

end AddStrand

section IsAssociator

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The zero element is not an associator: deleting a strand does not send it to the unit. -/
theorem not_isAssociator_zero : ¬ IsAssociator ℚ (0 : CompletedChordAlgebra ℚ (Fin 3)) := by
  intro h
  have h1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 2)) 0)
    h.delete_two
  rw [map_zero, map_zero, GradedCompletion.component_zero_one] at h1
  exact ChordAlgebra.of_ne_zero ℚ (Fin 2) 1 (by rw [map_one]; exact h1.symm)

/-- The element `R ⊗ id = exp(u₁₂ / 2)` on three strands is invertible but not an associator:
deleting the last strand gives `R`, which is not the unit. -/
theorem not_isAssociator_addStrand_rMatrix :
    ¬ IsAssociator ℚ (addStrand ℚ 2 (rMatrix ℚ (0 : Fin 2) 1).val) := by
  intro h
  have h1 := h.delete_two
  rw [show delete ℚ (2 : Fin 3) (addStrand ℚ 2 (rMatrix ℚ (0 : Fin 2) 1).val) =
    (rMatrix ℚ (0 : Fin 2) 1).val from delete_addStrand ℚ 2 _] at h1
  have h2 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 2)) 1) h1
  rw [component_one_rMatrix, GradedCompletion.component_one, if_neg (by decide)] at h2
  have h3 := congrArg (ChordAlgebra.augmentation ℚ (Fin 2)) h2
  rw [map_smul, ChordAlgebra.augmentation_of, map_zero] at h3
  norm_num at h3

/-- The unit is not an associator: it satisfies strong invertibility, skew symmetry and the
pentagon relation, but the hexagon relation would say `Δ₂ R = R₁₃ * R₁₂`, and comparing the
terms of degree two this would make the chords `u₁₂` and `u₁₃` commute. -/
theorem not_isAssociator_one : ¬ IsAssociator ℚ (1 : CompletedChordAlgebra ℚ (Fin 3)) := by
  intro h
  have hex := h.hexagon
  rw [map_one, map_one, one_mul, mul_one, mul_one] at hex
  have h2 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 2) hex
  have hpull : ChordAlgebra.pull ℚ (fun a : Fin 3 => some ((1 : Fin 2).predAbove a))
      (ChordAlgebra.of ℚ (Fin 2) (chord 0 1)) =
      ChordAlgebra.of ℚ (Fin 3) (chord 0 1) + ChordAlgebra.of ℚ (Fin 3) (chord 0 2) := by
    rw [ChordAlgebra.pull_of, show lifts (fun a : Fin 3 => some ((1 : Fin 2).predAbove a))
      (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 1, chord 0 2} by decide]
    show ChordAlgebra.of ℚ (Fin 3) (chord 0 1) + (ChordAlgebra.of ℚ (Fin 3) (chord 0 2) + 0) = _
    rw [add_zero]
  unfold double at h2
  rw [component_pull, component_two_rMatrix, map_smul, map_mul, hpull,
    GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) i
          (rMatrix ℚ (0 : Fin 3) 2).val *
        GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) j
          (rMatrix ℚ (0 : Fin 3) 1).val) 2,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
  simp only [component_zero_rMatrix, component_one_rMatrix, component_two_rMatrix, one_mul,
    mul_one, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, Algebra.algebraMap_self,
    RingHom.id_apply, smul_mul_smul_comm, add_mul, mul_add] at h2
  refine ChordAlgebra.chord_mul_chord_ne ℚ ?_
  generalize ChordAlgebra.of ℚ (Fin 3) (chord 0 1) = a at h2 ⊢
  generalize ChordAlgebra.of ℚ (Fin 3) (chord 0 2) = b at h2 ⊢
  generalize a * a = aa at h2
  generalize b * b = bb at h2
  generalize a * b = ab at h2 ⊢
  generalize b * a = ba at h2 ⊢
  linear_combination (norm := module) (-8 : ℚ) • h2

/-- An associator times the framing factor, a central exponential built from isolated chords,
is not an associator: it keeps strong invertibility, skew symmetry and the hexagon relation, and
the pentagon relation fails in degree four. -/
theorem not_isAssociator_mul_framingFactor (R : Type) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) :
    ¬ IsAssociator R (Φ * framingFactor R) := fun h' =>
  not_pentagon_mul_framingFactor R (component_zero_eq_one_of_pull_eq_one R _ h.delete_zero)
    h.pentagon h'.pentagon

/-- The term of degree zero of an associator is the unit. -/
theorem component_zero_of_isAssociator {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsAssociator R Φ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1 :=
  component_zero_eq_one_of_pull_eq_one R _ h.delete_zero

/-- An associator is invertible, and its inverse is its image under the exchange of the first
and the last strand. -/
theorem isUnit_and_inv_of_isAssociator {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsAssociator R Φ) :
    IsUnit Φ ∧ ∀ Ψ : CompletedChordAlgebra R (Fin 3), Φ * Ψ = 1 →
      Ψ = permute R (Equiv.swap 0 2) Φ := by
  refine ⟨⟨⟨Φ, permute R (Equiv.swap 0 2) Φ, h.mul_permute, h.permute_mul⟩, rfl⟩, ?_⟩
  intro Ψ hΨ
  calc Ψ = permute R (Equiv.swap 0 2) Φ * Φ * Ψ := by rw [h.permute_mul, one_mul]
    _ = permute R (Equiv.swap 0 2) Φ := by rw [mul_assoc, hΨ, mul_one]

/-- Strong invertibility at the last strand, skew symmetry, the pentagon relation and the
hexagon relation imply the two other strong invertibility conditions. -/
theorem isAssociator_of_delete_two {Φ : CompletedChordAlgebra R (Fin 3)}
    (h2 : delete R 2 Φ = 1) (h : Φ * permute R (Equiv.swap 0 2) Φ = 1)
    (h' : permute R (Equiv.swap 0 2) Φ * Φ = 1)
    (hpent : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ)
    (hhex : permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ =
      (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Φ *
        (rMatrix R (0 : Fin 3) 1).val) :
    IsAssociator R Φ :=
  ⟨delete_zero_eq_one_of_delete_two R h2 h,
    delete_one_eq_one_of_pentagon R (delete_zero_eq_one_of_delete_two R h2 h) h2 h h' hpent, h2,
    h, h', hpent, hhex⟩

omit [Algebra ℚ R] in
/-- The unit satisfies strong invertibility, skew symmetry and the pentagon relation. -/
theorem one_axioms :
    delete R 0 (1 : CompletedChordAlgebra R (Fin 3)) = 1 ∧
      delete R 1 (1 : CompletedChordAlgebra R (Fin 3)) = 1 ∧
      delete R 2 (1 : CompletedChordAlgebra R (Fin 3)) = 1 ∧
      (1 : CompletedChordAlgebra R (Fin 3)) * permute R (Equiv.swap 0 2) 1 = 1 ∧
      addStrand R 0 (1 : CompletedChordAlgebra R (Fin 3)) * double R 1 1 * addStrand R 3 1 =
        double R 2 1 * double R 0 1 := by
  simp only [map_one, mul_one, and_self]

/-- The hexagon relation in which `R`, `R₁₃` and `R₁₂` are replaced by their inverses follows
from the axioms of an associator. -/
theorem hexagon_inv_of_isAssociator {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsAssociator R Φ) :
    permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1)⁻¹.val * Φ =
      (rMatrix R (0 : Fin 3) 2)⁻¹.val * permute R (Equiv.swap 0 1) Φ *
        (rMatrix R (0 : Fin 3) 1)⁻¹.val :=
  h.hexagon_inv R

/-- The example of the source: the Knizhnik–Zamolodchikov associator
`Φ_KZ = φ(u₁₂ / (2 π i), u₂₃ / (2 π i))`, the value of the series `KZ.phi` at the chords divided
by `2 π i`, is an associator. -/
theorem isAssociator_evalChords_kz :
    IsAssociator ℂ (evalChords ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ KZ.phi) := by
  have e : evalChords ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ KZ.phi =
      KZAssociator.kzPhi (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
        (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) := by
    unfold evalChords
    exact KZAssociator.map_lift_phi
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) _
  rw [e]
  exact isAssociator_kzPhi_chordPart_of (by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [Complex.I_ne_zero])

end IsAssociator

section Twist

variable (R : Type*) [CommRing R]

/-- Twisting by the unit changes nothing. -/
theorem twist_one_eq_self (Φ : CompletedChordAlgebra R (Fin 3)) : twist R 1 Φ = Φ := by
  unfold twist
  rw [inv_one, Units.val_one, map_one, map_one, map_one, map_one, one_mul, one_mul, mul_one,
    mul_one]

/-- The twist of an element with unit term of degree zero by an element with unit term of degree
zero has unit term of degree zero. -/
theorem component_zero_twist (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (Φ : CompletedChordAlgebra R (Fin 3))
    (hF : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0 F.val = 1)
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 (twist R F Φ) = 1 := by
  have hF' : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0 F⁻¹.val = 1 := by
    have h := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0)
      F.inv_mul
    rwa [GradedCompletion.component_zero_mul, hF, mul_one,
      GradedCompletion.component_zero_one] at h
  unfold twist addStrand double
  rw [GradedCompletion.component_zero_mul, GradedCompletion.component_zero_mul,
    GradedCompletion.component_zero_mul, GradedCompletion.component_zero_mul, component_pull,
    component_pull, component_pull, component_pull, hF, hF', hΦ, map_one, map_one, map_one,
    map_one, mul_one, mul_one, mul_one, mul_one]

/-- Twisting by a product is twisting by the first factor and then by the second. -/
theorem twist_mul_eq_twist_twist (F G : (CompletedChordAlgebra R (Fin 2))ˣ)
    (Φ : CompletedChordAlgebra R (Fin 3)) : twist R (F * G) Φ = twist R G (twist R F Φ) :=
  twist_mul R F G Φ

/-- Twisting by the inverse undoes the twist. -/
theorem twist_inv_twist (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (Φ : CompletedChordAlgebra R (Fin 3)) : twist R F⁻¹ (twist R F Φ) = Φ := by
  rw [← twist_mul, mul_inv_cancel, twist_one]

end Twist

section TwistRMatrix

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Twisting by `R = exp(u / 2)` changes no element, in particular no associator: the
four-term relation makes `u₂₃` commute with `u₁₂ + u₁₃` and `u₁₂` commute with `u₁₃ + u₂₃`, so
the two factors before `Φ` multiply to `exp(-(u₁₂ + u₁₃ + u₂₃) / 2)` and the two factors after
it to the inverse, and `u₁₂ + u₁₃ + u₂₃` commutes with every element on three strands. -/
theorem twist_rMatrix_eq_self (Φ : CompletedChordAlgebra R (Fin 3)) :
    twist R (rMatrix R (0 : Fin 2) 1) Φ = Φ := by
  have ha : addStrand R (0 : Fin 3) (halfChord R (0 : Fin 2) 1) = halfChord R (1 : Fin 3) 2 := by
    unfold addStrand halfChord
    rw [map_smul, pull_ofDiagram,
      show lifts (Fin.insertNth (0 : Fin 3) none (fun a : Fin 2 => some a))
        (chord (0 : Fin 2) 1) = {chord (1 : Fin 3) 2} by decide]
    show _ • (ofDiagram R (chord (1 : Fin 3) 2) + 0) = _
    rw [add_zero]
  have hb : double R (1 : Fin 2) (halfChord R (0 : Fin 2) 1) =
      halfChord R (0 : Fin 3) 1 + halfChord R (0 : Fin 3) 2 := by
    unfold double halfChord
    rw [map_smul, pull_ofDiagram, show lifts (fun a : Fin 3 => some ((1 : Fin 2).predAbove a))
      (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 1, chord 0 2} by decide]
    show _ • (ofDiagram R (chord (0 : Fin 3) 1) + (ofDiagram R (chord (0 : Fin 3) 2) + 0)) = _
    rw [add_zero, smul_add]
  have hc : double R (0 : Fin 2) (halfChord R (0 : Fin 2) 1) =
      halfChord R (0 : Fin 3) 2 + halfChord R (1 : Fin 3) 2 := by
    unfold double halfChord
    rw [map_smul, pull_ofDiagram, show lifts (fun a : Fin 3 => some ((0 : Fin 2).predAbove a))
      (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 2, chord 1 2} by decide]
    show _ • (ofDiagram R (chord (0 : Fin 3) 2) + (ofDiagram R (chord (1 : Fin 3) 2) + 0)) = _
    rw [add_zero, smul_add]
  have he : addStrand R (2 : Fin 3) (halfChord R (0 : Fin 2) 1) = halfChord R (0 : Fin 3) 1 := by
    unfold addStrand halfChord
    rw [map_smul, pull_ofDiagram,
      show lifts (Fin.insertNth (2 : Fin 3) none (fun a : Fin 2 => some a))
        (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 1} by decide]
    show _ • (ofDiagram R (chord (0 : Fin 3) 1) + 0) = _
    rw [add_zero]
  have hexpA : ∀ (i : Fin 3) (x : CompletedChordAlgebra R (Fin 2)),
      addStrand R i (GradedCompletion.exp x) = GradedCompletion.exp (addStrand R i x) :=
    fun i x => GradedCompletion.map_exp _ (ChordAlgebra.pull_mem_degreePart R _) x
  have hexpD : ∀ (i : Fin 2) (x : CompletedChordAlgebra R (Fin 2)),
      double R i (GradedCompletion.exp x) = GradedCompletion.exp (double R i x) :=
    fun i x => GradedCompletion.map_exp _ (ChordAlgebra.pull_mem_degreePart R _) x
  have h0 : ∀ i j : Fin 3, GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0
      (halfChord R i j) = 0 := fun i j => component_zero_halfChord R i j
  have hcomm1 : Commute (halfChord R (1 : Fin 3) 2)
      (halfChord R (0 : Fin 3) 1 + halfChord R (0 : Fin 3) 2) := by
    have h := commute_halfChord_add R (i := (1 : Fin 3)) (j := 2) (k := 0) (by decide)
      (by decide) (by decide)
    have h10 : halfChord R (1 : Fin 3) 0 = halfChord R (0 : Fin 3) 1 := by
      unfold halfChord
      rw [chord_comm (by decide)]
    have h20 : halfChord R (2 : Fin 3) 0 = halfChord R (0 : Fin 3) 2 := by
      unfold halfChord
      rw [chord_comm (by decide)]
    rwa [h10, h20] at h
  have hcomm2 : Commute (halfChord R (0 : Fin 3) 1)
      (halfChord R (0 : Fin 3) 2 + halfChord R (1 : Fin 3) 2) :=
    commute_halfChord_add R (by decide) (by decide) (by decide)
  have hinv : (rMatrix R (0 : Fin 2) 1)⁻¹.val =
      GradedCompletion.exp (-halfChord R (0 : Fin 2) 1) := rfl
  have hval : (rMatrix R (0 : Fin 2) 1).val =
      GradedCompletion.exp (halfChord R (0 : Fin 2) 1) := rfl
  have hS : Commute (halfChord R (0 : Fin 3) 1 + halfChord R (0 : Fin 3) 2 +
      halfChord R (1 : Fin 3) 2) Φ := by
    have h := commute_halfChord_three_pull R (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide)
      (by decide) (by decide) (some : Fin 3 → Option (Fin 3)) (fun d _ => by revert d; decide) Φ
    rwa [pull_some] at h
  have hY : Commute (-halfChord R (1 : Fin 3) 2 +
      -(halfChord R (0 : Fin 3) 1 + halfChord R (0 : Fin 3) 2)) Φ := by
    rw [show -halfChord R (1 : Fin 3) 2 + -(halfChord R (0 : Fin 3) 1 + halfChord R (0 : Fin 3) 2) =
      -(halfChord R (0 : Fin 3) 1 + halfChord R (0 : Fin 3) 2 + halfChord R (1 : Fin 3) 2) by
      abel]
    exact hS.neg_left
  have hY0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0
      (-halfChord R (1 : Fin 3) 2 + -(halfChord R (0 : Fin 3) 1 + halfChord R (0 : Fin 3) 2)) =
        0 := by
    rw [map_add, map_neg, map_neg, map_add, h0, h0, h0, add_zero, neg_zero, add_zero]
  unfold twist
  rw [hinv, hval, hexpA, hexpA, hexpD, hexpD, map_neg, map_neg, ha, hb, hc, he,
    ← GradedCompletion.exp_add (by rw [map_neg, h0, neg_zero])
      (by rw [map_neg, map_add, h0, h0, add_zero, neg_zero]) hcomm1.neg_left.neg_right,
    mul_assoc,
    ← GradedCompletion.exp_add (by rw [map_add, h0, h0, add_zero]) (h0 _ _) hcomm2.symm,
    show halfChord R (0 : Fin 3) 2 + halfChord R (1 : Fin 3) 2 + halfChord R (0 : Fin 3) 1 =
      -(-halfChord R (1 : Fin 3) 2 + -(halfChord R (0 : Fin 3) 1 + halfChord R (0 : Fin 3) 2))
      by abel,
    (GradedCompletion.commute_exp_left hY0 hY).eq, mul_assoc,
    GradedCompletion.exp_mul_exp_neg hY0, mul_one]

/-- Twisting the unit by `R = exp(u / 2)` gives the unit. -/
theorem twist_rMatrix_one : twist R (rMatrix R (0 : Fin 2) 1) 1 = 1 :=
  twist_rMatrix_eq_self R 1

/-- Over the rational numbers, twisting the unit by `R = exp(u / 2)` gives the unit. -/
theorem twist_rMatrix_one_rat : twist ℚ (rMatrix ℚ (0 : Fin 2) 1) 1 = 1 :=
  twist_rMatrix_one ℚ

/-- Half of the diagram on three strands whose chord has both end points on one strand commutes
with every element: a diagram placed on one strand slides through everything. -/
theorem commute_halfChord_self (i : Fin 3) (x : CompletedChordAlgebra R (Fin 3)) :
    Commute (halfChord R i i) x := by
  have h1 : halfChord R i i =
      pull R (fun a : Fin 3 => if a = i then some (0 : Fin 1) else none)
        (halfChord R (0 : Fin 1) 0) := by
    unfold halfChord
    rw [map_smul, pull_ofDiagram,
      show lifts (fun a : Fin 3 => if a = i then some (0 : Fin 1) else none)
        (chord (0 : Fin 1) 0) = {chord i i} by revert i; decide]
    show _ = _ • (ofDiagram R (chord i i) + 0)
    rw [add_zero]
  have h2 : x = pull R (some : Fin 3 → Option (Fin 3)) x := (pull_some R x).symm
  rw [h1, h2]
  refine (commute_pull_pull_of_fibre R (some : Fin 3 → Option (Fin 3))
    (fun a : Fin 3 => if a = i then some (0 : Fin 1) else none) i (fun a ha => ?_) x _).symm
  by_cases hai : a = i
  · rw [hai]
  · rw [if_neg hai] at ha
    exact absurd rfl ha

/-- The element `exp(θ_i / 2)`, where the chord of `θ_i` has both end points on the strand `i`,
commutes with every element. -/
theorem commute_rMatrix_self (i : Fin 3) (x : CompletedChordAlgebra R (Fin 3)) :
    Commute (rMatrix R i i).val x :=
  GradedCompletion.commute_exp_left (component_zero_halfChord R i i) (commute_halfChord_self R i x)

/-- A value of the twist at an element that is not symmetric.  Let `θ` be the diagram on two
strands whose chord has both end points on the first strand.  Twisting any `Φ` by `exp(θ / 2)`
multiplies it on the right by `exp(θ₁ / 2) * R₁₂ ^ 2`, that is by `exp(θ₁ / 2 + u₁₂)`: the
factors before `Φ` are `exp(-θ₂ / 2)` and `exp(-θ₁ / 2)`, those after it are
`exp((θ₁ + θ₂) / 2 + u₁₂)` and `exp(θ₁ / 2)`, and the `θ_i` commute with everything. -/
theorem twist_rMatrix_zero_zero (Φ : CompletedChordAlgebra R (Fin 3)) :
    twist R (rMatrix R (0 : Fin 2) 0) Φ =
      Φ * ((rMatrix R (0 : Fin 3) 0).val * (rMatrix R (0 : Fin 3) 1).val ^ 2) := by
  have ha : addStrand R (0 : Fin 3) (halfChord R (0 : Fin 2) 0) = halfChord R (1 : Fin 3) 1 := by
    unfold addStrand halfChord
    rw [map_smul, pull_ofDiagram,
      show lifts (Fin.insertNth (0 : Fin 3) none (fun a : Fin 2 => some a))
        (chord (0 : Fin 2) 0) = {chord (1 : Fin 3) 1} by decide]
    show _ • (ofDiagram R (chord (1 : Fin 3) 1) + 0) = _
    rw [add_zero]
  have hb : double R (1 : Fin 2) (halfChord R (0 : Fin 2) 0) = halfChord R (0 : Fin 3) 0 := by
    unfold double halfChord
    rw [map_smul, pull_ofDiagram, show lifts (fun a : Fin 3 => some ((1 : Fin 2).predAbove a))
      (chord (0 : Fin 2) 0) = {chord (0 : Fin 3) 0} by decide]
    show _ • (ofDiagram R (chord (0 : Fin 3) 0) + 0) = _
    rw [add_zero]
  have hc : double R (0 : Fin 2) (halfChord R (0 : Fin 2) 0) =
      halfChord R (0 : Fin 3) 0 + (halfChord R (1 : Fin 3) 1 +
        (halfChord R (0 : Fin 3) 1 + halfChord R (0 : Fin 3) 1)) := by
    unfold double halfChord
    rw [map_smul, pull_ofDiagram, show lifts (fun a : Fin 3 => some ((0 : Fin 2).predAbove a))
      (chord (0 : Fin 2) 0) = {chord (0 : Fin 3) 0, chord 1 1, chord 0 1, chord 0 1} by decide]
    show _ • (ofDiagram R (chord (0 : Fin 3) 0) + (ofDiagram R (chord (1 : Fin 3) 1) +
      (ofDiagram R (chord (0 : Fin 3) 1) + (ofDiagram R (chord (0 : Fin 3) 1) + 0)))) = _
    rw [add_zero, smul_add, smul_add, smul_add]
  have he : addStrand R (2 : Fin 3) (halfChord R (0 : Fin 2) 0) = halfChord R (0 : Fin 3) 0 := by
    unfold addStrand halfChord
    rw [map_smul, pull_ofDiagram,
      show lifts (Fin.insertNth (2 : Fin 3) none (fun a : Fin 2 => some a))
        (chord (0 : Fin 2) 0) = {chord (0 : Fin 3) 0} by decide]
    show _ • (ofDiagram R (chord (0 : Fin 3) 0) + 0) = _
    rw [add_zero]
  have hexpA : ∀ (i : Fin 3) (x : CompletedChordAlgebra R (Fin 2)),
      addStrand R i (GradedCompletion.exp x) = GradedCompletion.exp (addStrand R i x) :=
    fun i x => GradedCompletion.map_exp _ (ChordAlgebra.pull_mem_degreePart R _) x
  have hexpD : ∀ (i : Fin 2) (x : CompletedChordAlgebra R (Fin 2)),
      double R i (GradedCompletion.exp x) = GradedCompletion.exp (double R i x) :=
    fun i x => GradedCompletion.map_exp _ (ChordAlgebra.pull_mem_degreePart R _) x
  have h0 : ∀ i j : Fin 3, GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0
      (halfChord R i j) = 0 := fun i j => component_zero_halfChord R i j
  have h1 : addStrand R (0 : Fin 3) (rMatrix R (0 : Fin 2) 0)⁻¹.val =
      (rMatrix R (1 : Fin 3) 1)⁻¹.val := by
    show addStrand R (0 : Fin 3) (GradedCompletion.exp (-halfChord R (0 : Fin 2) 0)) =
      GradedCompletion.exp (-halfChord R (1 : Fin 3) 1)
    rw [hexpA, map_neg, ha]
  have h2 : double R (1 : Fin 2) (rMatrix R (0 : Fin 2) 0)⁻¹.val =
      (rMatrix R (0 : Fin 3) 0)⁻¹.val := by
    show double R (1 : Fin 2) (GradedCompletion.exp (-halfChord R (0 : Fin 2) 0)) =
      GradedCompletion.exp (-halfChord R (0 : Fin 3) 0)
    rw [hexpD, map_neg, hb]
  have h3 : double R (0 : Fin 2) (rMatrix R (0 : Fin 2) 0).val =
      (rMatrix R (0 : Fin 3) 0).val * ((rMatrix R (1 : Fin 3) 1).val *
        ((rMatrix R (0 : Fin 3) 1).val * (rMatrix R (0 : Fin 3) 1).val)) := by
    show double R (0 : Fin 2) (GradedCompletion.exp (halfChord R (0 : Fin 2) 0)) =
      GradedCompletion.exp (halfChord R (0 : Fin 3) 0) *
        (GradedCompletion.exp (halfChord R (1 : Fin 3) 1) *
          (GradedCompletion.exp (halfChord R (0 : Fin 3) 1) *
            GradedCompletion.exp (halfChord R (0 : Fin 3) 1)))
    rw [hexpD, hc,
      GradedCompletion.exp_add (h0 _ _) (by rw [map_add, map_add, h0, h0, add_zero, add_zero])
        (commute_halfChord_self R 0 _),
      GradedCompletion.exp_add (h0 _ _) (by rw [map_add, h0, add_zero])
        (commute_halfChord_self R 1 _),
      GradedCompletion.exp_add (h0 _ _) (h0 _ _) (Commute.refl _)]
  have h4 : addStrand R (2 : Fin 3) (rMatrix R (0 : Fin 2) 0).val =
      (rMatrix R (0 : Fin 3) 0).val := by
    show addStrand R (2 : Fin 3) (GradedCompletion.exp (halfChord R (0 : Fin 2) 0)) =
      GradedCompletion.exp (halfChord R (0 : Fin 3) 0)
    rw [hexpA, he]
  have hc0 : ∀ x : CompletedChordAlgebra R (Fin 3),
      Commute (rMatrix R (0 : Fin 3) 0)⁻¹.val x := fun x =>
    ((commute_rMatrix_self R 0 x).units_inv_left (u := rMatrix R (0 : Fin 3) 0))
  have hc1 : ∀ x : CompletedChordAlgebra R (Fin 3),
      Commute (rMatrix R (1 : Fin 3) 1)⁻¹.val x := fun x =>
    ((commute_rMatrix_self R 1 x).units_inv_left (u := rMatrix R (1 : Fin 3) 1))
  unfold twist
  rw [h1, h2, h3, h4, ((hc1 _).mul_left (hc0 _)).eq, mul_assoc Φ, mul_assoc Φ,
    mul_assoc (rMatrix R (1 : Fin 3) 1)⁻¹.val, ← mul_assoc (rMatrix R (0 : Fin 3) 0)⁻¹.val,
    Units.inv_mul, one_mul, ← mul_assoc (rMatrix R (1 : Fin 3) 1)⁻¹.val, Units.inv_mul, one_mul,
    pow_two, (commute_rMatrix_self R 0 _).eq]

/-- The factor of the preceding value cannot be moved to the left of `Φ`: for `Φ` the chord
joining the first and the last strand, the terms of degree two would differ by the commutator
of the chords `u₁₃` and `u₁₂`.  So the value depends on the order of the factors of the twist. -/
theorem twist_rMatrix_zero_zero_chord_ne :
    twist ℚ (rMatrix ℚ (0 : Fin 2) 0) (ofDiagram ℚ (chord (0 : Fin 3) 2)) ≠
      (rMatrix ℚ (0 : Fin 3) 0).val * (rMatrix ℚ (0 : Fin 3) 1).val ^ 2 *
        ofDiagram ℚ (chord (0 : Fin 3) 2) := by
  rw [twist_rMatrix_zero_zero]
  intro h
  rw [← mul_assoc, ← (commute_rMatrix_self ℚ 0 (ofDiagram ℚ (chord (0 : Fin 3) 2))).eq,
    mul_assoc, mul_assoc] at h
  have h' := (rMatrix ℚ (0 : Fin 3) 0).mul_right_inj.mp h
  have hr1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1
      ((rMatrix ℚ (0 : Fin 3) 1).val ^ 2) = ChordAlgebra.of ℚ (Fin 3) (chord 0 1) := by
    rw [pow_two, GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) i
          (rMatrix ℚ (0 : Fin 3) 1).val *
        GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) j
          (rMatrix ℚ (0 : Fin 3) 1).val) 1,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [component_zero_rMatrix, component_one_rMatrix, one_mul, mul_one, Nat.sub_zero,
      Nat.sub_self, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← add_smul]
    norm_num
  have hr0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0
      ((rMatrix ℚ (0 : Fin 3) 1).val ^ 2) = 1 := by
    rw [pow_two, GradedCompletion.component_zero_mul, component_zero_rMatrix, one_mul]
  have h2 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 2) h'
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) i
          (ofDiagram ℚ (chord (0 : Fin 3) 2)) *
        GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) j
          ((rMatrix ℚ (0 : Fin 3) 1).val ^ 2)) 2,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) i
          ((rMatrix ℚ (0 : Fin 3) 1).val ^ 2) *
        GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) j
          (ofDiagram ℚ (chord (0 : Fin 3) 2))) 2,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
  simp only [component_ofDiagram, degree_chord, hr1, hr0, Nat.sub_zero, Nat.sub_self,
    Nat.reduceSub, zero_mul, mul_zero, zero_add, add_zero, if_true,
    show ((0 : ℕ) = 1) = False from by simp, show ((2 : ℕ) = 1) = False from by simp,
    if_false] at h2
  exact ChordAlgebra.chord_mul_chord_ne ℚ h2

/-- The twist of an associator by an invertible symmetric element that becomes `1` when either
strand is deleted is an associator. -/
theorem isAssociator_twist_of_symmetric {Φ : CompletedChordAlgebra R (Fin 3)}
    (hΦ : IsAssociator R Φ) (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val) (h0 : delete R 0 F.val = 1)
    (h1 : delete R 1 F.val = 1) : IsAssociator R (twist R F Φ) :=
  isAssociator_twist R hΦ F hsym ⟨1, by rw [h0, map_one]⟩ ⟨1, by rw [h1, map_one]⟩

/-- Any two associators are related by the twist by an invertible symmetric element that becomes
`1` when either strand is deleted. -/
theorem exists_twist_eq_of_isAssociator {Φ Φ' : CompletedChordAlgebra R (Fin 3)}
    (hΦ : IsAssociator R Φ) (hΦ' : IsAssociator R Φ') :
    ∃ F : (CompletedChordAlgebra R (Fin 2))ˣ, permute R (Equiv.swap 0 1) F.val = F.val ∧
      delete R 0 F.val = 1 ∧ delete R 1 F.val = 1 ∧ Φ' = twist R F Φ :=
  exists_symmetric_twist R hΦ hΦ'

end TwistRMatrix

section IsRational

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]

/-- The class of a diagram is rational. -/
theorem isRational_ofDiagram (D : Diagram ι) : IsRational R (ofDiagram R D) := by
  intro d
  by_cases hd : d = D.degree
  · refine ⟨{D}, fun _ => 1, ?_, ?_⟩
    · intro E hE
      rw [Finset.mem_singleton.mp hE, hd]
    · rw [component_ofDiagram, if_pos hd, Finset.sum_singleton, map_one, one_smul]
  · refine ⟨∅, fun _ => 0, ?_, ?_⟩
    · intro E hE
      exact absurd hE (Finset.notMem_empty E)
    · rw [component_ofDiagram, if_neg hd, Finset.sum_empty]

/-- The unit is rational. -/
theorem isRational_one : IsRational R (1 : CompletedChordAlgebra R ι) := by
  rw [← ofDiagram_one]
  exact isRational_ofDiagram R 1

/-- A rational multiple of a rational element is rational. -/
theorem isRational_smul (q : ℚ) {x : CompletedChordAlgebra R ι} (hx : IsRational R x) :
    IsRational R (algebraMap ℚ R q • x) := by
  intro d
  obtain ⟨s, c, hs, hc⟩ := hx d
  refine ⟨s, fun D => q * c D, hs, ?_⟩
  rw [map_smul, hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [smul_smul, ← map_mul]

/-- Half a chord is rational, although its coefficient is not an integer. -/
theorem isRational_halfChord : IsRational ℚ (halfChord ℚ (0 : Fin 2) 1) :=
  isRational_smul ℚ 2⁻¹ (isRational_ofDiagram ℚ _)

/-- Over the rational numbers every element of the completed algebra is rational: each of its
terms is a combination of diagrams. -/
theorem isRational_rat (x : CompletedChordAlgebra ℚ ι) : IsRational ℚ x := by
  intro d
  have hmem : GradedCompletion.component (ChordAlgebra.degreePart ℚ ι) d x ∈
      Submodule.span ℚ (ChordAlgebra.of ℚ ι '' {D | D.degree = d}) :=
    GradedCompletion.component_mem (𝒜 := ChordAlgebra.degreePart ℚ ι) d x
  rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
  obtain ⟨l, hl, hx⟩ := hmem
  refine ⟨l.support, fun D => l D, fun D hD => hl hD, ?_⟩
  rw [← hx, Finsupp.linearCombination_apply, Finsupp.sum]
  rfl

/-- The scalar `i` is not rational over the complex numbers. -/
theorem not_isRational_I :
    ¬ IsRational ℂ (algebraMap ℂ (CompletedChordAlgebra ℂ (Fin 1)) Complex.I) := by
  intro h
  obtain ⟨s, c, hs, hc⟩ := h 0
  rw [GradedCompletion.component_algebraMap, if_pos rfl] at hc
  have h1 := congrArg (ChordAlgebra.augmentation ℂ (Fin 1)) hc
  rw [AlgHom.commutes, map_sum] at h1
  simp only [map_smul, ChordAlgebra.augmentation_of, smul_eq_mul, mul_one,
    Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [← map_sum] at h1
  have h2 := congrArg Complex.im h1
  rw [Complex.I_im] at h2
  have h3 : ((algebraMap ℚ ℂ) (∑ D ∈ s, c D)).im = 0 := by
    rw [show (algebraMap ℚ ℂ) (∑ D ∈ s, c D) = ((∑ D ∈ s, c D : ℚ) : ℂ) from rfl]
    exact Complex.ratCast_im _
  rw [h3] at h2
  exact one_ne_zero h2

/-- The chord on two strands multiplied by `i` is not rational over the complex numbers: a
non-rational element whose only term has degree one. -/
theorem not_isRational_I_smul_chord :
    ¬ IsRational ℂ (Complex.I • ofDiagram ℂ (chord (0 : Fin 2) 1)) := by
  intro h
  obtain ⟨s, c, hs, hc⟩ := h 1
  rw [map_smul, component_ofDiagram, if_pos (degree_chord _ _).symm] at hc
  have h1 := congrArg (ChordAlgebra.augmentation ℂ (Fin 2)) hc
  rw [map_smul, ChordAlgebra.augmentation_of, map_sum] at h1
  simp only [map_smul, ChordAlgebra.augmentation_of, smul_eq_mul, mul_one] at h1
  rw [← map_sum] at h1
  have h2 := congrArg Complex.im h1
  rw [Complex.I_im] at h2
  have h3 : ((algebraMap ℚ ℂ) (∑ D ∈ s, c D)).im = 0 := by
    rw [show (algebraMap ℚ ℂ) (∑ D ∈ s, c D) = ((∑ D ∈ s, c D : ℚ) : ℂ) from rfl]
    exact Complex.ratCast_im _
  rw [h3] at h2
  exact one_ne_zero h2

/-- The elements `R_ij = exp(u_ij / 2)` are rational over every coefficient ring. -/
theorem isRational_rMatrix_val (i j : ι) : IsRational R (rMatrix R i j).val :=
  isRational_rMatrix i j

/-- Rational combinations of the classes of the diagrams with `d` chords are closed under
addition. -/
theorem exists_rat_sum_add {d : ℕ} {z w : ChordAlgebra R ι}
    (hz : ∃ (s : Finset (Diagram ι)) (c : Diagram ι → ℚ), (∀ D ∈ s, D.degree = d) ∧
      z = ∑ D ∈ s, algebraMap ℚ R (c D) • ChordAlgebra.of R ι D)
    (hw : ∃ (s : Finset (Diagram ι)) (c : Diagram ι → ℚ), (∀ D ∈ s, D.degree = d) ∧
      w = ∑ D ∈ s, algebraMap ℚ R (c D) • ChordAlgebra.of R ι D) :
    ∃ (s : Finset (Diagram ι)) (c : Diagram ι → ℚ), (∀ D ∈ s, D.degree = d) ∧
      z + w = ∑ D ∈ s, algebraMap ℚ R (c D) • ChordAlgebra.of R ι D := by
  classical
  obtain ⟨s, c, hs, rfl⟩ := hz
  obtain ⟨t, c', ht, rfl⟩ := hw
  refine ⟨s ∪ t, fun D => (if D ∈ s then c D else 0) + (if D ∈ t then c' D else 0), ?_, ?_⟩
  · intro D hD
    rcases Finset.mem_union.mp hD with h | h
    · exact hs D h
    · exact ht D h
  · simp only [map_add, add_smul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_left ?_ ?_
      · intro D hD
        rw [if_neg (Finset.mem_sdiff.mp hD).2, map_zero, zero_smul]
      · intro D hD
        rw [if_pos hD]
    · refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_right ?_ ?_
      · intro D hD
        rw [if_neg (Finset.mem_sdiff.mp hD).2, map_zero, zero_smul]
      · intro D hD
        rw [if_pos hD]

/-- The sum of two rational elements is rational. -/
theorem isRational_add {x y : CompletedChordAlgebra R ι} (hx : IsRational R x)
    (hy : IsRational R y) : IsRational R (x + y) := by
  intro d
  rw [map_add]
  exact exists_rat_sum_add R (hx d) (hy d)

/-- The product of two rational elements is rational: the product of two diagrams is a
diagram, and the numbers of chords add up. -/
theorem isRational_mul {x y : CompletedChordAlgebra R ι} (hx : IsRational R x)
    (hy : IsRational R y) : IsRational R (x * y) := by
  classical
  intro d
  rw [GradedCompletion.component_mul]
  refine Finset.sum_induction _ (fun z => ∃ (s : Finset (Diagram ι)) (c : Diagram ι → ℚ),
    (∀ D ∈ s, D.degree = d) ∧ z = ∑ D ∈ s, algebraMap ℚ R (c D) • ChordAlgebra.of R ι D)
    (fun _ _ => exists_rat_sum_add R) ⟨∅, fun _ => 0, by simp, by simp⟩ ?_
  intro p hp
  obtain ⟨s, c, hs, hc⟩ := hx p.1
  obtain ⟨t, c', ht, hc'⟩ := hy p.2
  rw [hc, hc', Finset.sum_mul_sum]
  refine Finset.sum_induction _ (fun z => ∃ (s : Finset (Diagram ι)) (c : Diagram ι → ℚ),
    (∀ D ∈ s, D.degree = d) ∧ z = ∑ D ∈ s, algebraMap ℚ R (c D) • ChordAlgebra.of R ι D)
    (fun _ _ => exists_rat_sum_add R) ⟨∅, fun _ => 0, by simp, by simp⟩ ?_
  intro D hD
  refine Finset.sum_induction _ (fun z => ∃ (s : Finset (Diagram ι)) (c : Diagram ι → ℚ),
    (∀ D ∈ s, D.degree = d) ∧ z = ∑ D ∈ s, algebraMap ℚ R (c D) • ChordAlgebra.of R ι D)
    (fun _ _ => exists_rat_sum_add R) ⟨∅, fun _ => 0, by simp, by simp⟩ ?_
  intro E hE
  refine ⟨{D * E}, fun _ => c D * c' E, ?_, ?_⟩
  · intro F hF
    rw [Finset.mem_singleton.mp hF, Diagram.degree_mul, hs D hD, ht E hE]
    exact Finset.mem_antidiagonal.mp hp
  · rw [Finset.sum_singleton, smul_mul_smul_comm, ← map_mul, ← map_mul]

/-- There is an associator with complex coefficients all of whose terms are rational
combinations of diagrams. -/
theorem exists_isAssociator_and_isRational :
    ∃ Φ : CompletedChordAlgebra ℂ (Fin 3), IsAssociator ℂ Φ ∧ IsRational ℂ Φ := by
  obtain ⟨Φ, hrat, hΦ⟩ := exists_rational_associator_of_isAssociator isAssociator_evalChords_kz
  exact ⟨Φ, hΦ, hrat⟩

end IsRational

end StrandChord
