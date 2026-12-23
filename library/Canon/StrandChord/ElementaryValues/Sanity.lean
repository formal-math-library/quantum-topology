/-
Tests for the elements `x⁺`, `x⁻`, `u`, `v` of the completed algebra of chord diagrams.
-/
import Canon.StrandChord.ElementaryValues
import Canon.Lemmas.StrandChord.KZLowDegree
import Canon.Lemmas.StrandChord.Completed

/-!
# Tests for the elements `x⁺_{k,n}`, `x⁻_{k,n}`, `u_{k,n}`, `v_{k,n}`

* The series: the evaluation used here is the one that defines the Knizhnik–Zamolodchikov
  associator on three strands, and on three strands `v` of the last two strands is that
  associator.
* `u` and `v`: they are inverse to each other on both sides, and `u` is also the series with its
  two arguments exchanged, `φ⁻¹(A, B) = φ(B, A)`.
* Low degrees: all four elements begin with `1`; `u` and `v` have no term of degree one, and the
  terms of degree one of `x⁺` and `x⁻` are `Ω_{k,k+1} / 2` and `-Ω_{k,k+1} / 2`; on three strands
  the term of degree two of `v` is `[Ω₁₂, Ω₂₃] / 24`, which is not zero, so this `v` is not `1`.
* The first pair of strands, where no strand is on the left: `u = v = 1`, `x⁺` is the element
  `R = exp(Ω₁₂ / 2)` and `x⁻` is its inverse; in particular on two strands.
-/

namespace StrandChord

namespace ElementaryValuesSanity

open Diagram LinesAlgebra CompletedChordAlgebra KZAssociator

/-! ### The series -/

/-- The value of the Knizhnik–Zamolodchikov series at two elements of degree one is the ratio
of the two normalised solutions of the Knizhnik–Zamolodchikov equation for these elements. -/
theorem evalPair_phi {n : ℕ} (a b : ChordAlgebra.degreePart ℂ (Fin n) 1) :
    evalPair a b KZ.phi = kzPhi a b :=
  map_lift_phi a b _

/-- Link: the evaluation at multiples of the chords `u₁₂` and `u₂₃` on three strands, which
defines the Knizhnik–Zamolodchikov associator, is the evaluation used here. -/
theorem evalChords_eq (c : ℂ) :
    evalChords ℂ c =
      evalPair (ChordAlgebra.chordPart ℂ c (0 : Fin 3) 1) (ChordAlgebra.chordPart ℂ c 1 2) :=
  rfl

/-- On three strands the sum of the chords from the strands on the left of the second strand to
it is the chord `Ω₁₂`. -/
theorem leftChords_one :
    leftChords ((1 : Fin 2).castSucc) ((1 : Fin 2).castSucc) = scaledChord (0 : Fin 3) 1 := by
  show ∑ i ∈ Finset.univ.filter (· < (1 : Fin 3)), scaledChord i (1 : Fin 3) = _
  rw [show (Finset.univ.filter (· < (1 : Fin 3))) = {0} by decide, Finset.sum_singleton]

/-- Link: on three strands the element `v` of the last two strands is the
Knizhnik–Zamolodchikov associator `Φ_KZ = φ(Ω₁₂ / (2 π i), Ω₂₃ / (2 π i))`. -/
theorem vElement_eq_kzAssociator : vElement (1 : Fin 2) = kzAssociator := by
  unfold vElement
  rw [leftChords_one]
  rfl

/-! ### `u` and `v` -/

section General

variable {m : ℕ} (k : Fin m)

/-- `v` as the ratio of the normalised solutions at its two arguments. -/
theorem vElement_eq_kzPhi :
    vElement k = kzPhi (leftChords k.castSucc k.castSucc) (scaledChord k.castSucc k.succ) :=
  evalPair_phi _ _

/-- `v` is invertible. -/
theorem isUnit_vElement : IsUnit (vElement k) :=
  GradedCompletion.isUnit_of_component_zero_eq_one _
    (by rw [vElement_eq_kzPhi, component_zero_kzPhi])

/-- `u` is the inverse of `v` on both sides: the inverse taken in the definition is a true
inverse. -/
theorem vElement_mul_uElement : vElement k * uElement k = 1 ∧ uElement k * vElement k = 1 :=
  ⟨Ring.mul_inverse_cancel _ (isUnit_vElement k), Ring.inverse_mul_cancel _ (isUnit_vElement k)⟩

/-- `u` is the Knizhnik–Zamolodchikov series with its two arguments exchanged:
`φ⁻¹(A, B) = φ(B, A)`. -/
theorem uElement_eq_evalPair :
    uElement k =
      evalPair (scaledChord k.castSucc k.succ) (leftChords k.castSucc k.castSucc) KZ.phi := by
  rw [evalPair_phi, uElement, vElement_eq_kzPhi, inverse_kzPhi]

/-! ### Low degrees -/

/-- `v` begins with `1` and has no term of degree one. -/
theorem component_low_vElement :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0 (vElement k) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1 (vElement k) = 0 := by
  rw [vElement_eq_kzPhi]
  exact ⟨component_zero_kzPhi _ _, component_one_kzPhi _ _⟩

/-- `u` begins with `1` and has no term of degree one. -/
theorem component_low_uElement :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0 (uElement k) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1 (uElement k) = 0 := by
  rw [uElement_eq_evalPair, evalPair_phi]
  exact ⟨component_zero_kzPhi _ _, component_one_kzPhi _ _⟩

/-- `x⁺` begins with `1 + Ω_{k,k+1} / 2`. -/
theorem component_low_xPlus :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0 (xPlus k) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1 (xPlus k) =
        (2⁻¹ : ℂ) • omega ℂ k.castSucc k.succ := by
  have hu := component_low_uElement k
  have hR0 := component_zero_rMatrix ℂ k.castSucc k.succ
  have hw0 := component_zero_kzPhi (leftChords k.castSucc k.succ) (scaledChord k.castSucc k.succ)
  have hw1 := component_one_kzPhi (leftChords k.castSucc k.succ) (scaledChord k.castSucc k.succ)
  have huR0 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0
      (uElement k * (rMatrix ℂ k.castSucc k.succ).val) = 1 := by
    rw [GradedCompletion.component_zero_mul, hu.1, hR0, mul_one]
  unfold xPlus
  rw [evalPair_phi]
  refine ⟨by rw [GradedCompletion.component_zero_mul, huR0, hw0, mul_one], ?_⟩
  rw [component_one_mul_of_one huR0 hw0, component_one_mul_of_one hu.1 hR0, hu.2, hw1, zero_add,
    add_zero]
  show GradedCompletion.component _ 1 (GradedCompletion.exp (halfChord ℂ k.castSucc k.succ)) = _
  rw [GradedCompletion.component_one_exp, component_halfChord, if_pos rfl]
  simp [omega]

/-- `x⁻` begins with `1 - Ω_{k,k+1} / 2`. -/
theorem component_low_xMinus :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0 (xMinus k) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1 (xMinus k) =
        -((2⁻¹ : ℂ) • omega ℂ k.castSucc k.succ) := by
  have hu := component_low_uElement k
  have hR0 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0
      (rMatrix ℂ k.castSucc k.succ)⁻¹.val = 1 := GradedCompletion.component_zero_exp _
  have hw0 := component_zero_kzPhi (leftChords k.castSucc k.succ) (scaledChord k.castSucc k.succ)
  have hw1 := component_one_kzPhi (leftChords k.castSucc k.succ) (scaledChord k.castSucc k.succ)
  have huR0 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0
      (uElement k * (rMatrix ℂ k.castSucc k.succ)⁻¹.val) = 1 := by
    rw [GradedCompletion.component_zero_mul, hu.1, hR0, mul_one]
  unfold xMinus
  rw [evalPair_phi]
  refine ⟨by rw [GradedCompletion.component_zero_mul, huR0, hw0, mul_one], ?_⟩
  rw [component_one_mul_of_one huR0 hw0, component_one_mul_of_one hu.1 hR0, hu.2, hw1, zero_add,
    add_zero]
  show GradedCompletion.component _ 1 (GradedCompletion.exp (-halfChord ℂ k.castSucc k.succ)) = _
  rw [GradedCompletion.component_one_exp, map_neg, component_halfChord, if_pos rfl]
  simp [omega]

end General

/-- On three strands the term of degree two of `v` of the last two strands is
`[Ω₁₂, Ω₂₃] / 24`, the first term after `1` of the Knizhnik–Zamolodchikov associator. -/
theorem component_two_vElement :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 (vElement (1 : Fin 2)) =
      (24⁻¹ : ℂ) • (omega ℂ (0 : Fin 3) 1 * omega ℂ (1 : Fin 3) 2 -
        omega ℂ (1 : Fin 3) 2 * omega ℂ (0 : Fin 3) 1) := by
  rw [vElement_eq_kzPhi, leftChords_one]
  exact (component_two_kzPhi_smul _ _ _ _ _).trans
    (congrArg (· • _) neg_pi_sq_div_six_mul_inv_sq)

/-- This `v` is not `1`, and so neither is `u`: the chords `Ω₁₂` and `Ω₂₃` do not commute. -/
theorem vElement_ne_one : vElement (1 : Fin 2) ≠ 1 ∧ uElement (1 : Fin 2) ≠ 1 := by
  have hv : vElement (1 : Fin 2) ≠ 1 := by
    intro h
    have h2 := component_two_vElement
    rw [h, GradedCompletion.component_one, if_neg (by norm_num)] at h2
    have h3 := congrArg (fun y => (24 : ℂ) • y) h2
    simp only [smul_zero, smul_smul] at h3
    norm_num at h3
    exact ChordAlgebra.of_chord_commutator_ne_zero ℂ two_ne_zero h3.symm
  refine ⟨hv, fun h => hv ?_⟩
  have h1 := (vElement_mul_uElement (1 : Fin 2)).1
  rwa [h, mul_one] at h1

/-- On three strands the sum of the chords from the strands on the left of the second strand to
the third strand is the chord `Ω₁₃`. -/
theorem leftChords_one_succ :
    leftChords ((1 : Fin 2).castSucc) ((1 : Fin 2).succ) = scaledChord (0 : Fin 3) 2 := by
  show ∑ i ∈ Finset.univ.filter (· < (1 : Fin 3)), scaledChord i (2 : Fin 3) = _
  rw [show (Finset.univ.filter (· < (1 : Fin 3))) = {0} by decide, Finset.sum_singleton]

/-- On three strands the terms of degree two of `x⁺` and of `x⁻` of the last two strands are
both `Ω₂₃² / 8 - [Ω₁₂, Ω₂₃] / 12`: the square comes from the exponential, and the two series
contribute `-[Ω₁₂, Ω₂₃] / 24` and `[Ω₁₃, Ω₂₃] / 24`, which are equal by the four-term relation. -/
theorem component_two_xPlus :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 (xPlus (1 : Fin 2)) =
        (8⁻¹ : ℂ) • (omega ℂ (1 : Fin 3) 2 * omega ℂ (1 : Fin 3) 2) -
          (12⁻¹ : ℂ) • (omega ℂ (0 : Fin 3) 1 * omega ℂ (1 : Fin 3) 2 -
            omega ℂ (1 : Fin 3) 2 * omega ℂ (0 : Fin 3) 1) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 (xMinus (1 : Fin 2)) =
        (8⁻¹ : ℂ) • (omega ℂ (1 : Fin 3) 2 * omega ℂ (1 : Fin 3) 2) -
          (12⁻¹ : ℂ) • (omega ℂ (0 : Fin 3) 1 * omega ℂ (1 : Fin 3) 2 -
            omega ℂ (1 : Fin 3) 2 * omega ℂ (0 : Fin 3) 1) := by
  have hu := component_low_uElement (1 : Fin 2)
  have hu2 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2
      (uElement (1 : Fin 2)) = (24⁻¹ : ℂ) • (omega ℂ (1 : Fin 3) 2 * omega ℂ (0 : Fin 3) 1 -
        omega ℂ (0 : Fin 3) 1 * omega ℂ (1 : Fin 3) 2) := by
    rw [uElement_eq_evalPair, evalPair_phi, leftChords_one]
    exact (component_two_kzPhi_smul _ _ _ _ _).trans
      (congrArg (· • _) neg_pi_sq_div_six_mul_inv_sq)
  have hw0 := component_zero_kzPhi (leftChords (1 : Fin 2).castSucc (1 : Fin 2).succ)
    (scaledChord (1 : Fin 2).castSucc (1 : Fin 2).succ)
  have hw1 := component_one_kzPhi (leftChords (1 : Fin 2).castSucc (1 : Fin 2).succ)
    (scaledChord (1 : Fin 2).castSucc (1 : Fin 2).succ)
  have hw2 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2
      (kzPhi (leftChords (1 : Fin 2).castSucc (1 : Fin 2).succ)
        (scaledChord (1 : Fin 2).castSucc (1 : Fin 2).succ)) =
      (24⁻¹ : ℂ) • -(omega ℂ (0 : Fin 3) 1 * omega ℂ (1 : Fin 3) 2 -
        omega ℂ (1 : Fin 3) 2 * omega ℂ (0 : Fin 3) 1) := by
    rw [leftChords_one_succ]
    exact ((component_two_kzPhi_smul _ _ _ _ _).trans
      (congrArg (· • _) neg_pi_sq_div_six_mul_inv_sq)).trans
      (congrArg ((24⁻¹ : ℂ) • ·) (ChordAlgebra.of_chord_commutator_add ℂ))
  have h8 : algebraMap ℚ ℂ 8⁻¹ = (8⁻¹ : ℂ) := by simp
  constructor
  · unfold xPlus
    rw [evalPair_phi, component_two_mul_mul hu.1 hu.2 (component_zero_rMatrix ℂ _ _) hw0 hw1,
      hu2, hw2, component_two_rMatrix, h8]
    show _ + (8⁻¹ : ℂ) • (omega ℂ (1 : Fin 3) 2 * omega ℂ (1 : Fin 3) 2) + _ = _
    module
  · unfold xMinus
    rw [evalPair_phi, component_two_mul_mul hu.1 hu.2
      (show GradedCompletion.component _ 0
        (rMatrix ℂ (1 : Fin 2).castSucc (1 : Fin 2).succ)⁻¹.val = 1 from
        GradedCompletion.component_zero_exp _) hw0 hw1, hu2, hw2]
    have hR2 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2
        (rMatrix ℂ (1 : Fin 2).castSucc (1 : Fin 2).succ)⁻¹.val =
        (8⁻¹ : ℂ) • (omega ℂ (1 : Fin 3) 2 * omega ℂ (1 : Fin 3) 2) := by
      show GradedCompletion.component _ 2
        (GradedCompletion.exp (-halfChord ℂ (1 : Fin 3) 2)) = _
      rw [GradedCompletion.component_two_exp (by rw [map_neg, component_zero_halfChord,
        neg_zero]), map_neg, map_neg, component_halfChord, component_halfChord,
        if_neg (by decide), if_pos rfl, neg_zero, zero_add, neg_mul_neg, smul_mul_smul_comm,
        smul_smul]
      congr 1
      simp
      norm_num
    rw [hR2]
    module

/-- On three strands `v` times `u` of the last two strands is `1`. -/
theorem vElement_mul_uElement_three : vElement (1 : Fin 2) * uElement (1 : Fin 2) = 1 :=
  (vElement_mul_uElement 1).1

/-! ### The first pair of strands -/

section First

variable {m : ℕ}

/-- No strand is on the left of the first strand: the sum of the chords from there is zero. -/
theorem leftChords_zero (j : Fin (m + 2)) : leftChords (0 : Fin (m + 2)) j = 0 :=
  Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.mp hi).2 (Fin.not_lt_zero i)

/-- For the first pair of strands `v` and `u` are `1`: the series `φ(0, B)` is `1`. -/
theorem vElement_zero : vElement (0 : Fin (m + 1)) = 1 ∧ uElement (0 : Fin (m + 1)) = 1 := by
  have h : vElement (0 : Fin (m + 1)) = 1 := by
    rw [vElement_eq_kzPhi]
    apply kzPhi_of_commute
    rw [show (0 : Fin (m + 1)).castSucc = 0 from rfl, leftChords_zero]
    simp
  refine ⟨h, ?_⟩
  rw [uElement, h, Ring.inverse_one]

/-- For the first pair of strands `x⁺` is the element `R = exp(Ω₁₂ / 2)` and `x⁻` is its
inverse. -/
theorem xPlus_zero :
    xPlus (0 : Fin (m + 1)) = (rMatrix ℂ (0 : Fin (m + 2)) 1).val ∧
      xMinus (0 : Fin (m + 1)) = (rMatrix ℂ (0 : Fin (m + 2)) 1)⁻¹.val := by
  have hw : evalPair (leftChords (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ)
      (scaledChord (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ) KZ.phi = 1 := by
    rw [evalPair_phi]
    apply kzPhi_of_commute
    rw [show (0 : Fin (m + 1)).castSucc = 0 from rfl, leftChords_zero]
    simp
  constructor
  · unfold xPlus
    rw [hw, vElement_zero.2, one_mul, mul_one]
    rfl
  · unfold xMinus
    rw [hw, vElement_zero.2, one_mul, mul_one]
    rfl

end First

/-- On two strands: `x⁺ = R` and `x⁻ = R⁻¹`, so that `x⁺ x⁻ = 1`. -/
theorem xPlus_two :
    xPlus (0 : Fin 1) = (rMatrix ℂ (0 : Fin 2) 1).val ∧
      xMinus (0 : Fin 1) = (rMatrix ℂ (0 : Fin 2) 1)⁻¹.val ∧
      xPlus (0 : Fin 1) * xMinus (0 : Fin 1) = 1 := by
  have h := xPlus_zero (m := 0)
  refine ⟨h.1, h.2, ?_⟩
  rw [h.1, h.2, Units.mul_inv]

end ElementaryValuesSanity

end StrandChord
