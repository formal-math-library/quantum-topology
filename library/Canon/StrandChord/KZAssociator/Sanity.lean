import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.KZAssociator.DegreeThree
import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.StrandChord.LieWeight.Completed
import Canon.Lie.KZAssociator
import Canon.StrandChord.KZAssociator

/-!
# Tests for the Knizhnik–Zamolodchikov associator in the algebra of chord diagrams

The substitution of chords for the two noncommuting variables on the variables, on a product and
on the Knizhnik–Zamolodchikov series; the terms of degree zero, one, two and three of `Φ_KZ`,
which are `1`, `0`, `[a, b] / 24` and `-ζ(3) / (2 π i) ^ 3 [a + b, [a, b]]` for the chords
`a = u₁₂` and `b = u₂₃`; `Φ_KZ` is not the unit; deleting any strand of `Φ_KZ` gives the unit,
and the exchange of the first and the last strand inverts it.  The term of degree three is also
written with commutators.  `Φ_KZ` is the ratio of the two normalised solutions of the
Knizhnik–Zamolodchikov equation at the two scaled chords; the exchange of the first and the last
strand exchanges its two arguments, gives the opposite term of degree two and does not fix
`Φ_KZ`; the pentagon and the hexagon relations hold for `Φ_KZ`.  Its weight for a Lie algebra is the
Knizhnik–Zamolodchikov associator of the Lie algebra.
-/

namespace StrandChord

open CompletedChordAlgebra Diagram
open scoped TensorProduct

section EvalChords

/-- Substituting chords for the two variables: the first variable goes to the multiple of the
chord joining the first two strands, the second variable to that of the chord joining the last
two strands. -/
theorem evalChords_gen (c : ℂ) :
    evalChords ℂ c (KZ.gen 0) = c • ofDiagram ℂ (chord (0 : Fin 3) 1) ∧
      evalChords ℂ c (KZ.gen 1) = c • ofDiagram ℂ (chord (1 : Fin 3) 2) := by
  constructor
  · apply GradedCompletion.ext
    intro d
    unfold evalChords KZ.gen
    rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous, map_smul,
      component_ofDiagram, degree_chord]
    split_ifs
    · rw [FreeAlgebra.lift_ι_apply]
      rfl
    · rw [map_zero, smul_zero]
  · apply GradedCompletion.ext
    intro d
    unfold evalChords KZ.gen
    rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous, map_smul,
      component_ofDiagram, degree_chord]
    split_ifs
    · rw [FreeAlgebra.lift_ι_apply]
      rfl
    · rw [map_zero, smul_zero]

/-- The substitution is an algebra map: the product `A * B` of the two variables goes to the
product of the two multiples of chords, the chord joining the first two strands on top. -/
theorem evalChords_gen_mul_gen (c : ℂ) :
    evalChords ℂ c (KZ.gen 0 * KZ.gen 1) =
      (c * c) • ofDiagram ℂ (chord (0 : Fin 3) 1 * chord 1 2) := by
  rw [map_mul, (evalChords_gen c).1, (evalChords_gen c).2, smul_mul_smul_comm, ofDiagram_mul]

/-- The value of the Knizhnik–Zamolodchikov series at the multiples `c u₁₂` and `c u₂₃` of the two
chords is the ratio of the two normalised solutions of the Knizhnik–Zamolodchikov equation with
these two elements as coefficients, formed in the completed algebra of chord diagrams. -/
theorem evalChords_phi (c : ℂ) :
    evalChords ℂ c KZ.phi =
      KZAssociator.kzPhi (ChordAlgebra.chordPart ℂ c (0 : Fin 3) 1)
        (ChordAlgebra.chordPart ℂ c 1 2) := by
  unfold evalChords
  exact KZAssociator.map_lift_phi (ChordAlgebra.chordPart ℂ c (0 : Fin 3) 1)
    (ChordAlgebra.chordPart ℂ c 1 2) _

end EvalChords

section KZAssociator

/-- The Knizhnik–Zamolodchikov associator begins with the unit. -/
theorem component_zero_kzAssociator :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 0 kzAssociator = 1 := by
  unfold kzAssociator
  rw [evalChords_phi, KZAssociator.component_zero_kzPhi]

/-- The Knizhnik–Zamolodchikov associator has no term of degree one. -/
theorem component_one_kzAssociator :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 kzAssociator = 0 := by
  unfold kzAssociator
  rw [evalChords_phi, KZAssociator.component_one_kzPhi]

/-- The term of degree two of the Knizhnik–Zamolodchikov associator is `[u₁₂, u₂₃] / 24`: the
coefficient `-ζ(2)` of the commutator in the series `KZ.phi` is divided by `(2 π i) ^ 2`. -/
theorem component_two_kzAssociator :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 kzAssociator =
      (24⁻¹ : ℂ) •
        (ChordAlgebra.of ℂ (Fin 3) (chord 0 1) * ChordAlgebra.of ℂ (Fin 3) (chord 1 2) -
          ChordAlgebra.of ℂ (Fin 3) (chord 1 2) * ChordAlgebra.of ℂ (Fin 3) (chord 0 1)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold kzAssociator
  rw [evalChords_phi, KZAssociator.component_two_kzPhi, ChordAlgebra.coe_chordPart,
    ChordAlgebra.coe_chordPart, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul]
  congr 1
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

/-- The term of degree three of the Knizhnik–Zamolodchikov associator is
`-ζ(3) / (2 π i) ^ 3 [a + b, [a, b]]` for the chords `a = u₁₂` and `b = u₂₃`.  This term tells
the associator from its complex conjugate `φ(-u₁₂ / (2 π i), -u₂₃ / (2 π i))`, whose terms of
odd degree have the opposite sign. -/
theorem component_three_kzAssociator :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 3 kzAssociator =
      (-riemannZeta 3 / (2 * (Real.pi : ℂ) * Complex.I) ^ 3) •
        ⁅ChordAlgebra.of ℂ (Fin 3) (chord 0 1) + ChordAlgebra.of ℂ (Fin 3) (chord 1 2),
          ⁅ChordAlgebra.of ℂ (Fin 3) (chord 0 1), ChordAlgebra.of ℂ (Fin 3) (chord 1 2)⁆⁆ := by
  rw [Ring.lie_def, Ring.lie_def]
  unfold kzAssociator
  rw [evalChords_phi, KZAssociator.component_three_kzPhi, ChordAlgebra.coe_chordPart,
    ChordAlgebra.coe_chordPart, KZAssociator.li3_one]
  rw [show -riemannZeta 3 / (2 * (Real.pi : ℂ) * Complex.I) ^ 3 =
    -riemannZeta 3 * (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ 3 by rw [div_eq_mul_inv, inv_pow]]
  generalize (2 * (Real.pi : ℂ) * Complex.I)⁻¹ = c
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  module

/-- The Knizhnik–Zamolodchikov associator is not the unit: its term of degree two does not
vanish, because the chords `u₁₂` and `u₂₃` do not commute. -/
theorem kzAssociator_ne_one : kzAssociator ≠ 1 := by
  intro h
  have h2 := component_two_kzAssociator
  rw [h, GradedCompletion.component_one, if_neg (by norm_num)] at h2
  have h3 := (smul_eq_zero.mp h2.symm).resolve_left (by norm_num)
  have h4 := congrArg (ChordAlgebra.braidFunctional ℂ) h3
  rw [map_sub, ← map_mul, ← map_mul, ChordAlgebra.braidFunctional_of,
    ChordAlgebra.braidFunctional_of,
    show braidWeight (chord (0 : Fin 3) 1 * chord 1 2) = 1 by decide,
    show braidWeight (chord (1 : Fin 3) 2 * chord 0 1) = 0 by decide, map_zero] at h4
  norm_num at h4

/-- Deleting any one of the three strands sends the Knizhnik–Zamolodchikov associator to the
unit, and its image under the exchange of the first and the last strand is its inverse. -/
theorem delete_kzAssociator_and_mul_permute :
    (∀ i : Fin 3, delete ℂ i kzAssociator = 1) ∧
      kzAssociator * permute ℂ (Equiv.swap 0 2) kzAssociator = 1 ∧
      permute ℂ (Equiv.swap 0 2) kzAssociator * kzAssociator = 1 := by
  have h : IsAssociator ℂ kzAssociator := by
    unfold kzAssociator
    rw [evalChords_phi]
    exact isAssociator_kzPhi_chordPart_of (by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [Complex.I_ne_zero])
  refine ⟨fun i => ?_, h.mul_permute, h.permute_mul⟩
  fin_cases i
  · exact h.delete_zero
  · exact h.delete_one
  · exact h.delete_two

/-- The Knizhnik–Zamolodchikov associator is the ratio of the two normalised solutions of the
Knizhnik–Zamolodchikov equation whose coefficients are the chords `u₁₂ / (2 π i)` and
`u₂₃ / (2 π i)`, formed in the completed algebra of chord diagrams on three strands. -/
theorem kzAssociator_eq_kzPhi :
    kzAssociator =
      KZAssociator.kzPhi (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
        (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) :=
  evalChords_phi _

/-- The exchange of the first and the last strand exchanges the two arguments of the
Knizhnik–Zamolodchikov associator: `Φ_KZ^{321} = φ(u₂₃ / (2 π i), u₁₂ / (2 π i))`. -/
theorem permute_swap_kzAssociator :
    permute ℂ (Equiv.swap 0 2) kzAssociator =
      KZAssociator.kzPhi (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (1 : Fin 3) 2)
        (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 0 1) := by
  rw [kzAssociator_eq_kzPhi, permute_swap_zero_two_kzPhi_chordPart]

/-- The term of degree two of `Φ_KZ^{321}`, the inverse of the Knizhnik–Zamolodchikov
associator, is `[u₂₃, u₁₂] / 24`, the opposite of the term of degree two of `Φ_KZ`. -/
theorem component_two_permute_swap_kzAssociator :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2
        (permute ℂ (Equiv.swap 0 2) kzAssociator) =
      (24⁻¹ : ℂ) •
        (ChordAlgebra.of ℂ (Fin 3) (chord 1 2) * ChordAlgebra.of ℂ (Fin 3) (chord 0 1) -
          ChordAlgebra.of ℂ (Fin 3) (chord 0 1) * ChordAlgebra.of ℂ (Fin 3) (chord 1 2)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [permute_swap_kzAssociator, KZAssociator.component_two_kzPhi, ChordAlgebra.coe_chordPart,
    ChordAlgebra.coe_chordPart, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul]
  congr 1
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

/-- The Knizhnik–Zamolodchikov associator is not its own inverse: the exchange of the first and
the last strand, which inverts it, does not fix it. -/
theorem permute_swap_kzAssociator_ne : permute ℂ (Equiv.swap 0 2) kzAssociator ≠ kzAssociator := by
  intro h
  have h2 := component_two_permute_swap_kzAssociator
  rw [h, component_two_kzAssociator] at h2
  have h3 := congrArg (ChordAlgebra.braidFunctional ℂ)
    (smul_right_injective _ (by norm_num : (24⁻¹ : ℂ) ≠ 0) h2)
  rw [map_sub, map_sub, ← map_mul, ← map_mul, ChordAlgebra.braidFunctional_of,
    ChordAlgebra.braidFunctional_of,
    show braidWeight (chord (0 : Fin 3) 1 * chord 1 2) = 1 by decide,
    show braidWeight (chord (1 : Fin 3) 2 * chord 0 1) = 0 by decide] at h3
  norm_num at h3

/-- The Knizhnik–Zamolodchikov associator satisfies the pentagon relation
`(id ⊗ Φ) * Δ₂ Φ * (Φ ⊗ id) = Δ₃ Φ * Δ₁ Φ` on four strands. -/
theorem pentagon_kzAssociator :
    addStrand ℂ 0 kzAssociator * double ℂ 1 kzAssociator * addStrand ℂ 3 kzAssociator =
      double ℂ 2 kzAssociator * double ℂ 0 kzAssociator := by
  rw [kzAssociator_eq_kzPhi]
  exact pentagon_kzPhi_chordPart _

/-- The Knizhnik–Zamolodchikov associator satisfies the hexagon relation
`Φ^{231} * Δ₂ R * Φ = R₁₃ * Φ^{213} * R₁₂` with `R = exp(u / 2)`. -/
theorem hexagon_kzAssociator :
    permute ℂ (finRotate 3) kzAssociator * double ℂ 1 (rMatrix ℂ (0 : Fin 2) 1).val *
        kzAssociator =
      (rMatrix ℂ (0 : Fin 3) 2).val * permute ℂ (Equiv.swap 0 1) kzAssociator *
        (rMatrix ℂ (0 : Fin 3) 1).val := by
  rw [kzAssociator_eq_kzPhi]
  exact (isAssociator_kzPhi_chordPart_of (by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [Complex.I_ne_zero])).hexagon

/-- Link. The weight of the Knizhnik–Zamolodchikov associator for a family `b` of vectors of a Lie
algebra, such as an orthonormal basis, is the Knizhnik–Zamolodchikov associator of the Lie algebra
with the tensor `∑ b_a ⊗ b_a`. -/
theorem lieWeightSeries_kzAssociator {g : Type*} [LieRing g] [LieAlgebra ℂ g] {n : ℕ}
    {b : Fin n → g} (hb : Raw.IsInvariantFamily ℂ fun a => UniversalEnvelopingAlgebra.ι ℂ (b a)) :
    lieWeightSeries ℂ hb kzAssociator = LieAlgebra.kzAssociator g (∑ a, b a ⊗ₜ[ℂ] b a) := by
  ext d
  rw [coeff_lieWeightSeries, LieAlgebra.kzAssociator, Associator.coeff_eval, kzAssociator,
    evalChords, GradedCompletion.component_map]
  refine AlgHom.congr_fun (FreeAlgebra.hom_ext (f := (ChordAlgebra.lieWeight ℂ hb).comp
    (FreeAlgebra.lift ℂ _)) (funext fun v => ?_)) _
  have key : ∀ {i j : Fin 3}, i ≠ j →
      ChordAlgebra.lieWeight ℂ hb (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord i j)) =
        UniversalEnvelopingAlgebra.legPair ℂ g 3 i j (∑ a, b a ⊗ₜ[ℂ] b a) := by
    intro i j hij
    rw [ChordAlgebra.lieWeight_chord hb hij, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [UniversalEnvelopingAlgebra.legPair_tmul, ← UniversalEnvelopingAlgebra.legAt_fin,
      ← UniversalEnvelopingAlgebra.legAt_fin, UniversalEnvelopingAlgebra.legAt_apply,
      UniversalEnvelopingAlgebra.legAt_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, PiTensorProduct.tprod_mul_tprod]
    refine congrArg _ (funext fun s => ?_)
    simp only [Function.update_apply, Pi.mul_apply, Pi.mulSingle_apply]
    split_ifs with h1 h2 <;> simp_all
  fin_cases v
  · simpa using (key (i := 0) (j := 1) (by decide))
  · simpa using (key (i := 1) (j := 2) (by decide))

end KZAssociator

end StrandChord
