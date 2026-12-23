import Canon.Lemmas.KZAssociator.Values
import Canon.Lemmas.Links3.KZ.BraidIntegral
import Canon.Lemmas.StrandChord.Horizontal
import Canon.Lemmas.StrandChord.KZValues
import Canon.Lemmas.StrandChord.PermuteChord
import Canon.Lemmas.StrandChord.PullComp
import Canon.Published3.KZ.BraidWord

/-!
# Tests of the Kontsevich integral of a braid word
-/

namespace Published3

open StrandChord CompletedChordAlgebra GradedCompletion SemidirectProduct Braid

/-- Value. On two strands the integral of the generator is `exp (u / 2)`, for the chord `u` that
joins the strands. -/
theorem generatorIntegral_two : generatorIntegral (0 : Fin (2 - 1)) = rMatrix ℂ 0 1 := by
  refine Units.ext (GradedCompletion.ext fun d => ?_)
  change component _ d (braidIntegral (KZ.halfTurn 0)) = _
  rw [component_apply, braidIntegral, PowerSeries.coeff_mk, BraidIntegral.sum_pairings_two_strands
    BraidIntegral.pullbackCoeff_halfTurn, rMatrix_val_eq_expS (c := 1) (s := 2⁻¹) (mul_one _),
    KZAssociator.component_expS, ChordAlgebra.coe_chordPart, one_smul, pairingDiagram,
    List.ofFn_const, List.reverse_replicate, List.prod_replicate, map_pow, Complex.ofReal_one,
    mul_one, div_eq_inv_mul]

/-- Value. On three strands the resting strand takes part: the term of degree one of the integral of
the first generator is `u₀₁ / 2 - log 2 / (2πi) * (u₀₂ - u₁₂)`. -/
theorem component_one_generatorIntegral :
    component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 (generatorIntegral (0 : Fin (3 - 1))).val =
      (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) -
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Real.log 2) •
          (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 2) -
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2)) := by
  change component _ 1 (braidIntegral (KZ.halfTurn 0)) = _
  rw [component_apply, braidIntegral, PowerSeries.coeff_mk, BraidIntegral.sum_pairings_one_halfTurn]
  simp [pairingDiagram]

/-- Property. The permutation of the value of a generator is the transposition of its strands. -/
theorem generatorMonodromy_right {n : ℕ} (i : Fin (n - 1)) :
    (generatorMonodromy i).right = BraidGroup.adjSwap n i := by
  simp [generatorMonodromy]

/-- Property. The diagrams of the value of a generator are numbered by the upper ends of the
strands. -/
theorem generatorMonodromy_left {n : ℕ} (i : Fin (n - 1)) :
    (generatorMonodromy i).left.val =
      permute ℂ (BraidGroup.adjSwap n i) (generatorIntegral i).val := by
  simp [generatorMonodromy]
  rfl

/-- Value. On three strands, in the value of the first generator the resting strand takes part with
the opposite sign, because the strands are numbered by their upper ends. -/
theorem component_one_generatorMonodromy :
    component (ChordAlgebra.degreePart ℂ (Fin 3)) 1
      (generatorMonodromy (0 : Fin (3 - 1))).left.val =
      (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) +
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Real.log 2) •
          (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 2) -
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2)) := by
  rw [generatorMonodromy_left, permute, component_pull, component_one_generatorIntegral, map_sub,
    map_smul, map_smul, map_sub, ChordAlgebra.pull_symm_of_chord ℂ _ (by decide),
    ChordAlgebra.pull_symm_of_chord ℂ _ (by decide), ChordAlgebra.pull_symm_of_chord ℂ _
      (by decide),
    show BraidGroup.adjSwap 3 0 0 = 1 by decide, show BraidGroup.adjSwap 3 0 1 = 0 by decide,
    show BraidGroup.adjSwap 3 0 2 = 2 by decide, Diagram.chord_comm (by decide : (1 : Fin 3) ≠ 0)]
  module

/-- Value. The empty word has the integral `1`. -/
theorem braidWordIntegral_nil {n : ℕ} : braidWordIntegral ([] : List (Fin (n - 1) × Bool)) = 1 := by
  simp [braidWordIntegral, ← FreeGroup.one_eq_mk]

/-- Property. A letter and its inverse cancel. -/
theorem braidWordIntegral_cancel {n : ℕ} (i : Fin (n - 1)) :
    braidWordIntegral [(i, true), (i, false)] = 1 := by
  simp [braidWordIntegral]

/-- Property. The permutation of the value of a word is the permutation of the braid. -/
theorem right_lift_generatorMonodromy {n : ℕ} (w : FreeGroup (Fin (n - 1))) :
    (FreeGroup.lift generatorMonodromy w).right = BraidGroup.toPerm n (BraidGroup.mk n w) := by
  have h : rightHom.comp (FreeGroup.lift (generatorMonodromy (n := n))) =
      (BraidGroup.toPerm n).comp (BraidGroup.mk n) := FreeGroup.ext_hom _ _ fun i => by
    change (FreeGroup.lift generatorMonodromy (FreeGroup.of i)).right = _
    rw [FreeGroup.lift_apply_of, generatorMonodromy_right]
    exact (BraidGroup.lift_σ _ (BraidGroup.adjSwap_comm n) (BraidGroup.adjSwap_braid n) i).symm
  exact DFunLike.congr_fun h w

/-- Property. The integral of a product of words is the product of their integrals, that of the
lower word with its strands renumbered by the permutation of the upper one. -/
theorem braidWordIntegral_append {n : ℕ} (v w : List (Fin (n - 1) × Bool)) :
    braidWordIntegral (v ++ w) = braidWordIntegral v *
      permute ℂ (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk v))) (braidWordIntegral w) := by
  rw [braidWordIntegral, ← FreeGroup.mul_mk, map_mul, ← right_lift_generatorMonodromy]
  rfl

/-- Value. On three strands the term of degree one of the integral of a full turn of the first two
strands is their chord: the resting strand is not entangled with them. -/
theorem component_one_braidWordIntegral :
    component (ChordAlgebra.degreePart ℂ (Fin 3)) 1
        (braidWordIntegral (n := 3) [(0, true), (0, true)]) =
      ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) := by
  have h1 : braidWordIntegral (n := 3) [(0, true)] =
      (generatorMonodromy (0 : Fin (3 - 1))).left.val := by
    simp [braidWordIntegral]
  have hs : BraidGroup.toPerm 3 (BraidGroup.mk 3 (FreeGroup.mk [((0 : Fin (3 - 1)), true)])) =
      BraidGroup.adjSwap 3 0 := by
    rw [← right_lift_generatorMonodromy, ← generatorMonodromy_right]
    simp
  have h0 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 0
      (generatorMonodromy (0 : Fin (3 - 1))).left.val = 1 := by
    rw [generatorMonodromy_left, permute, component_pull]
    change ChordAlgebra.pull ℂ _ (component _ 0 (braidIntegral (KZ.halfTurn 0))) = _
    rw [component_apply, braidIntegral, PowerSeries.coeff_mk]
    simp [KZ.iteratedIntegral, pairingDiagram]
  rw [show ([(0, true), (0, true)] : List (Fin (3 - 1) × Bool)) =
    [(0, true)] ++ [(0, true)] from rfl,
    braidWordIntegral_append, h1, hs, KZAssociator.component_one_mul_of_one h0
      (by rw [permute, component_pull, h0, map_one]), permute, component_pull,
    component_one_generatorMonodromy, map_add, map_smul, map_smul, map_sub,
    ChordAlgebra.pull_symm_of_chord ℂ _ (by decide), ChordAlgebra.pull_symm_of_chord ℂ _
      (by decide),
    ChordAlgebra.pull_symm_of_chord ℂ _ (by decide), show BraidGroup.adjSwap 3 0 0 = 1 by decide,
    show BraidGroup.adjSwap 3 0 1 = 0 by decide, show BraidGroup.adjSwap 3 0 2 = 2 by decide,
    Diagram.chord_comm (by decide : (1 : Fin 3) ≠ 0)]
  module

end Published3
