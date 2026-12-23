import Canon.Lemmas.Links3.KZ.BraidIntegral
import Canon.Lemmas.Links3.KZ.BraidTransport
import Canon.Lemmas.StrandChord.KZValues
import Canon.Published3.KZ.BraidIntegral
import Canon.StrandChord.Completion

/-!
# Tests of the Kontsevich integral of a braid

* the trivial braid and the half turn of two points;
* a path of three points that shows the order of the chords;
* the integral of a product of braids, and its invariance under isotopy.
-/

namespace Published3

open StrandChord CompletedChordAlgebra GradedCompletion

/-- The term of each degree as a sum over pairings. -/
theorem component_braidIntegral {n : ℕ} (c : ℝ → Fin n → ℂ) (m : ℕ) :
    component (ChordAlgebra.degreePart ℂ (Fin n)) m (braidIntegral c) =
      ∑ P : Fin m → {p : Fin n × Fin n // p.1 < p.2},
        KZ.iteratedIntegral m (fun j => KZ.pullbackCoeff n c (P j)) 0 1 •
          ChordAlgebra.of ℂ (Fin n) (pairingDiagram P) := by
  rw [component_apply, braidIntegral, PowerSeries.coeff_mk]

/-- Value. The integral of the trivial braid is `1`. -/
theorem braidIntegral_const {n : ℕ} (v : Fin n → ℂ) : braidIntegral (fun _ => v) = 1 := by
  refine GradedCompletion.ext fun d => ?_
  have h0 : KZ.pullbackCoeff n (fun _ => v) = fun _ _ => 0 := by
    funext p s
    simp [KZ.pullbackCoeff]
  rw [component_braidIntegral, h0]
  rcases d with _ | d
  · rw [component_zero_one]
    simp [KZ.iteratedIntegral, pairingDiagram]
  · rw [component_one]
    simp [KZ.iteratedIntegral]

/-- Value. For the half turn of two points about each other the integral is `exp (u / 2)`, where `u`
is the chord that joins the two strands. -/
theorem braidIntegral_halfTurn :
    braidIntegral (KZ.halfTurn (0 : Fin (2 - 1))) = (rMatrix ℂ 0 1).val := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_braidIntegral, BraidIntegral.sum_pairings_two_strands
    BraidIntegral.pullbackCoeff_halfTurn, rMatrix_val_eq_expS (c := 1) (s := 2⁻¹) (mul_one _),
    KZAssociator.component_expS, ChordAlgebra.coe_chordPart, one_smul, pairingDiagram,
    List.ofFn_const, List.reverse_replicate, List.prod_replicate, map_pow, Complex.ofReal_one,
    mul_one, div_eq_inv_mul]

/-- Value. Let the first of the three points `1`, `0`, `-1` move to the right. In degree two the
logarithm of the integral is a positive multiple of `u₀₁ * u₀₂ - u₀₂ * u₀₁`, where `u₀₁` and `u₀₂`
are the chords from the first strand to the others: the weight of `u₀₂` grows with the time, and a
chord of a later time stands above the earlier ones. -/
theorem exists_braidIntegral_exp :
    ∃ r : ℝ, 0 < r ∧
      component (ChordAlgebra.degreePart ℂ (Fin 3)) 2
          (log (braidIntegral fun t : ℝ => ![Complex.exp t, 0, -1])) =
        (r : ℂ) • (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1 * Diagram.chord 0 2) -
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 2 * Diagram.chord 0 1)) := by
  obtain ⟨r, a, b, hr, h⟩ := BraidIntegral.exists_sum_pairings
  refine ⟨r / 2, half_pos hr, ?_⟩
  have h1 := (h (M := ChordAlgebra ℂ (Fin 3))).1 fun p =>
    ChordAlgebra.of ℂ (Fin 3) (Diagram.chord p.1.1 p.1.2)
  have h2 := (h (M := ChordAlgebra ℂ (Fin 3))).2 fun p q =>
    ChordAlgebra.of ℂ (Fin 3) (Diagram.chord q.1.1 q.1.2 * Diagram.chord p.1.1 p.1.2)
  have e1 : ∀ P : Fin 1 → {p : Fin 3 × Fin 3 // p.1 < p.2},
      pairingDiagram P = Diagram.chord (P 0).1.1 (P 0).1.2 := fun P => by
    simp [pairingDiagram]
  have e2 : ∀ P : Fin 2 → {p : Fin 3 × Fin 3 // p.1 < p.2}, pairingDiagram P =
      Diagram.chord (P 1).1.1 (P 1).1.2 * Diagram.chord (P 0).1.1 (P 0).1.2 := fun P => by
    simp [pairingDiagram]
  have h0 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 0
      (braidIntegral fun t : ℝ => ![Complex.exp t, 0, -1]) = 1 := by
    rw [component_braidIntegral]
    simp [KZ.iteratedIntegral, pairingDiagram]
  rw [BraidIntegral.component_two_log h0, component_braidIntegral, component_braidIntegral]
  simp only [e1, e2]
  rw [h1, h2]
  simp only [map_mul, add_mul, mul_add, smul_mul_smul_comm, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  module

/-- The term of each degree of the integral along a path of configurations is that of the transport
of the Knizhnik–Zamolodchikov form. -/
theorem component_braidIntegral_pathPoints {n : ℕ} {x y : TopCat.configurationSpace (Fin n) ℂ}
    (γ : Path x y) (hγ : KZ.IsPiecewiseSmooth (KZ.pathPoints γ) 0 1) (m : ℕ) :
    component (ChordAlgebra.degreePart ℂ (Fin n)) m (braidIntegral (KZ.pathPoints γ)) =
      (PowerSeries.coeff m (KZ.pathTransport (BraidIntegral.opChord n) γ)).unop := by
  rw [component_braidIntegral, BraidIntegral.unop_coeff_pathTransport γ hγ]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [pairingDiagram, map_list_prod, List.map_reverse, List.map_ofFn]
  rfl

/-- Property. The integral of a product of braids is the product of the integrals, that of the upper
braid on the left. -/
theorem braidIntegral_trans {n : ℕ} {x y z : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (δ : Path y z) (hγ : KZ.IsPiecewiseSmooth (KZ.pathPoints γ) 0 1)
    (hδ : KZ.IsPiecewiseSmooth (KZ.pathPoints δ) 0 1)
    (h : KZ.IsPiecewiseSmooth (KZ.pathPoints (γ.trans δ)) 0 1) :
    braidIntegral (KZ.pathPoints (γ.trans δ)) =
      braidIntegral (KZ.pathPoints δ) * braidIntegral (KZ.pathPoints γ) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_braidIntegral_pathPoints _ h, KZ.pathTransport_trans
    (BraidIntegral.isAlgFlat_opChord n), PowerSeries.coeff_mul, Finset.unop_sum, component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MulOpposite.unop_mul, component_braidIntegral_pathPoints δ hδ,
    component_braidIntegral_pathPoints γ hγ]
  rfl

/-- Property. Isotopic braids, that is homotopic paths of configurations with the same ends, have
the same integral. -/
theorem braidIntegral_eq_of_homotopic {n : ℕ} {x y : TopCat.configurationSpace (Fin n) ℂ}
    {γ δ : Path x y} (hγ : KZ.IsPiecewiseSmooth (KZ.pathPoints γ) 0 1)
    (hδ : KZ.IsPiecewiseSmooth (KZ.pathPoints δ) 0 1) (h : γ.Homotopic δ) :
    braidIntegral (KZ.pathPoints γ) = braidIntegral (KZ.pathPoints δ) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_braidIntegral_pathPoints γ hγ, component_braidIntegral_pathPoints δ hδ,
    KZ.pathTransport_congr (BraidIntegral.isAlgFlat_opChord n) h]

end Published3
