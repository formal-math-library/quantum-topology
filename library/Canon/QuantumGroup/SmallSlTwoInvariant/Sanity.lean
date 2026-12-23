/-
Tests for the SO(3) invariant from the small quantum group of sl₂.
-/
import Canon.QuantumGroup.SmallSlTwoInvariant
import Canon.Hennings.BottomTangle.Sanity
import Canon.Lemmas.Hennings.CounitValue
import Canon.QuantumGroup.SmallSlTwo.Sanity
import Canon.QuantumGroup.SmallSlTwoInvariant.Witnesses.Eleven
import Canon.QuantumGroup.SmallSlTwoInvariant.Witnesses.HopfLink
import Canon.WRT.SO3Pair.Sanity

/-!
# Tests for `QuantumGroup.SmallSlTwo.IsWRTValue`

* The 3-sphere has the value `1`, by the empty presentation and by the unknot with framing `±1`;
  no manifold has a value for `ℓ = 1`, and none that is not closed, connected and of dimension 3.
* The unknot with framing `p` gives `tr_q^ω(r^(-p))` divided by the normalising number of the
  sign of `p`; adding an unlinked unknot with framing `±1` changes nothing.
* For every odd `ℓ > 1` the normalising numbers are not `0`, and the 3-sphere has the value `1`
  by the Hopf link with framings `0`, whose linking matrix is off the diagonal: there
  `(tr_q^ω ⊗ tr_q^ω)(J_T) = tr_q^ω(r⁻¹) tr_q^ω(r)`.
* For `ℓ = 3` every presented manifold has exactly the value `1`.
* For `ℓ = 5`: `S¹ × S²` has a non-zero value, the lens space `-L(4, 1)` the value `-ζ²`, the
  framings `3` and `-3` different values, and the values on the unknot are those of the library's
  SO(3) invariant from the Kauffman bracket at `A = -ζ²`.
* For `ℓ = 5` and `ζ = 3` in `𝔽₁₁`: the formula gives `1` on the Hopf link with framings `0`, a
  presentation of the 3-sphere with crossings, and `-ζ² = 2` on the unknot with framing `4`.
-/

namespace QuantumGroup.SmallSlTwo.WRTSanity

open scoped Manifold ContDiff

open Diagram.Sliced BottomWord Metric

attribute [local instance] isSmallRoot

section General

variable (ζ : ℂˣ) (ℓ : ℕ) [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- The quantum trace in `ω` at an integer power of the ribbon element. -/
theorem omegaTrace_zpowInverse (m : ℤ) :
    omegaTrace ζ ℓ (Hennings.zpowInverse (ribbonElement ζ ℓ) m) =
      ∑ i ∈ Finset.range ((ℓ - 1) / 2),
        ((ζ : ℂ) ^ (2 * i * (i + 1))) ^ m * balancedInt ζ (2 * (i : ℤ) + 1) ^ 2 := by
  refine omegaTrace_of_scalar ζ ℓ fun i hi => ?_
  cases m with
  | ofNat a =>
    simp [Hennings.zpowInverse, map_pow, simpleRep_ribbonElement ζ ℓ i hi, smul_pow]
  | negSucc a =>
    simp [Hennings.zpowInverse, map_pow, simpleRep_inverse_ribbonElement ζ ℓ i hi, smul_pow,
      zpow_negSucc, inv_pow]

/-- Non-example. For `ℓ = 1`, outside the domain of the source, where `ω = 0`, no manifold has a
value. -/
theorem not_isWRTValue_of_order_one (h1 : ℓ = 1) (τ : ℂ) :
    omegaTrace ζ ℓ (ribbonElement ζ ℓ) = 0 ∧ ¬ IsWRTValue ζ ℓ M o τ := by
  refine ⟨?_, fun h => absurd h.1 (by omega)⟩
  rw [omegaTrace_ribbonElement]
  subst h1
  simp

/-- A value lives on a closed connected 3-manifold. -/
theorem compact_connected_of_isWRTValue {τ : ℂ} (h : IsWRTValue ζ ℓ M o τ) :
    CompactSpace M ∧ ConnectedSpace M ∧ Module.finrank ℝ E = 3 := by
  obtain ⟨-, -, -, _, _, _, ⟨-, _, -, hs⟩, -⟩ := h
  exact ⟨hs.compactSpace, hs.connectedSpace, hs.finrank_eq⟩

/-- Non-example. A manifold that is not compact has no value. -/
theorem not_isWRTValue_of_noncompact [NoncompactSpace M] (τ : ℂ) : ¬ IsWRTValue ζ ℓ M o τ :=
  fun h =>
    have := (compact_connected_of_isWRTValue ζ ℓ h).1
    not_compactSpace_iff.2 ‹NoncompactSpace M› this

variable (hℓ : 1 < ℓ) (hp : omegaTrace ζ ℓ (ribbonElement ζ ℓ) ≠ 0)
  (hm : omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) ≠ 0)

include hℓ hp hm

/-- The 3-sphere has the value `1`. -/
theorem isWRTValue_sphere_one :
    IsWRTValue ζ ℓ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 :=
  ⟨hℓ, hp, hm, 0, [], ![], Hennings.BottomTangleSanity.isPresentation_nil _,
    Hennings.BottomTangleSanity.surgeryValue_nil _ _ _ _⟩

/-- The unknot with framing `1` or `-1` gives the 3-sphere the same value `1`. -/
theorem surgeryValue_unknot_sign (ε : ℤˣ) :
    wrtSurgeryValue ζ ℓ (trivial 1)
        (fun _ : Fin 1 => (ε : ℤ)) = 1 ∧
      (Hennings.IsPresentation (trivial 1) (fun _ : Fin 1 => (ε : ℤ)) M o →
        IsWRTValue ζ ℓ M o 1) := by
  have h : wrtSurgeryValue ζ ℓ (trivial 1)
      (fun _ : Fin 1 => (ε : ℤ)) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact Hennings.BottomTangleSanity.surgeryValue_trivial_one_one _ _ hm.isUnit
    · exact Hennings.BottomTangleSanity.surgeryValue_trivial_one_neg_one _ _ hp.isUnit
  exact ⟨h, fun hN => ⟨hℓ, hp, hm, 1, _, _, hN, h⟩⟩

/-- The manifold of the unknot with framing `p`: the sum `tr_q^ω(r^(-p))` divided by the sum for
the sign of `p`; adding an unknot with framing `±1` gives the same value. -/
theorem isWRTValue_unknot (p : ℤ) (hN : Hennings.IsPresentation (trivial 1) (fun _ : Fin 1 => p) M o) :
    IsWRTValue ζ ℓ M o
        ((∑ i ∈ Finset.range ((ℓ - 1) / 2),
          ((ζ : ℂ) ^ (2 * i * (i + 1))) ^ (-p) * balancedInt ζ (2 * (i : ℤ) + 1) ^ 2) /
          if 0 < p then omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ))
          else if p < 0 then omegaTrace ζ ℓ (ribbonElement ζ ℓ) else 1) ∧
      ∀ ε : ℤˣ, wrtSurgeryValue ζ ℓ
          (trivial 2) ![p, (ε : ℤ)] =
        wrtSurgeryValue ζ ℓ (trivial 1) (fun _ : Fin 1 => p) := by
  refine ⟨⟨hℓ, hp, hm, 1, _, _, hN, ?_⟩, fun ε => ?_⟩
  · rw [wrtSurgeryValue, Hennings.BottomTangleSanity.surgeryValue_trivial_one,
      omegaTrace_zpowInverse]
    rcases lt_trichotomy p 0 with h | h | h
    · simp [h, h.not_gt, div_eq_inv_mul]
    · simp [h]
    · simp [h, h.not_gt, div_eq_inv_mul]
  · simp only [wrtSurgeryValue]
    rw [Hennings.BottomTangleSanity.surgeryValue_trivial_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Hennings.surgeryValue ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) (omegaTrace ζ ℓ) (trivial 1)
        (fun _ : Fin 1 => (ε : ℤ)) = 1 from
      (surgeryValue_unknot_sign ζ ℓ hℓ hp hm (M := M) (o := o) ε).1, mul_one]

end General

section Sphere

variable (ζ : ℂˣ) (ℓ : ℕ) [hodd : Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)]

/-- For every odd `ℓ > 1` both normalising numbers are non-zero. -/
theorem normalisers_ne_zero (hℓ : 1 < ℓ) :
    omegaTrace ζ ℓ (ribbonElement ζ ℓ) ≠ 0 ∧
      omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) ≠ 0 := by
  obtain ⟨r, hr⟩ := hodd.out
  have : NeZero ℓ := ⟨by omega⟩
  exact omegaTrace_ribbonElement_pm_ne_zero (by omega) two_ne_zero

/-- Value with crossings and a linking matrix off the diagonal, for every odd `ℓ > 1`: the Hopf
link with framings `0` presents the 3-sphere, the two quantum traces of its universal invariant
give `tr_q^ω(r⁻¹) tr_q^ω(r)`, so the value is `1`, that of the empty presentation; with `1` in the
place of the R-matrix they would give `tr_q^ω(1)²`. -/
theorem isWRTValue_hopfLink (hℓ : 1 < ℓ) :
    Hennings.IsPresentation claspNeg (fun _ : Fin 2 => (0 : ℤ))
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
      wrtSurgeryValue ζ ℓ claspNeg (fun _ : Fin 2 => (0 : ℤ)) = 1 ∧
      IsWRTValue ζ ℓ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
        (wrtSurgeryValue ζ ℓ claspNeg (fun _ : Fin 2 => (0 : ℤ))) := by
  obtain ⟨hp, hm⟩ := normalisers_ne_zero ζ ℓ hℓ
  obtain ⟨hP, -⟩ := Hennings.BottomTangleSanity.isPresentation_claspNeg_toric ℂ
  refine ⟨hP, ?_, hℓ, hp, hm, 2, _, _, hP, rfl⟩
  have e : bottomLinkingMatrix claspNeg 2 = !![0, 1; 1, 0] := by decide
  have hM : ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).posInertia = 1 ∧
      ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).negInertia = 1 := by
    refine Matrix.posInertia_negInertia_of_card_two_of_det_neg ?_ (by simp) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp [Matrix.det_fin_two]
  rw [wrtSurgeryValue, Hennings.BottomTangleSanity.surgeryValue_zero, e, hM.1, hM.2, pow_one,
    pow_one, Hopf.universalInvariant_claspNeg_eq_clasp _ _ (ribbonElement ζ ℓ),
    Hopf.universalInvariant_clasp, Hopf.piTensorForm_pairTensor]
  obtain ⟨r, hr⟩ := hodd.out
  rw [apply_omegaTrace_claspElement_inverse ζ ℓ (by omega) two_ne_zero, Ring.inverse_eq_inv']
  field_simp

omit hodd in
/-- At `ℓ = 5` the Hopf link tells the R-matrix from `1`: its value is `1`, and with `1` in the
place of the R-matrix it would be `tr_q^ω(1)² / (tr_q^ω(r⁻¹) tr_q^ω(r))`, which is not `1`. -/
theorem wrtSurgeryValue_hopfLink_five [Fact (Odd (5 : ℕ))]
    [hζ : Fact (IsPrimitiveRoot (ζ : ℂ) 5)] :
    wrtSurgeryValue ζ 5 claspNeg (fun _ : Fin 2 => (0 : ℤ)) = 1 ∧
      omegaTrace ζ 5 1 ^ 2 ≠ omegaTrace ζ 5 (Ring.inverse (ribbonElement ζ 5)) *
        omegaTrace ζ 5 (ribbonElement ζ 5) := by
  refine ⟨(isWRTValue_hopfLink ζ 5 (by norm_num)).2.1, ?_⟩
  have hp : IsPrimitiveRoot (ζ : ℂ) 5 := hζ.out
  rw [omegaTrace_one, omegaTrace_ribbonElement, omegaTrace_inverse_ribbonElement,
    show ((5 : ℕ) - 1) / 2 = 2 from rfl]
  have h4 : ((ζ : ℂ) ^ 4)⁻¹ = (ζ : ℂ) :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hp.pow_eq_one])
  norm_num [Finset.sum_range_succ, show balancedInt ζ (1 : ℤ) = 1 by simp [balancedInt], h4]
  intro h
  have hz : ((1 : ℂ) - ζ) * (1 - (ζ : ℂ) ^ 4) * balancedInt ζ 3 ^ 2 = 0 := by
    linear_combination h + (balancedInt ζ 3 ^ 2 + balancedInt ζ 3 ^ 4) * hp.pow_eq_one
  rcases mul_eq_zero.1 hz with h0 | h0
  · rcases mul_eq_zero.1 h0 with h1 | h1
    · exact hp.ne_one (by norm_num) (sub_eq_zero.1 h1).symm
    · exact hp.pow_ne_one_of_pos_of_lt (show (4 : ℕ) ≠ 0 by norm_num) (by norm_num)
        (sub_eq_zero.1 h1).symm
  · exact balancedInt_ne_zero ζ 5 (m := 3) (by norm_num) (by norm_num)
      (pow_eq_zero_iff two_ne_zero |>.1 h0)

/-- The empty presentation and the Hopf link give the 3-sphere the same value, for every odd
`ℓ > 1`. -/
theorem isWRTValue_sphere (hℓ : 1 < ℓ) :
    IsWRTValue ζ ℓ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 ∧
      wrtSurgeryValue ζ ℓ [] (![] : Fin 0 → ℤ) =
        wrtSurgeryValue ζ ℓ claspNeg (fun _ : Fin 2 => (0 : ℤ)) := by
  obtain ⟨hp, hm⟩ := normalisers_ne_zero ζ ℓ hℓ
  refine ⟨isWRTValue_sphere_one ζ ℓ hℓ hp hm, ?_⟩
  rw [(isWRTValue_hopfLink ζ ℓ hℓ).2.1, wrtSurgeryValue,
    Hennings.BottomTangleSanity.surgeryValue_nil]

end Sphere

section Three

variable (ζ : ℂˣ) [Fact (Odd (3 : ℕ))] [Fact (IsPrimitiveRoot (ζ : ℂ) 3)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- For `ℓ = 3`, where `ω = V_0`, every presented manifold has exactly the value `1`. -/
theorem isWRTValue_three_iff (τ : ℂ) :
    IsWRTValue ζ 3 M o τ ↔
      (∃ (n : ℕ) (w : List (List Diagram.Elementary)) (f : Fin n → ℤ),
        Hennings.IsPresentation w f M o) ∧ τ = 1 := by
  have he : omegaTrace ζ 3 = Coalgebra.counit := LinearMap.ext fun x => omegaTrace_eq_counit x
  have hv := isRibbonElement ζ 3
  have hi : Coalgebra.counit (R := ℂ) (Ring.inverse (ribbonElement ζ 3)) = 1 := by
    have h := congrArg (Coalgebra.counit (R := ℂ))
      (Ring.inverse_mul_cancel _ hv.isUnit_ribbon)
    rwa [Bialgebra.counit_mul, hv.counit_eq, mul_one, Bialgebra.counit_one] at h
  constructor
  · rintro ⟨-, -, -, n, w, f, ⟨h0, K, hK, hs⟩, rfl⟩
    refine ⟨⟨n, w, f, h0, K, hK, hs⟩, ?_⟩
    rw [wrtSurgeryValue, he, Hennings.surgeryValue_counit hv hK.1]
  · rintro ⟨⟨n, w, f, h0, K, hK, hs⟩, rfl⟩
    refine ⟨by norm_num, ?_, ?_, n, w, f, ⟨h0, K, hK, hs⟩, ?_⟩
    · rw [he, hv.counit_eq]; exact one_ne_zero
    · rw [he, hi]; exact one_ne_zero
    · rw [wrtSurgeryValue, he, Hennings.surgeryValue_counit hv hK.1]

/-- At `ℓ = 3` the 3-sphere has the value `1` and no other. -/
theorem isWRTValue_sphere_three (τ : ℂ) :
    IsWRTValue ζ 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) τ ↔
      τ = 1 := by
  rw [isWRTValue_three_iff]
  exact ⟨And.right, fun h =>
    ⟨⟨0, [], ![], Hennings.BottomTangleSanity.isPresentation_nil _⟩, h⟩⟩

end Three

section Five

variable (ζ : ℂˣ) [Fact (Odd (5 : ℕ))] [hζ : Fact (IsPrimitiveRoot (ζ : ℂ) 5)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- The cyclotomic relation, the square of `[3]` and the trace at a power of `r`, for `ℓ = 5`. -/
theorem values_five :
    (ζ : ℂ) ^ 4 + (ζ : ℂ) ^ 3 + (ζ : ℂ) ^ 2 + ζ + 1 = 0 ∧
      balancedInt ζ 3 ^ 2 = 2 + (ζ : ℂ) ^ 2 + (ζ : ℂ) ^ 3 ∧
      ∀ m : ℤ, omegaTrace ζ 5 (Hennings.zpowInverse (ribbonElement ζ 5) m) =
        1 + ((ζ : ℂ) ^ 4) ^ m * (2 + (ζ : ℂ) ^ 2 + (ζ : ℂ) ^ 3) := by
  have hp : IsPrimitiveRoot (ζ : ℂ) 5 := hζ.out
  have hΦ : (ζ : ℂ) ^ 4 + (ζ : ℂ) ^ 3 + (ζ : ℂ) ^ 2 + ζ + 1 = 0 := by
    have h := hp.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at h
    linear_combination h
  have h3 : balancedInt ζ 3 ^ 2 = 2 + (ζ : ℂ) ^ 2 + (ζ : ℂ) ^ 3 := by
    have hi : ((ζ : ℂ) ^ 2)⁻¹ = (ζ : ℂ) ^ 3 :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_add, hp.pow_eq_one])
    rw [(QuantumGroup.SmallSlTwo.Sanity.balancedInt_two_three ζ).2, hi]
    linear_combination hΦ + ((ζ : ℂ) + 2) * hp.pow_eq_one
  refine ⟨hΦ, h3, fun m => ?_⟩
  rw [omegaTrace_zpowInverse, show ((5 : ℕ) - 1) / 2 = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h1 : balancedInt ζ 1 = 1 := by simp [balancedInt]
  norm_num [h3, h1]

/-- The normalising numbers for `ℓ = 5`: `ζ⁴ - ζ³` and `ζ - ζ²`, both non-zero. -/
theorem normalisers_five :
    omegaTrace ζ 5 (ribbonElement ζ 5) = (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 3 ∧
      omegaTrace ζ 5 (Ring.inverse (ribbonElement ζ 5)) = (ζ : ℂ) - (ζ : ℂ) ^ 2 ∧
      omegaTrace ζ 5 (ribbonElement ζ 5) ≠ 0 ∧
      omegaTrace ζ 5 (Ring.inverse (ribbonElement ζ 5)) ≠ 0 := by
  obtain ⟨hΦ, -, hv⟩ := values_five ζ
  have hp : IsPrimitiveRoot (ζ : ℂ) 5 := hζ.out
  have h4 : ((ζ : ℂ) ^ 4)⁻¹ = (ζ : ℂ) :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hp.pow_eq_one])
  have e1 : omegaTrace ζ 5 (ribbonElement ζ 5) = (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 3 := by
    rw [← Hennings.zpowInverse_one (ribbonElement ζ 5), hv, zpow_one]
    linear_combination ((ζ : ℂ) ^ 2 + (ζ : ℂ)) * hp.pow_eq_one + hΦ
  have e2 : omegaTrace ζ 5 (Ring.inverse (ribbonElement ζ 5)) = (ζ : ℂ) - (ζ : ℂ) ^ 2 := by
    rw [← Hennings.zpowInverse_neg_one (ribbonElement ζ 5), hv, zpow_neg_one, h4]
    linear_combination hΦ
  have hne : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.2 (hp.ne_one (by norm_num)).symm
  refine ⟨e1, e2, ?_, ?_⟩
  · rw [e1, show (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 3 = -((ζ : ℂ) ^ 3) * (1 - ζ) by ring]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ ζ.ne_zero)) hne
  · rw [e2, show (ζ : ℂ) - (ζ : ℂ) ^ 2 = (ζ : ℂ) * (1 - ζ) by ring]
    exact mul_ne_zero ζ.ne_zero hne

/-- Example of the source's kind: for `ℓ = 5` the 3-sphere has the value `1`. -/
theorem isWRTValue_sphere_five :
    IsWRTValue ζ 5 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 :=
  isWRTValue_sphere_one ζ 5 (by norm_num) (normalisers_five ζ).2.2.1 (normalisers_five ζ).2.2.2

/-- The framing `0`, a presentation of `S¹ × S²`: the value is `tr_q^ω(1) = 1 + [3]²`, which is not
`0`, although the first homology is infinite. -/
theorem isWRTValue_zero_five (hN : Hennings.IsPresentation (trivial 1) (fun _ : Fin 1 => (0 : ℤ)) M o) :
    IsWRTValue ζ 5 M o (3 + (ζ : ℂ) ^ 2 + (ζ : ℂ) ^ 3) ∧
      (3 + (ζ : ℂ) ^ 2 + (ζ : ℂ) ^ 3 : ℂ) ≠ 0 := by
  obtain ⟨hΦ, -, hv⟩ := values_five ζ
  refine ⟨⟨by norm_num, (normalisers_five ζ).2.2.1, (normalisers_five ζ).2.2.2, 1, _, _, hN, ?_⟩,
    fun h => ?_⟩
  · rw [wrtSurgeryValue, Hennings.BottomTangleSanity.surgeryValue_trivial_one_zero,
      ← Hennings.zpowInverse_zero (ribbonElement ζ 5), hv, zpow_zero]
    ring
  · refine mul_ne_zero (normalisers_five ζ).2.2.1 (normalisers_five ζ).2.2.2 ?_
    rw [(normalisers_five ζ).1, (normalisers_five ζ).2.1]
    have hp : IsPrimitiveRoot (ζ : ℂ) 5 := hζ.out
    linear_combination (2 - (ζ : ℂ)) * hp.pow_eq_one - hΦ + h

/-- The value of the unknot with framing `p ≠ 0` for `ℓ = 5` in closed form. -/
theorem surgeryValue_unknot_five (p : ℤ) (hp : p ≠ 0) :
    wrtSurgeryValue ζ 5 (trivial 1)
        (fun _ : Fin 1 => p) =
      (1 + (ζ : ℂ) ^ p * (2 + (ζ : ℂ) ^ 2 + (ζ : ℂ) ^ 3)) /
        if 0 < p then (ζ : ℂ) - (ζ : ℂ) ^ 2 else (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 3 := by
  obtain ⟨-, -, hv⟩ := values_five ζ
  have h4 : (ζ : ℂ) ^ 4 = (ζ : ℂ)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by rw [← pow_succ', (hζ.out).pow_eq_one])).symm
  rw [wrtSurgeryValue, Hennings.BottomTangleSanity.surgeryValue_trivial_one, hv]
  rw [show ((ζ : ℂ) ^ 4) ^ (-p) = (ζ : ℂ) ^ p by rw [h4, inv_zpow', neg_neg]]
  obtain ⟨e1, e2, -, -⟩ := normalisers_five ζ
  rcases lt_or_gt_of_ne hp with h | h
  · simp [h, h.not_gt, e1, div_eq_inv_mul]
  · simp [h, h.not_gt, e2, div_eq_inv_mul]

/-- The orientation is seen: the framings `2`, `3` and `-3` give `ζ + ζ⁻¹`, `-(ζ + ζ³)` and
`-(ζ² + ζ⁴)`, the last two being different. -/
theorem isWRTValue_two_three_five :
    (Hennings.IsPresentation (trivial 1) (fun _ : Fin 1 => (2 : ℤ)) M o →
        IsWRTValue ζ 5 M o ((ζ : ℂ) + (ζ : ℂ)⁻¹)) ∧
      (Hennings.IsPresentation (trivial 1) (fun _ : Fin 1 => (3 : ℤ)) M o →
        IsWRTValue ζ 5 M o (-((ζ : ℂ) + (ζ : ℂ) ^ 3))) ∧
      (Hennings.IsPresentation (trivial 1) (fun _ : Fin 1 => (-3 : ℤ)) M o →
        IsWRTValue ζ 5 M o (-((ζ : ℂ) ^ 2 + (ζ : ℂ) ^ 4))) ∧
      -((ζ : ℂ) + (ζ : ℂ) ^ 3) ≠ -((ζ : ℂ) ^ 2 + (ζ : ℂ) ^ 4) := by
  obtain ⟨hΦ, -, -⟩ := values_five ζ
  obtain ⟨e1, e2, n1, n2⟩ := normalisers_five ζ
  rw [e1] at n1
  rw [e2] at n2
  have hp : IsPrimitiveRoot (ζ : ℂ) 5 := hζ.out
  have h5 := hp.pow_eq_one
  have hi : (ζ : ℂ)⁻¹ = (ζ : ℂ) ^ 4 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', h5])
  refine ⟨fun hN => ?_, fun hN => ?_, fun hN => ?_, fun h => ?_⟩
  · refine ⟨by norm_num, by rwa [e1], by rwa [e2], 1, _, _, hN, ?_⟩
    rw [surgeryValue_unknot_five ζ 2 (by norm_num), if_pos (by norm_num), hi, div_eq_iff n2]
    rw [show (ζ : ℂ) ^ (2 : ℤ) = (ζ : ℂ) ^ 2 from zpow_ofNat _ 2]
    linear_combination ((ζ : ℂ) ^ 2 - ζ + 1) * hΦ
  · refine ⟨by norm_num, by rwa [e1], by rwa [e2], 1, _, _, hN, ?_⟩
    rw [surgeryValue_unknot_five ζ 3 (by norm_num), if_pos (by norm_num), div_eq_iff n2]
    rw [show (ζ : ℂ) ^ (3 : ℤ) = (ζ : ℂ) ^ 3 from zpow_ofNat _ 3]
    linear_combination ((ζ : ℂ) ^ 2 - ζ + 1) * hΦ
  · refine ⟨by norm_num, by rwa [e1], by rwa [e2], 1, _, _, hN, ?_⟩
    rw [surgeryValue_unknot_five ζ (-3) (by norm_num), if_neg (by norm_num), div_eq_iff n1,
      show (ζ : ℂ) ^ (-3 : ℤ) = (ζ : ℂ) ^ 2 by
        rw [zpow_neg]
        exact inv_eq_of_mul_eq_one_right (by rw [zpow_ofNat, ← pow_add, h5])]
    linear_combination ((ζ : ℂ) ^ 4 - 2 * (ζ : ℂ) ^ 3 + 2 * (ζ : ℂ) ^ 2 - ζ + 1) * hΦ
  · have h2 : (1 : ℂ) + (ζ : ℂ) ^ 2 ≠ 0 := fun h0 =>
      hp.pow_ne_one_of_pos_of_lt (show (4 : ℕ) ≠ 0 by norm_num) (by norm_num)
        (by linear_combination ((ζ : ℂ) ^ 2 - 1) * h0)
    refine mul_ne_zero n2 h2 ?_
    linear_combination -h

open Manifold3 in
attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere in
/-- Value on a given oriented manifold: `-L(4, 1)` has the value `-ζ²`, which is not `1`. -/
theorem isWRTValue_four_lens :
    IsWRTValue ζ 5 (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup) (-(ζ : ℂ) ^ 2) ∧
      -(ζ : ℂ) ^ 2 ≠ 1 := by
  obtain ⟨hΦ, -, -⟩ := values_five ζ
  obtain ⟨e1, e2, n1, n2⟩ := normalisers_five ζ
  have hp : IsPrimitiveRoot (ζ : ℂ) 5 := hζ.out
  refine ⟨⟨by norm_num, n1, n2, 1, _, _,
    Hennings.BottomTangleSanity.isPresentation_trivial_four_lens.1, ?_⟩, fun h => ?_⟩
  · rw [e2] at n2
    rw [surgeryValue_unknot_five ζ 4 (by norm_num), if_pos (by norm_num), div_eq_iff n2]
    rw [show (ζ : ℂ) ^ (4 : ℤ) = (ζ : ℂ) ^ 4 from zpow_ofNat _ 4]
    linear_combination ((ζ : ℂ) ^ 3 - ζ + 1) * hΦ
  · refine hp.pow_ne_one_of_pos_of_lt (show (4 : ℕ) ≠ 0 by norm_num) (by norm_num) ?_
    linear_combination ((1 : ℂ) - (ζ : ℂ) ^ 2) * h

/-- Link to the library's SO(3) invariant from the Kauffman bracket: at `A = -ζ²`, of order `10`,
the values of the two on the unknot with framing `p ≠ 0` are the same. -/
theorem surgeryValue_eq_so3PairDiagramValue (p : ℤ) (hp : p ≠ 0)
    (o' : WRT.SO3PairSanity.circle.Orientation) :
    orderOf (-(ζ ^ 2) : ℂˣ) = 10 ∧
      wrtSurgeryValue ζ 5 (trivial 1)
          (fun _ : Fin 1 => p) =
        WRT.so3PairDiagramValue 5 (-(ζ ^ 2)) WRT.SO3PairSanity.circle o' (fun _ => p)
          (fun _ => true) := by
  have hpr : IsPrimitiveRoot (ζ : ℂ) 5 := hζ.out
  have h5 := hpr.pow_eq_one
  obtain ⟨hΦ, -, -⟩ := values_five ζ
  refine ⟨?_, ?_⟩
  · have h10 : IsPrimitiveRoot (-(ζ : ℂ) ^ 2) 10 := by
      have h := IsPrimitiveRoot.orderOf (-(ζ : ℂ) ^ 2)
      rwa [show orderOf (-(ζ : ℂ) ^ 2) = 10 from ?_] at h
      refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ?_ fun q hq hd => ?_
      · linear_combination ((ζ : ℂ) ^ 15 + (ζ : ℂ) ^ 10 + (ζ : ℂ) ^ 5 + 1) * h5
      · have hq2 : q = 2 ∨ q = 5 := by
          have := Nat.le_of_dvd (by norm_num) hd
          interval_cases q <;> simp_all (config := { decide := true })
        rcases hq2 with rfl | rfl
        · norm_num
          intro h
          have h2 : (-1 : ℂ) = 1 := by linear_combination h + ((ζ : ℂ) ^ 5 + 1) * h5
          norm_num at h2
        · rw [show (10 : ℕ) / 5 = 2 from rfl]
          intro h
          exact hpr.pow_ne_one_of_pos_of_lt (show (4 : ℕ) ≠ 0 by norm_num) (by norm_num)
            (by linear_combination h)
    rw [← orderOf_units]
    simpa using h10.eq_orderOf.symm
  · rw [surgeryValue_unknot_five ζ p hp,
      WRT.SO3PairSanity.so3PairDiagramValue_circle_of_ne_zero 5 _ o' hp,
      show (5 - 1) / 2 = 2 from rfl, WRT.colouredStabilizer_range_two,
      WRT.colouredStabilizer_range_two]
    have hμ : WRT.twistFactor (-(ζ ^ 2) : ℂˣ) 1 = ζ := Units.ext (by
      simp [WRT.twistFactor]
      linear_combination (ζ : ℂ) * h5)
    have hδ : (-((-(ζ ^ 2) : ℂˣ) : ℂ) ^ 2 - (((-(ζ ^ 2))⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 =
        2 + (ζ : ℂ) ^ 2 + (ζ : ℂ) ^ 3 := by
      have hi : (((-(ζ ^ 2))⁻¹ : ℂˣ) : ℂ) = -(ζ : ℂ) ^ 3 := by
        rw [Units.val_inv_eq_inv_val]
        exact inv_eq_of_mul_eq_one_right (by simp; rw [← pow_add, h5])
      rw [hi, Units.val_neg, Units.val_pow_eq_pow_val]
      linear_combination ((ζ : ℂ) ^ 8 - (ζ : ℂ) ^ 7 + 2 * (ζ : ℂ) ^ 6 - 2 * (ζ : ℂ) ^ 5 + (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 2 + 2 * ζ - 2) * hΦ
    rw [hμ, hδ]
    rcases lt_or_gt_of_ne hp with h | h
    · rw [if_neg h.not_gt, Int.sign_eq_neg_one_of_neg h]
      congr 1
      · push_cast; ring
      · rw [Units.val_zpow_eq_zpow_val, zpow_neg_one,
          inv_eq_of_mul_eq_one_right (show (ζ : ℂ) * (ζ : ℂ) ^ 4 = 1 by rw [← pow_succ', h5])]
        linear_combination (-(ζ : ℂ) ^ 3 + ζ - 1) * hΦ
    · rw [if_pos h, Int.sign_eq_one_of_pos h]
      congr 1
      · push_cast; ring
      · rw [zpow_one]
        linear_combination -hΦ

end Five

section Eleven

open QuantumGroup.SmallSlTwo.Eleven

/-- Value with crossings. For `ζ = 3` in `𝔽₁₁` the Hopf link with framings `0` gives `1`, the value
of the 3-sphere, from `(tr_q^ω ⊗ tr_q^ω)(c) = 6`; the trivial tangle would give
`tr_q^ω(1)² / 6 = 6`. -/
theorem wrtSurgeryValue_clasp_eleven [Fact (Nat.Prime 11)] (ζ : (ZMod 11)ˣ) [Fact (Odd (5 : ℕ))]
    [Fact (IsPrimitiveRoot (ζ : ZMod 11) 5)] (h3 : (ζ : ZMod 11) = 3) :
    wrtSurgeryValue ζ 5 clasp (fun _ : Fin 2 => (0 : ℤ)) = 1 ∧ omegaTrace ζ 5 1 = 6 ∧
      omegaTrace ζ 5 (ribbonElement ζ 5) = 10 ∧
      omegaTrace ζ 5 (Ring.inverse (ribbonElement ζ 5)) = 5 := by
  obtain rfl : ζ = three := Units.ext h3
  obtain ⟨e1, e2, e3, -, -⟩ := Eleven.omegaTrace_values
  refine ⟨?_, e1, e2, e3⟩
  rw [wrtSurgeryValue, Hennings.BottomTangleSanity.surgeryValue_clasp_zero, e2, e3,
    Eleven.omegaTrace_clasp, Ring.inverse_eq_inv',
    inv_eq_of_mul_eq_one_right (rfl : (10 : ZMod 11) * 10 = 1),
    inv_eq_of_mul_eq_one_right (rfl : (5 : ZMod 11) * 9 = 1)]
  rfl

/-- Value that sees the orientation. For `ζ = 3` in `𝔽₁₁` the unknot with framing `4` gives
`-ζ² = 2`, from `tr_q^ω(r⁻⁴) = 10`; the framing `-4` would give `tr_q^ω(r⁴) / 10 = 6`. -/
theorem wrtSurgeryValue_four_eleven [Fact (Nat.Prime 11)] (ζ : (ZMod 11)ˣ) [Fact (Odd (5 : ℕ))]
    [Fact (IsPrimitiveRoot (ζ : ZMod 11) 5)] (h3 : (ζ : ZMod 11) = 3) :
    wrtSurgeryValue ζ 5 (trivial 1) (fun _ : Fin 1 => (4 : ℤ)) = 2 ∧
      omegaTrace ζ 5 (ribbonElement ζ 5) = 10 ∧
      omegaTrace ζ 5 (Ring.inverse (ribbonElement ζ 5)) = 5 ∧
      omegaTrace ζ 5 (ribbonElement ζ 5 ^ 4) = 5 := by
  obtain rfl : ζ = three := Units.ext h3
  obtain ⟨-, e2, e3, e4, e5⟩ := Eleven.omegaTrace_values
  refine ⟨?_, e2, e3, e4⟩
  rw [wrtSurgeryValue, Hennings.BottomTangleSanity.surgeryValue_trivial_one, if_pos (by norm_num),
    if_neg (by norm_num), pow_one, pow_zero, Ring.inverse_one, mul_one, e3,
    show Hennings.zpowInverse (ribbonElement three 5) (-4) =
      Ring.inverse (ribbonElement three 5) ^ 4 from rfl, e5, Ring.inverse_eq_inv',
    inv_eq_of_mul_eq_one_right (rfl : (5 : ZMod 11) * 9 = 1)]
  rfl

end Eleven

end QuantumGroup.SmallSlTwo.WRTSanity
