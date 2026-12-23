import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GramMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.RationalPoints
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Specialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Transport
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.WordIndependence
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RMatrix

/-!
# The universal R-matrix of `U_ℏ` over a `ℚ`-algebra

For a Cartan matrix of finite type and scalings that symmetrise it in a `ℚ`-algebra the element
`D Θ⁻¹` of a reduced word of the longest element satisfies `R Θ = D` for every such word and is a
universal R-matrix for the comultiplication of Habiro and Le. Both come from the universal ring of
scalings, where they are tested at rational points: there the element is the exchanged `F R̃` of a
rescaled Cartan datum.

## Main definitions

* `Canon.FormalQuantumGroup.universalRMatrix`: the element `D Θ⁻¹`.

## Main results

* `Canon.FormalQuantumGroup.isUniversalR_universalRMatrix`
* `Canon.FormalQuantumGroup.isUniversalRMatrixFor_universalRMatrix`
* `Canon.FormalQuantumGroup.IsStandardRMatrix.sub_mem`: uniqueness modulo the relations.
* `Canon.FormalQuantumGroup.IsStandardRMatrix.isUniversalRMatrix`: the axioms, for every finite
  type.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]

omit [Fintype I] in
/-- The constant term of the quasi-R-matrix is `1`. -/
theorem constantCoeff_quasiRMatrix (a : I → I → ℤ) (d : I → kˣ) (w : List I) :
    constantCoeff (quasiRMatrix a d w) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, quasiRMatrix, coeff_mk]
  refine (Fintype.sum_eq_single (fun _ ↦ 0)
    fun n hn ↦ absurd (funext fun r ↦ Fin.fin_one_eq_zero (n r)) hn).trans ?_
  simp [quasiRTerm, invFactorial, qFactorial, scalarSeries]

omit [Fintype I] in
theorem isUnit_quasiRMatrix (a : I → I → ℤ) (d : I → kˣ) (w : List I) :
    IsUnit (quasiRMatrix a d w) :=
  isUnit_iff_constantCoeff.2 (by rw [constantCoeff_quasiRMatrix]; exact isUnit_one)

/-- The element `D Θ⁻¹` of a word, the matrix in `D` inverse to the Gram matrix. -/
def universalRMatrix (a : I → I → ℤ) (d : I → kˣ) (w : List I) :
    PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  cartanFactor (gramMatrix a d)⁻¹ * Ring.inverse (quasiRMatrix a d w)

theorem universalRMatrix_mul_quasiRMatrix (a : I → I → ℤ) (d : I → kˣ) (w : List I) :
    universalRMatrix a d w * quasiRMatrix a d w = cartanFactor (gramMatrix a d)⁻¹ := by
  rw [universalRMatrix, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_quasiRMatrix a d w), mul_one]

/-- The R-matrix is determined modulo the relations. -/
theorem IsStandardRMatrix.sub_mem {a : I → I → ℤ} {d : I → kˣ}
    {R R' : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (h : IsStandardRMatrix a d R) (h' : IsStandardRMatrix a d R') :
      R - R' ∈ relationIdeal d a 2 := by
  obtain ⟨D, w, ha, hw⟩ := h.exists_word
  obtain ⟨C, hC, hR⟩ := h.mul_quasiRMatrix
  obtain ⟨C', hC', hR'⟩ := h'.mul_quasiRMatrix
  obtain rfl : C = C' := left_inv_eq_right_inv (mul_eq_one_comm.1 hC) hC'
  obtain ⟨u, hu⟩ := isUnit_quasiRMatrix a d w
  have := TwoSidedIdeal.mul_mem_right _ _ (↑u⁻¹ : PowerSeries (⨂[k] _ : Fin 2, Free I k))
    ((relationIdeal d a 2).sub_mem (hR D w ha hw) (hR' D w ha hw))
  rwa [sub_sub_sub_cancel_right, ← sub_mul, ← hu, mul_assoc, u.mul_inv, mul_one] at this

section Change

variable {k' : Type*} [CommRing k'] [Algebra ℚ k'] {f : k →+* k'} {d : I → kˣ} {d' : I → k'ˣ}
  {D : CartanDatum I}

/-- Changes of coefficients send the universal R-matrix to the universal R-matrix. -/
theorem seriesChange_universalRMatrix (hD : D.IsFiniteType) (hd : ∀ i, f (d i : k) = d' i)
    (w : List I) :
    seriesChange I f 2 (universalRMatrix D.a d w) = universalRMatrix D.a d' w := by
  have hg : gramMatrix D.a d' * (gramMatrix D.a d)⁻¹.map f = 1 := by
    have e : gramMatrix D.a d' = (gramMatrix D.a d).map f := by
      ext i j
      have : f ↑(d i)⁻¹ = ↑(d' i)⁻¹ := by
        rw [show d' i = Units.map (f : k →* k') (d i) from Units.ext (hd i).symm, ← map_inv]
        rfl
      simp [gramMatrix, this]
    rw [e, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix hD d),
      Matrix.map_one _ (map_zero f) (map_one f)]
  refine (isUnit_quasiRMatrix D.a d' w).mul_left_injective ?_
  show _ * _ = _ * _
  rw [universalRMatrix_mul_quasiRMatrix, ← seriesChange_quasiRMatrix hd, ← map_mul,
    universalRMatrix_mul_quasiRMatrix]
  exact seriesChange_cartanFactor fun i j ↦
    (congrFun (congrFun (Matrix.inv_eq_right_inv hg) i) j).symm

end Change

section Rational

variable {D : CartanDatum I} {w : List I}

/-- At the doubled symmetrisers the element is the exchanged `F R̃`. -/
theorem universalRMatrix_doubledScaling (hD : D.IsFiniteType) (w : List I) :
    universalRMatrix D.a (D.doubledScaling k) w = transportedRMatrix k D w := by
  have hg : gramMatrix D.a (D.doubledScaling k) *
      (Matrix.of fun i j ↦ 2 * drinfeldJimboCartan k D i j) = 1 := by
    ext i m
    have h2 : (↑(D.doubledScaling k i)⁻¹ : k) * (2 * (D.d i : k)) = 1 := by
      rw [show (2 * (D.d i : k)) = (D.doubledScaling k i : k) by
        simp [CartanDatum.doubledScaling, map_mul, map_natCast, map_ofNat]]
      exact Units.inv_mul _
    calc ∑ l, gramMatrix D.a (D.doubledScaling k) i l * (2 * drinfeldJimboCartan k D l m)
        = ↑(D.doubledScaling k i)⁻¹ * (2 * ∑ l, (D.a l i : k) * drinfeldJimboCartan k D l m) := by
          simp only [gramMatrix, Matrix.of_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = _ := by
          rw [(drinfeldJimboCartan_apply k D hD i).1 m, Matrix.one_apply]
          rcases eq_or_ne m i with rfl | h
          · rw [if_pos rfl, if_pos rfl, h2]
          · simp [h, h.symm]
  have hC : cartanFactor (gramMatrix D.a (D.doubledScaling k))⁻¹ = legCartan k D (0 : Fin 2) 1 := by
    rw [Matrix.inv_eq_right_inv hg, cartanFactor, legCartan, legExponent]
    congr 1
    simp only [Matrix.of_apply, Finset.smul_sum, smul_smul, ← mul_assoc]
    rw [show algebraMap ℚ k (1 / 2) * 2 = 1 by
      rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]; norm_num]
    simp only [one_mul]
    rfl
  refine (isUnit_quasiRMatrix D.a (D.doubledScaling k) w).mul_left_injective ?_
  show _ * _ = _ * _
  rw [universalRMatrix_mul_quasiRMatrix, transportedRMatrix_mul_quasiRMatrix, hC]

/-- Over a field the exchanged `F R̃` of any two reduced words of the longest element agree modulo
the relations. -/
theorem transportedRMatrix_congr {k : Type*} [Field k] [Algebra ℚ k] (hD : D.IsFiniteType)
    {w w' : List I} (hw : D.IsLongestWord w) (hw' : D.IsLongestWord w') :
    tensorMk D.a (D.doubledScaling k) (transportedRMatrix k D w) =
      tensorMk D.a (D.doubledScaling k) (transportedRMatrix k D w') := by
  have h := (tensorMk_eq_tensorMk_iff).2 (drinfeldJimboRSeries_sub_mem (k := k) hD hw hw')
  simp only [drinfeldJimboRSeries_eq_legCartan, map_mul] at h
  have h' := (isUnit_tensorMk_legCartan (D := D) (0 : Fin 2) 1).mul_left_injective h
  refine tensorMk_placeLegs_congr _ ?_
  rw [map_mul, map_mul, h']

end Rational

section Universal

variable {D : CartanDatum I} {w : List I} {n : ℕ}

/-- A series over the universal ring of scalings lies in the relations if it does at every rational
point. -/
theorem mem_relationIdeal_of_scalingPoint (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    {x : PowerSeries (⨂[D.ScalingRing] _ : Fin n, Free I D.ScalingRing)}
    (hx : ∀ c, seriesChange I (D.scalingPoint c) n x ∈
      relationIdeal ((D.rescale c).doubledScaling ℚ) D.a n) :
    x ∈ relationIdeal D.scalingUnit D.a n := by
  refine mem_relationIdeal_of_points (T := D.Component → ℕ) D.scalingPoint
    (fun p ↦ D.eq_zero_of_scalingPoint) (dt := fun c ↦ (D.rescale c).doubledScaling ℚ)
    D.scalingPoint_scalingUnit (fun c ↦ ?_) hx
  obtain ⟨Λ, size, φ, -, -, -, hind, -, -⟩ :=
    exists_separatingFamily (k := ℚ) (hD.rescale c) (hw.rescale c)
  exact ⟨Λ, size, φ, _, _, span_coeff_pbwLift_sup_eq_top (D.rescale c) _ w (hD.rescale c)
    (hw.rescale c).2, hind⟩

/-- `R Θ' = D` over the universal ring of scalings for every word. -/
theorem universalRMatrix_mul_quasiRMatrix_scalingUnit (hD : D.IsFiniteType)
    (hw : D.IsLongestWord w) {w' : List I} (hw' : D.IsLongestWord w') :
    universalRMatrix D.a D.scalingUnit w * quasiRMatrix D.a D.scalingUnit w' -
        cartanFactor (gramMatrix D.a D.scalingUnit)⁻¹ ∈ relationIdeal D.scalingUnit D.a 2 := by
  refine mem_relationIdeal_of_scalingPoint hD hw fun c ↦ ?_
  have hd := D.scalingPoint_scalingUnit c
  rw [map_sub, ← universalRMatrix_mul_quasiRMatrix D.a D.scalingUnit w', map_mul, map_mul,
    seriesChange_universalRMatrix hD hd, seriesChange_universalRMatrix hD hd,
    seriesChange_quasiRMatrix hd]
  have h₁ := universalRMatrix_doubledScaling (k := ℚ) (hD.rescale c) w
  have h₂ := universalRMatrix_doubledScaling (k := ℚ) (hD.rescale c) w'
  have h := transportedRMatrix_congr (k := ℚ) (hD.rescale c) (hw.rescale c) (hw'.rescale c)
  rw [← h₁, ← h₂] at h
  refine (tensorMk_eq_tensorMk_iff).1 ?_
  rw [map_mul, map_mul]
  exact congrArg (· * _) h

/-- The axioms of a universal R-matrix over the universal ring of scalings. -/
theorem universalRMatrix_scalingUnit_axioms (hD : D.IsFiniteType) (hw : D.IsLongestWord w) :
    (∀ x, HAdic.flip (comul D.scalingUnit x) * universalRMatrix D.a D.scalingUnit w -
        universalRMatrix D.a D.scalingUnit w * comul D.scalingUnit x ∈
          relationIdeal D.scalingUnit D.a 2) ∧
      HAdic.extend (comulFirst (comul D.scalingUnit)) (universalRMatrix D.a D.scalingUnit w) -
          HAdic.leg13 (universalRMatrix D.a D.scalingUnit w) *
            HAdic.leg23 (universalRMatrix D.a D.scalingUnit w) ∈
          relationIdeal D.scalingUnit D.a 3 ∧
      HAdic.extend (comulSecond (comul D.scalingUnit)) (universalRMatrix D.a D.scalingUnit w) -
          HAdic.leg13 (universalRMatrix D.a D.scalingUnit w) *
            HAdic.leg12 (universalRMatrix D.a D.scalingUnit w) ∈
          relationIdeal D.scalingUnit D.a 3 := by
  have hpoint : ∀ c, HAdic.IsUniversalRMatrix
      (relationIdeal ((D.rescale c).doubledScaling ℚ) D.a)
      (comul ((D.rescale c).doubledScaling ℚ))
      (universalRMatrix D.a ((D.rescale c).doubledScaling ℚ) w) := fun c ↦ by
    have h := isUniversalRMatrixFor_transportedRMatrix (k := ℚ) (hD.rescale c)
      (isUniversalRMatrixFor_drinfeldJimboRMatrix (hD.rescale c) (hw.rescale c))
    rw [← universalRMatrix_doubledScaling (k := ℚ) (hD.rescale c) w] at h
    exact (isUniversalRMatrixFor_iff.1 h).2
  refine ⟨fun x ↦ mem_relationIdeal_of_scalingPoint hD hw fun c ↦ ?_,
    mem_relationIdeal_of_scalingPoint hD hw fun c ↦ ?_,
    mem_relationIdeal_of_scalingPoint hD hw fun c ↦ ?_⟩
  all_goals
    have hd := D.scalingPoint_scalingUnit c
    simp only [map_sub, map_mul, seriesChange_flip, seriesChange_comul hd, HAdic.leg12,
      HAdic.leg13, HAdic.leg23, seriesChange_placeLegs, seriesChange_comulFirst hd,
      seriesChange_comulSecond hd, seriesChange_universalRMatrix hD hd]
  · exact (hpoint c).flip_comul_mul _
  · exact (hpoint c).comul_first
  · exact (hpoint c).comul_second

end Universal

variable {D : CartanDatum I} {d : I → kˣ} {w : List I} (hD : D.IsFiniteType)
  (hd : ∀ i j, (d i : k) * D.a i j = d j * D.a j i) (hw : D.IsLongestWord w)

include hD hd hw

/-- The element `D Θ⁻¹` is the universal R-matrix. -/
theorem isUniversalR_universalRMatrix : IsStandardRMatrix D.a d (universalRMatrix D.a d w) := by
  refine ⟨⟨D, w, rfl, hw⟩, ⟨(gramMatrix D.a d)⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix hD d), fun D' w' ha hw' ↦ ?_⟩, hd⟩
  obtain ⟨f, hf⟩ := D.exists_ringHom_scalingUnit hd
  have hw'' : D.IsLongestWord w' := hw'.congr ha
  have h := seriesChange_mem_relationIdeal hf
    (universalRMatrix_mul_quasiRMatrix_scalingUnit hD hw hw'')
  rwa [map_sub, ← universalRMatrix_mul_quasiRMatrix D.a D.scalingUnit w, map_mul, map_mul,
    seriesChange_universalRMatrix hD hf, seriesChange_quasiRMatrix hf,
    seriesChange_quasiRMatrix hf, universalRMatrix_mul_quasiRMatrix] at h

/-- The element `D Θ⁻¹` is a universal R-matrix for the comultiplication of Habiro and Le. -/
theorem isUniversalRMatrixFor_universalRMatrix :
    ∃ Δ, IsUniversalRMatrixFor D.a d (comul d) (tensorMk D.a d (universalRMatrix D.a d w)) Δ := by
  obtain ⟨f, hf⟩ := D.exists_ringHom_scalingUnit hd
  obtain ⟨hflip, h₁, h₂⟩ := universalRMatrix_scalingUnit_axioms hD hw
  have hsymb : ∀ x, SemiconjBy (tensorMk D.a d (universalRMatrix D.a d w))
      (tensorMk D.a d (comul d (FreeAlgebra.ι k x)))
      (tensorMk D.a d (HAdic.flip (comul d (FreeAlgebra.ι k x)))) := fun x ↦ by
    have h := seriesChange_mem_relationIdeal hf (hflip (FreeAlgebra.ι D.ScalingRing x))
    rw [map_sub, map_mul, map_mul, seriesChange_flip, seriesChange_comul hf, freeChange_ι,
      seriesChange_universalRMatrix hD hf] at h
    have e := (tensorMk_eq_tensorMk_iff).2 h
    rw [map_mul, map_mul] at e
    exact e.symm
  have hall : ∀ x, HAdic.flip (comul d x) * universalRMatrix D.a d w -
      universalRMatrix D.a d w * comul d x ∈ relationIdeal d D.a 2 := fun x ↦
    (tensorMk_eq_tensorMk_iff).1 (by
      rw [map_mul, map_mul]
      exact (semiconjBy_of_symbols (α := (tensorMk D.a d).comp (HAdic.flip.comp (comul d)))
        (β := (tensorMk D.a d).comp (comul d)) hsymb x).eq.symm)
  refine isUniversalRMatrixFor_iff.2
    ⟨fun r hr ↦ extend_comul_rel (fun i j ↦ ?_) D.a_self (fun i j h ↦ D.a_nonpos h) hr,
      ?_, hall, ?_, ?_⟩
  · simpa using hd i j
  · have hu : IsUnit (universalRMatrix D.a d w) := by
      refine IsUnit.mul ⟨⟨_, _, expSeries_mul_neg (k := k) _, expSeries_neg_mul (k := k) _⟩, rfl⟩ ?_
      exact isUnit_ringInverse.2 (isUnit_quasiRMatrix D.a d w)
    obtain ⟨R', e₁, e₂⟩ := isUnit_iff_exists.1 hu
    refine ⟨R', ?_, ?_⟩
    · rw [e₁, sub_self]; exact zero_mem _
    · rw [e₂, sub_self]; exact zero_mem _
  · have h := seriesChange_mem_relationIdeal hf h₁
    simpa only [map_sub, map_mul, HAdic.leg13, HAdic.leg23, seriesChange_placeLegs,
      seriesChange_comulFirst hf, seriesChange_universalRMatrix hD hf] using h
  · have h := seriesChange_mem_relationIdeal hf h₂
    simpa only [map_sub, map_mul, HAdic.leg12, HAdic.leg13, seriesChange_placeLegs,
      seriesChange_comulSecond hf, seriesChange_universalRMatrix hD hf] using h

omit hd hw in
/-- In finite type every universal R-matrix satisfies the axioms of one modulo the relations. -/
theorem IsStandardRMatrix.isUniversalRMatrix {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (h : IsStandardRMatrix D.a d R) : HAdic.IsUniversalRMatrix (relationIdeal d D.a)
      (comul d) R := by
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  set U := universalRMatrix D.a d w
  have hU := (isUniversalRMatrixFor_iff.1
    (isUniversalRMatrixFor_universalRMatrix hD h.symmetrizes hw)).2
  have he : R - U ∈ relationIdeal d D.a 2 :=
    h.sub_mem (isUniversalR_universalRMatrix hD h.symmetrizes hw)
  have hoff : ∀ i j, i ≠ j → D.a i j ≤ 0 := fun _ _ h ↦ D.a_nonpos h
  have hleg : ∀ (σ : Fin 2 ↪ Fin 3), mapAlgHom (placeLegs σ) R -
      mapAlgHom (placeLegs σ) U ∈ relationIdeal d D.a 3 := fun σ ↦ by
    rw [← map_sub]; exact mapAlgHom_placeLegs_mem σ he
  obtain ⟨U', e₁, e₂⟩ := hU.isUnit
  refine ⟨⟨U', ?_, ?_⟩, fun x ↦ ?_, ?_, ?_⟩
  · rw [show R * U' - 1 = (U * U' - 1) + (R - U) * U' by rw [sub_mul]; abel]
    exact add_mem e₁ (TwoSidedIdeal.mul_mem_right _ _ _ he)
  · rw [show U' * R - 1 = (U' * U - 1) + U' * (R - U) by rw [mul_sub]; abel]
    exact add_mem e₂ (TwoSidedIdeal.mul_mem_left _ _ _ he)
  · rw [show HAdic.flip (comul d x) * R - R * comul d x =
        (HAdic.flip (comul d x) * U - U * comul d x) +
          (HAdic.flip (comul d x) * (R - U) - (R - U) * comul d x) by rw [mul_sub, sub_mul]; abel]
    exact add_mem (hU.flip_comul_mul x) (_root_.sub_mem (TwoSidedIdeal.mul_mem_left _ _ _ he)
      (TwoSidedIdeal.mul_mem_right _ _ _ he))
  · rw [show HAdic.extend (comulFirst (comul d)) R - HAdic.leg13 R * HAdic.leg23 R =
        (HAdic.extend (comulFirst (comul d)) U - HAdic.leg13 U * HAdic.leg23 U) +
          HAdic.extend (comulFirst (comul d)) (R - U) -
          ((HAdic.leg13 R - HAdic.leg13 U) * HAdic.leg23 R +
            HAdic.leg13 U * (HAdic.leg23 R - HAdic.leg23 U)) by
              rw [map_sub, sub_mul, mul_sub]; abel]
    exact _root_.sub_mem (add_mem hU.comul_first
      (extend_comulFirst_mem h.symmetrizes D.a_self hoff he))
      (add_mem (TwoSidedIdeal.mul_mem_right _ _ _ (hleg _))
        (TwoSidedIdeal.mul_mem_left _ _ _ (hleg _)))
  · rw [show HAdic.extend (comulSecond (comul d)) R - HAdic.leg13 R * HAdic.leg12 R =
        (HAdic.extend (comulSecond (comul d)) U - HAdic.leg13 U * HAdic.leg12 U) +
          HAdic.extend (comulSecond (comul d)) (R - U) -
          ((HAdic.leg13 R - HAdic.leg13 U) * HAdic.leg12 R +
            HAdic.leg13 U * (HAdic.leg12 R - HAdic.leg12 U)) by
              rw [map_sub, sub_mul, mul_sub]; abel]
    exact _root_.sub_mem (add_mem hU.comul_second
      (extend_comulSecond_mem h.symmetrizes D.a_self hoff he))
      (add_mem (TwoSidedIdeal.mul_mem_right _ _ _ (hleg _))
        (TwoSidedIdeal.mul_mem_left _ _ _ (hleg _)))

end Canon.FormalQuantumGroup

end
