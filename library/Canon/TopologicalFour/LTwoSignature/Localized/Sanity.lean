import Canon.TopologicalFour.LTwoSignature.Localized
import Canon.Lemmas.TopologicalFour.LTwoSignature.SignatureExtension
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.RingTheory.OreLocalization.Ring

/-!
A matrix over the group algebra keeps its signature; the signature follows congruences; over
`ℂ[t, t⁻¹]` the fraction `1/((1 - t⁻¹)(1 - t))` is positive; a matrix that is not hermitian has
none.  Over a group with Følner sets and no zero divisors in its algebra, as over the infinite
cyclic group, the signature does not depend on the denominators that are cleared.
-/

noncomputable section

open scoped nonZeroDivisors
open MeasureTheory OreLocalization

namespace TopologicalFour.LTwo.LocalizedSanity

open GroupRing (adjointElement IsL2Signature powerTrace)

section General

variable {Γ : Type} [Group Γ] {k : ℕ}

theorem adjointElement_single (g : Γ) (c : ℂ) :
    adjointElement (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ (starRingEnd ℂ c) := by
  simp [adjointElement]

theorem adjointElement_add (u v : MonoidAlgebra ℂ Γ) :
    adjointElement (u + v) = adjointElement u + adjointElement v :=
  Finsupp.sum_add_index' (by simp) (by simp)

theorem adjointElement_zero : adjointElement (0 : MonoidAlgebra ℂ Γ) = 0 := by
  simp [adjointElement]

theorem adjointElement_sum {ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℂ Γ) :
    adjointElement (∑ i ∈ s, f i) = ∑ i ∈ s, adjointElement (f i) :=
  map_sum (AddMonoidHom.mk' adjointElement adjointElement_add) f s

theorem adjointElement_mul (r t : MonoidAlgebra ℂ Γ) :
    adjointElement (r * t) = adjointElement t * adjointElement r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp [adjointElement]
  | add f g hf hg => rw [add_mul, adjointElement_add, hf, hg, adjointElement_add, mul_add]
  | single a c =>
    induction t using MonoidAlgebra.induction_linear with
    | zero => simp [adjointElement]
    | add f g hf hg => rw [mul_add, adjointElement_add, hf, hg, adjointElement_add, add_mul]
    | single b d =>
      rw [MonoidAlgebra.single_mul_single, adjointElement_single, adjointElement_single,
        adjointElement_single, MonoidAlgebra.single_mul_single, mul_inv_rev, map_mul, mul_comm]

theorem adjoint_one :
    (Matrix.of fun i j => adjointElement ((1 : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)) j i)) =
      1 := by
  ext i j : 2
  by_cases h : i = j
  · subst h; simp [MonoidAlgebra.one_def, adjointElement_single]
  · simp [Ne.symm h, h, adjointElement_zero]

theorem adjoint_mul (A B : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)) :
    (Matrix.of fun i j => adjointElement ((A * B) j i)) =
      (Matrix.of fun i j => adjointElement (B j i)) *
        Matrix.of fun i j => adjointElement (A j i) := by
  ext i j : 2
  simp [Matrix.mul_apply, adjointElement_sum, adjointElement_mul]

variable [OreSet (MonoidAlgebra ℂ Γ)⁰]

/-- A matrix over the group algebra keeps its `L²`-signature. -/
theorem isLocalizedL2Signature_map {C : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)} {s : ℝ}
    (h : IsL2Signature C s) :
    IsLocalizedL2Signature (C.map (numeratorRingHom (S := (MonoidAlgebra ℂ Γ)⁰))) s := by
  refine ⟨1, C, ?_, ?_, h⟩
  · rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact isUnit_one
  · rw [adjoint_one, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one]

/-- A signature of `B* h B`, for `B` over the group algebra invertible over the fractions, is one
of `h`. -/
theorem isLocalizedL2Signature_of_congr
    {h : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)[(MonoidAlgebra ℂ Γ)⁰⁻¹]}
    {B : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)} {s : ℝ}
    (hB : IsUnit (B.map (numeratorRingHom (S := (MonoidAlgebra ℂ Γ)⁰))))
    (hs : IsLocalizedL2Signature ((Matrix.of fun i j => adjointElement (B j i)).map
        (numeratorRingHom (S := (MonoidAlgebra ℂ Γ)⁰)) * h *
          B.map (numeratorRingHom (S := (MonoidAlgebra ℂ Γ)⁰))) s) :
    IsLocalizedL2Signature h s := by
  obtain ⟨D, C, hD, heq, hC⟩ := hs
  refine ⟨B * D, C, ?_, ?_, hC⟩
  · rw [Matrix.map_mul]; exact hB.mul hD
  · rw [adjoint_mul, Matrix.map_mul, Matrix.map_mul]
    simpa [mul_assoc] using heq

end General

/-- The constant `1` has `L²`-signature `1`. -/
theorem isL2Signature_one {Γ : Type} [Group Γ] :
    IsL2Signature (1 : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ Γ)) 1 := by
  refine ⟨fun i j => ?_, Measure.dirac 1, inferInstance, ⟨1, ?_⟩, fun n => ?_, ?_⟩
  · fin_cases i; fin_cases j; simp [MonoidAlgebra.one_def, adjointElement_single]
  · simp [Measure.dirac_apply' _ measurableSet_Icc.compl]
  · simp [powerTrace, MonoidAlgebra.one_def]
  · simp [Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Iio]

/-- The Laurent polynomials, the group algebra of the infinite cyclic group. -/
abbrev Λ : Type := MonoidAlgebra ℂ (Multiplicative ℤ)

/-- The element `1 - t`. -/
def oneSubT : Λ := 1 - MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1

theorem oneSubT_mem : oneSubT ∈ Λ⁰ := by
  refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
  have := congrArg (fun r : Λ => r.coeff 1) h
  simp [oneSubT, MonoidAlgebra.one_def] at this

/-- The image of `1 - t` in the field of fractions, as a matrix, is invertible. -/
theorem isUnit_oneSubT :
    IsUnit ((Matrix.of fun _ _ => oneSubT : Matrix (Fin 1) (Fin 1) Λ).map
      (numeratorRingHom (S := Λ⁰))) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
  exact OreLocalization.numerator_isUnit ⟨oneSubT, oneSubT_mem⟩

/-- The fraction `1/((1 - t⁻¹)(1 - t))`, no Laurent polynomial, has signature `1`. -/
theorem isLocalizedL2Signature_fraction :
    IsLocalizedL2Signature (Matrix.of fun _ _ => Ring.inverse
      (numeratorRingHom (S := Λ⁰) (adjointElement oneSubT) *
        numeratorRingHom (S := Λ⁰) oneSubT) : Matrix (Fin 1) (Fin 1) Λ[Λ⁰⁻¹]) 1 := by
  refine ⟨Matrix.of fun _ _ => oneSubT, 1, isUnit_oneSubT, ?_, isL2Signature_one⟩
  have hb : adjointElement oneSubT ∈ Λ⁰ := by
    refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
    have := congrArg (fun r : Λ => r.coeff 1) h
    rw [oneSubT, sub_eq_add_neg, adjointElement_add, ← MonoidAlgebra.single_neg,
      MonoidAlgebra.one_def, adjointElement_single, adjointElement_single] at this
    simp at this
  have hu : IsUnit (numeratorRingHom (S := Λ⁰) (adjointElement oneSubT) *
      numeratorRingHom (S := Λ⁰) oneSubT) :=
    (OreLocalization.numerator_isUnit ⟨_, hb⟩).mul
      (OreLocalization.numerator_isUnit ⟨_, oneSubT_mem⟩)
  ext i j : 2
  fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.of_apply,
    Matrix.one_apply_eq, map_one]
  rw [mul_right_comm]
  exact Ring.mul_inverse_cancel _ hu

/-- A matrix that is not hermitian has no signature. -/
theorem not_isLocalizedL2Signature_imaginary (s : ℝ) :
    ¬ IsLocalizedL2Signature (Matrix.of fun _ _ => numeratorRingHom (S := Λ⁰)
      (MonoidAlgebra.single 1 Complex.I) : Matrix (Fin 1) (Fin 1) Λ[Λ⁰⁻¹]) s := by
  rintro ⟨B, C, hB, heq, hC, -⟩
  have hi : MonoidAlgebra.single (1 : Multiplicative ℤ) Complex.I *
      (adjointElement (B 0 0) * B 0 0) = C 0 0 := by
    refine numeratorHom_inj (S := Λ⁰) inf_le_left ?_
    have h00 := congrFun₂ heq 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.of_apply] at h00
    rw [← map_mul, ← map_mul] at h00
    rw [show MonoidAlgebra.single (1 : Multiplicative ℤ) Complex.I *
      (adjointElement (B 0 0) * B 0 0) = adjointElement (B 0 0) *
        MonoidAlgebra.single 1 Complex.I * B 0 0 by ring]
    exact h00
  have hh := hC 0 0
  rw [← hi, adjointElement_mul, adjointElement_mul, adjointElement_single] at hh
  have haa : adjointElement (adjointElement (B 0 0)) = B 0 0 := by
    induction B 0 0 using MonoidAlgebra.induction_linear with
    | zero => simp [adjointElement]
    | add f g hf hg => rw [adjointElement_add, adjointElement_add, hf, hg]
    | single a c => simp [adjointElement]
  rw [haa, inv_one, Complex.conj_I, MonoidAlgebra.single_neg, mul_neg,
    mul_comm _ (MonoidAlgebra.single _ _)] at hh
  have h0 : (2 : Λ) * (MonoidAlgebra.single (1 : Multiplicative ℤ) Complex.I *
      (adjointElement (B 0 0) * B 0 0)) = 0 := by linear_combination hh
  have hI : MonoidAlgebra.single (1 : Multiplicative ℤ) Complex.I ≠ 0 := fun h => by
    have := congrArg (fun r : Λ => r.coeff 1) h
    simp at this
  have hB0 : B 0 0 ≠ 0 := fun h => by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique] at hB
    simp [Matrix.map_apply, h] at hB
  have hA0 : adjointElement (B 0 0) ≠ 0 := fun h => hB0 (by rw [← haa, h, adjointElement_zero])
  have h2 : (2 : Λ) ≠ 0 := fun h => by
    have := congrArg (fun r : Λ => r.coeff 1) h
    rw [← one_add_one_eq_two] at this
    simp [MonoidAlgebra.one_def] at this
  simp [h2, hI, hB0, hA0] at h0

section Unique

variable {Γ : Type} [Group Γ] {k : ℕ} [NoZeroDivisors (MonoidAlgebra ℂ Γ)]
  [OreSet (MonoidAlgebra ℂ Γ)⁰]

/-- The inclusion of the group algebra in its ring of fractions. -/
abbrev toFractions : MonoidAlgebra ℂ Γ →+* (MonoidAlgebra ℂ Γ)[(MonoidAlgebra ℂ Γ)⁰⁻¹] :=
  numeratorRingHom

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] in
/-- Finitely many fractions have a common left denominator. -/
theorem exists_common_denominator {α : Type*} (t : Finset α)
    (x : α → (MonoidAlgebra ℂ Γ)[(MonoidAlgebra ℂ Γ)⁰⁻¹]) :
    ∃ d : (MonoidAlgebra ℂ Γ)⁰, ∀ a ∈ t, ∃ r, toFractions d * x a = toFractions r := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a t _ ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨r, e, he⟩ : ∃ r, ∃ e : (MonoidAlgebra ℂ Γ)⁰, toFractions e * x a = toFractions r := by
      induction x a with
      | _ r e => exact ⟨r, e, OreLocalization.mul_cancel⟩
    refine ⟨oreDenom (d : MonoidAlgebra ℂ Γ) e * d, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ⟨oreNum (d : MonoidAlgebra ℂ Γ) e * r, by
        rw [Submonoid.coe_mul, OreLocalization.ore_eq, map_mul, mul_assoc, he, map_mul]⟩
    · obtain ⟨r', hr'⟩ := hd b hb
      exact ⟨oreDenom (d : MonoidAlgebra ℂ Γ) e * r', by
        rw [Submonoid.coe_mul, map_mul, mul_assoc, hr', map_mul]⟩

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] in
/-- A matrix of fractions is a matrix over the group algebra after a diagonal of denominators. -/
theorem exists_diagonal_mul (M : Matrix (Fin k) (Fin k)
    (MonoidAlgebra ℂ Γ)[(MonoidAlgebra ℂ Γ)⁰⁻¹]) :
    ∃ (d : Fin k → MonoidAlgebra ℂ Γ) (N : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)),
      (∀ i, d i ∈ (MonoidAlgebra ℂ Γ)⁰) ∧
        (Matrix.diagonal d).map toFractions * M = N.map toFractions := by
  choose d hd using fun i => exists_common_denominator Finset.univ (M i)
  choose N hN using fun i j => hd i j (Finset.mem_univ j)
  refine ⟨fun i => d i, Matrix.of N, fun i => (d i).2, ?_⟩
  ext i j : 2
  rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul]
  exact hN i j

/-- A diagonal of non-zero-divisors is invertible over the fractions. -/
theorem isUnit_diagonal {d : Fin k → MonoidAlgebra ℂ Γ}
    (hd : ∀ i, d i ∈ (MonoidAlgebra ℂ Γ)⁰) : IsUnit ((Matrix.diagonal d).map toFractions) := by
  rw [Matrix.diagonal_map (map_zero _)]
  have hu : ∀ i, IsUnit (toFractions (d i)) := fun i => OreLocalization.numerator_isUnit ⟨_, hd i⟩
  choose u hu using hu
  refine ⟨⟨Matrix.diagonal fun i => (u i : _), Matrix.diagonal fun i => ((u i)⁻¹ : _ˣ),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩, ?_⟩
  simp [hu]

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] [OreSet (MonoidAlgebra ℂ Γ)⁰] in
theorem adjointElement_adjointElement (a : MonoidAlgebra ℂ Γ) :
    adjointElement (adjointElement a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [adjointElement]
  | add f g hf hg => rw [adjointElement_add, adjointElement_add, hf, hg]
  | single a c => simp [adjointElement]

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] [OreSet (MonoidAlgebra ℂ Γ)⁰] in
theorem adjoint_diagonal (d : Fin k → MonoidAlgebra ℂ Γ) :
    (Matrix.of fun i j => adjointElement (Matrix.diagonal d j i)) =
      Matrix.diagonal fun i => adjointElement (d i) := by
  ext i j : 2
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h, h.symm, adjointElement_zero]

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] [OreSet (MonoidAlgebra ℂ Γ)⁰] in
theorem adjoint_adjoint (A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)) :
    (Matrix.of fun i j => adjointElement ((Matrix.of fun i j => adjointElement (A j i)) j i)) =
      A := by
  ext i j : 2
  simp [adjointElement_adjointElement]

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] in
theorem map_injective {A B : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)}
    (h : A.map toFractions = B.map toFractions) : A = B :=
  Matrix.map_injective (numeratorHom_inj (S := (MonoidAlgebra ℂ Γ)⁰) inf_le_left) h

/-- The conjugate transpose of a matrix invertible over the fractions is invertible there. -/
theorem isUnit_adjoint {B : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)}
    (hB : IsUnit (B.map toFractions)) :
    IsUnit ((Matrix.of fun i j => adjointElement (B j i)).map toFractions) := by
  obtain ⟨M, hMB⟩ := hB.exists_left_inv
  obtain ⟨d, N, hd, hN⟩ := exists_diagonal_mul M
  have h : N * B = Matrix.diagonal d := map_injective (by
    rw [Matrix.map_mul, ← hN, mul_assoc, hMB, mul_one])
  have h' : (Matrix.of fun i j => adjointElement (B j i)) *
      (Matrix.of fun i j => adjointElement (N j i)) =
        Matrix.diagonal fun i => adjointElement (d i) := by
    rw [← adjoint_mul, h, adjoint_diagonal]
  have hu : IsUnit ((Matrix.diagonal fun i => adjointElement (d i)).map toFractions) :=
    isUnit_diagonal fun i => mem_nonZeroDivisors_of_ne_zero fun e =>
      nonZeroDivisors.ne_zero (hd i) (by rw [← adjointElement_adjointElement (d i), e,
        adjointElement_zero])
  rw [← h', Matrix.map_mul] at hu
  exact (IsUnit.mul_iff.1 hu).1

/-- Over a group with Følner sets the signature does not depend on the denominators cleared. -/
theorem isLocalizedL2Signature_unique (hΓ : HasFolnerSets Γ)
    {h : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)[(MonoidAlgebra ℂ Γ)⁰⁻¹]} {s t : ℝ}
    (hs : IsLocalizedL2Signature h s) (ht : IsLocalizedL2Signature h t) : s = t := by
  obtain ⟨B, C, hB, heq, hC⟩ := hs
  obtain ⟨B', C', hB', heq', hC'⟩ := ht
  set A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i j => adjointElement (B j i) with hA
  set A' : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i j => adjointElement (B' j i) with hA'
  have hu := isUnit_adjoint hB
  have hu' := isUnit_adjoint hB'
  obtain ⟨M, hMA⟩ := hu'.exists_left_inv
  obtain ⟨d, N, hd, hN⟩ := exists_diagonal_mul (A.map toFractions * M)
  have hNA : N * A' = Matrix.diagonal d * A := map_injective (by
    rw [Matrix.map_mul, Matrix.map_mul, ← hN, mul_assoc, mul_assoc, hMA, mul_one])
  have hadj : B' * (Matrix.of fun i j => adjointElement (N j i)) =
      B * Matrix.of fun i j => adjointElement (Matrix.diagonal d j i) := by
    have := congrArg (fun M : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ) =>
      Matrix.of fun i j => adjointElement (M j i)) hNA
    simp only [adjoint_mul, hA, hA', adjoint_adjoint] at this
    exact this
  have hkey : Matrix.diagonal d * C * (Matrix.of fun i j => adjointElement (Matrix.diagonal d j i))
      = N * C' * Matrix.of fun i j => adjointElement (N j i) := map_injective (by
    simp only [Matrix.map_mul, ← heq, ← heq', ← mul_assoc]
    rw [← Matrix.map_mul (L := N), hNA, Matrix.map_mul]
    simp only [mul_assoc]
    rw [← Matrix.map_mul (L := B), ← hadj, Matrix.map_mul])
  have hinj : ∀ M : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ), IsUnit (M.map toFractions) →
      Function.Injective (regularOperator M) := fun M hM =>
    regularOperator_injective hΓ M fun x hx => by
      have h0 : Matrix.vecMul (toFractions ∘ x) (M.map toFractions) = 0 := by
        ext i; rw [← RingHom.map_vecMul, hx]; simp
      have h1 := Matrix.vecMul_injective_of_isUnit hM
        (h0.trans (Matrix.zero_vecMul (M.map toFractions)).symm)
      exact funext fun i => numeratorHom_inj (S := (MonoidAlgebra ℂ Γ)⁰) inf_le_left
        ((congrFun h1 i).trans (map_zero (toFractions (Γ := Γ))).symm)
  have hNu : IsUnit (N.map toFractions) := hN ▸ (isUnit_diagonal hd).mul
    (hu.mul (IsUnit.of_mul_eq_one _ hMA))
  exact isL2Signature_unique (isL2Signature_congr hC _ (hinj _ (isUnit_diagonal hd)))
    (hkey ▸ isL2Signature_congr hC' N (hinj N hNu))

/-- A matrix over the group algebra has no other signature as a matrix of fractions. -/
theorem eq_of_isLocalizedL2Signature_map (hΓ : HasFolnerSets Γ)
    {C : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)} {s t : ℝ} (hC : IsL2Signature C s)
    (ht : IsLocalizedL2Signature (C.map (numeratorRingHom (S := (MonoidAlgebra ℂ Γ)⁰))) t) :
    t = s :=
  isLocalizedL2Signature_unique hΓ ht (isLocalizedL2Signature_map hC)

end Unique

/-- Over the infinite cyclic group a matrix of fractions has one signature. -/
theorem isLocalizedL2Signature_unique_int {k : ℕ} {h : Matrix (Fin k) (Fin k) Λ[Λ⁰⁻¹]} {s t : ℝ}
    (hs : IsLocalizedL2Signature h s) (ht : IsLocalizedL2Signature h t) : s = t :=
  isLocalizedL2Signature_unique (hasFolnerSets_of_commGroup _) hs ht

/-- The signature of the fraction `1/((1 - t⁻¹)(1 - t))` is `1` and no other number. -/
theorem eq_one_of_isLocalizedL2Signature_fraction {s : ℝ}
    (hs : IsLocalizedL2Signature (Matrix.of fun _ _ => Ring.inverse
      (numeratorRingHom (S := Λ⁰) (adjointElement oneSubT) *
        numeratorRingHom (S := Λ⁰) oneSubT) : Matrix (Fin 1) (Fin 1) Λ[Λ⁰⁻¹]) s) : s = 1 :=
  isLocalizedL2Signature_unique_int hs isLocalizedL2Signature_fraction

end TopologicalFour.LTwo.LocalizedSanity

end
