import Canon.Lemmas.Links3.QuantumGroup.ClassicalForm
import Canon.Lemmas.Links3.QuantumGroup.TwoLetterIntertwiners
import Canon.Published3.QuantumGroup.IntertwinerPresentation
import Canon.Published3.QuantumGroup.MetricIntertwiners

/-!
# Tests for the intertwiners of the quantum groups of the classical series

* The matrix `C` of the invariant form has the square `ε`.
* Link: a matrix has the intertwiners of `R` and `C` exactly when it satisfies `R T₁ T₂ = T₂ T₁ R`
  and the two metric relations.
* Link: the quantum coordinate algebra of the symplectic group is presented by its defining
  intertwiners.
* Value: at `t = 1` the rational matrices with the defining intertwiners form the classical groups
  `SL n`, `SO (2 n + 1)`, `Sp (2 n)` and `SO (2 n)`.
-/

namespace Published3.MetricIntertwinersSanity

open Bialgebra.FRT Matrix

universe u v

section Metric

/-- Property. The matrix `C` of the invariant form has the square `ε`. -/
theorem formMatrix_mul_self {k : Type u} [Field k] (S : ClassicalSeries) (n : ℕ) (t : kˣ) :
    S.formMatrix n t * S.formMatrix n t = ((formParity S : ℤ) : k) • (1 : Matrix _ _ k) := by
  rw [formMatrix_mul_formMatrix, formParity]
  split_ifs <;> simp

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Link. A matrix has the intertwiners of `R` and `C` exactly when it satisfies
`R T₁ T₂ = T₂ T₁ R` and the metric relations `T C Tᵗ = C` and `Tᵗ C⁻¹ T = C⁻¹`. -/
theorem forall_metricIntertwiners_iff {H : Type v} [Ring H] [Algebra k H] (T : Matrix ι ι H)
    (R : Matrix (ι × ι) (ι × ι) k) (C : Matrix ι ι k) :
    (∀ a b, ∀ g ∈ metricIntertwiners R C a b, Intertwines T g) ↔
      IsRTT R T ∧ T * C.map (algebraMap k H) * Tᵀ = C.map (algebraMap k H) ∧
        Tᵀ * C⁻¹.map (algebraMap k H) * T = C⁻¹.map (algebraMap k H) := by
  rw [← intertwines_braiding_iff, ← intertwines_cup_iff, ← intertwines_cap_iff]
  refine ⟨fun h => ⟨h 2 2 _ rfl, h 0 2 _ rfl, h 2 0 _ rfl⟩, fun h a b g hg => ?_⟩
  unfold metricIntertwiners at hg
  split at hg
  · exact Set.mem_singleton_iff.1 hg ▸ h.1
  · exact Set.mem_singleton_iff.1 hg ▸ h.2.1
  · exact Set.mem_singleton_iff.1 hg ▸ h.2.2
  · exact hg.elim

/-- Value. At `q = 1` the form of `sp_2` is antisymmetric: its transpose is its multiple by `ε`. -/
theorem transpose_formMatrix_sp_two : (ClassicalSeries.C.formMatrix 1 (1 : ℚˣ))ᵀ =
    ((formParity .C : ℤ) : ℚ) • ClassicalSeries.C.formMatrix 1 (1 : ℚˣ) := by
  rw [transpose_formMatrix, inv_one, formParity]
  simp

/-- Counterexample. The diagonal matrix of two reflections of the plane that do not commute
satisfies the metric relations for `C = 1`, but does not have the intertwiners of `R = 1` and `C =
1`. -/
theorem not_intertwines_two_reflections :
    ¬ ∀ a b, ∀ g ∈ metricIntertwiners (1 : Matrix (Fin 2 × Fin 2) _ ℚ) 1 a b,
      Intertwines (Matrix.diagonal ![!![1, 0; 0, -1], !![0, 1; 1, 0]] :
        Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ)) g := by
  intro h
  have h1 := ((forall_metricIntertwiners_iff _ _ _).1 h).1 0 1 0 1
  have h2 := congrFun (congrFun h1 0) 1
  simp [Matrix.one_apply, Fin.sum_univ_two] at h2
  norm_num at h2

end Metric

section Symplectic

variable {k : Type u} [Field k]

/-- For the symplectic series the defining intertwiners are those of the R-matrix and the form. -/
theorem forall_classicalIntertwiners_C_iff {H : Type v} [Ring H] [Algebra k H] (n : ℕ) (t : kˣ)
    (T : Matrix (Fin (ClassicalSeries.C.dim n)) (Fin (ClassicalSeries.C.dim n)) H) :
    (∀ a b, ∀ g ∈ classicalIntertwiners .C n t a b, Intertwines T g) ↔
      ∀ a b, ∀ g ∈ metricIntertwiners (ClassicalSeries.C.rMatrix n t)
        (ClassicalSeries.C.formMatrix n t) a b, Intertwines T g := by
  refine forall₃_congr fun a b g => ?_
  simp [classicalIntertwiners]

/-- A homomorphism out of `A(R)` respects the relations of the symplectic quotient exactly when the
image of the matrix of generators satisfies the metric relations. -/
theorem respects_quotientRel_C_iff {B : Type v} [Ring B] [Algebra k B] (n : ℕ) (t : kˣ)
    (φ : FRTBialgebra (ClassicalSeries.C.rMatrix n t) →ₐ[k] B)
    (X : Matrix (Fin (ClassicalSeries.C.dim n)) (Fin (ClassicalSeries.C.dim n)) B)
    (hX : ∀ i j, φ (FRTBialgebra.gen _ i j) = X i j) :
    (∀ ⦃x y⦄, ClassicalSeries.C.QuotientRel n t x y → φ x = φ y) ↔
      X * (ClassicalSeries.C.formMatrix n t).map (algebraMap k B) * Xᵀ *
          (ClassicalSeries.C.formMatrix n t)⁻¹.map (algebraMap k B) = 1 ∧
        (ClassicalSeries.C.formMatrix n t).map (algebraMap k B) * Xᵀ *
          (ClassicalSeries.C.formMatrix n t)⁻¹.map (algebraMap k B) * X = 1 := by
  obtain rfl : (FRTBialgebra.gen _).map φ = X := Matrix.ext hX
  have e : ∀ M : Matrix (Fin (ClassicalSeries.C.dim n)) (Fin (ClassicalSeries.C.dim n)) k,
      M.map (algebraMap k B) = (M.map (algebraMap k _)).map φ := fun M => by
    ext i j
    simp
  have e1 : (1 : Matrix (Fin (ClassicalSeries.C.dim n)) (Fin (ClassicalSeries.C.dim n)) B) =
      (1 : Matrix _ _ (FRTBialgebra (ClassicalSeries.C.rMatrix n t))).map φ :=
    (Matrix.map_one _ (map_zero _) (map_one _)).symm
  rw [e, e, e1, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  constructor
  · intro h
    exact ⟨Matrix.ext fun i j => h (Or.inr (Or.inl ⟨by decide, i, j, rfl, rfl⟩)),
      Matrix.ext fun i j => h (Or.inr (Or.inr ⟨by decide, i, j, rfl, rfl⟩))⟩
  · rintro ⟨h1, h2⟩ x y (h | ⟨-, i, j, rfl, rfl⟩ | ⟨-, i, j, rfl, rfl⟩)
    · exact absurd rfl h.1
    · exact congrFun (congrFun h1 i) j
    · exact congrFun (congrFun h2 i) j

/-- Link. The quantum coordinate algebra of the symplectic group is presented by its defining
intertwiners. -/
theorem isIntertwinerPresentation_coordinateAlgebra_C (n : ℕ) (t : kˣ) :
    IsIntertwinerPresentation (classicalIntertwiners .C n t)
      (ClassicalSeries.CoordinateAlgebra.gen .C n t) where
  intertwines := by
    rw [forall_classicalIntertwiners_C_iff, forall_metricIntertwiners_iff, metric_iff]
    exact ⟨(FRTBialgebra.isRTT_gen _).map (ClassicalSeries.CoordinateAlgebra.mk .C n t),
      (respects_quotientRel_C_iff n t (ClassicalSeries.CoordinateAlgebra.mk .C n t) _
        fun i j => rfl).1 fun x y h => RingQuot.mkAlgHom_rel k h⟩
  existsUnique_hom X hX := by
    rw [forall_classicalIntertwiners_C_iff, forall_metricIntertwiners_iff, metric_iff] at hX
    refine ⟨RingQuot.liftAlgHom k ⟨FRTBialgebra.lift X hX.1,
      (respects_quotientRel_C_iff n t _ X (FRTBialgebra.lift_gen X hX.1)).2 hX.2⟩,
      fun i j => ?_, fun f hf => ?_⟩
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FRTBialgebra.lift_gen X hX.1 i j)
    · refine RingQuot.ringQuot_ext' k _ _ (FRTBialgebra.hom_ext fun i j => ?_)
      exact (hf i j).trans ((RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans
        (FRTBialgebra.lift_gen X hX.1 i j)).symm

end Symplectic

section One

/-- A rational matrix has the intertwiners of `R` and `C` at `t = 1` exactly when it preserves the
form. -/
theorem forall_metricIntertwiners_one_iff (S : ClassicalSeries) (n : ℕ)
    (X : Matrix (Fin (S.dim n)) (Fin (S.dim n)) ℚ) :
    (∀ a b, ∀ g ∈ metricIntertwiners (S.rMatrix n (1 : ℚˣ)) (S.formMatrix n 1) a b,
      Intertwines X g) ↔ X * S.formMatrix n 1 * Xᵀ = S.formMatrix n 1 := by
  have hC : ∀ M : Matrix (Fin (S.dim n)) (Fin (S.dim n)) ℚ, M.map (algebraMap ℚ ℚ) = M :=
    fun M => rfl
  rw [forall_metricIntertwiners_iff, metric_iff, rMatrix_one]
  simp only [hC]
  set C := S.formMatrix n (1 : ℚˣ)
  have h3 : X * C * Xᵀ * C⁻¹ = 1 ↔ X * C * Xᵀ = C :=
    ⟨fun h => by
      rw [← Matrix.mul_one (X * C * Xᵀ), ← Matrix.nonsing_inv_mul C (isUnit_det_formMatrix S n 1),
        ← Matrix.mul_assoc, h, Matrix.one_mul],
      fun h => by rw [h, Matrix.mul_nonsing_inv C (isUnit_det_formMatrix S n 1)]⟩
  refine ⟨fun h => h3.1 h.2.1, fun h => ⟨isRTT_one_rat X, h3.2 h, ?_⟩⟩
  rw [mul_eq_one_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact h3.2 h

/-- Value. At `t = 1` the rational points of the quantum groups are the classical groups: a matrix
has the defining intertwiners exactly when it preserves the form, if the series has one, and has
determinant `1`, unless the series is symplectic. -/
theorem forall_classicalIntertwiners_one_iff (S : ClassicalSeries) (n : ℕ)
    (X : Matrix (Fin (S.dim n)) (Fin (S.dim n)) ℚ) :
    (∀ a b, ∀ g ∈ classicalIntertwiners S n (1 : ℚˣ) a b, Intertwines X g) ↔
      (S ≠ .A → X * S.formMatrix n 1 * Xᵀ = S.formMatrix n 1) ∧ (S ≠ .C → X.det = 1) := by
  constructor
  · intro h
    refine ⟨fun hS => (forall_metricIntertwiners_one_iff S n X).1 fun a b g hg =>
      h a b g (Or.inl ⟨Or.inl hS, hg⟩), fun hS => ?_⟩
    have h2 := (intertwines_iff_sum_prod_mul X (Matrix.of fun I _ =>
      ((1 : Matrix (Fin (S.dim n)) (Fin (S.dim n)) ℚ).submatrix I id).det)).1
        (h 0 (S.dim n) _ (Or.inr ⟨hS, rfl, rfl, fun w hw J =>
          (forall_exteriorRelations_one_iff S n (S.dim n) _).2 (fun p hp I => ?_) w hw⟩)) id
    · have h3 := (sum_prod_mul_submatrix X id).symm.trans h2
      rwa [Matrix.of_apply, Matrix.submatrix_id_id, Matrix.det_one, one_mul] at h3
    · have hne : p ≠ ⟨p + 1, hp⟩ := fun h => by simpa using congrArg Fin.val h
      change ((1 : Matrix (Fin (S.dim n)) (Fin (S.dim n)) ℚ).submatrix
        (I ∘ Equiv.swap p ⟨p + 1, hp⟩) id).det = -(submatrix 1 I id).det
      rw [show (1 : Matrix (Fin (S.dim n)) (Fin (S.dim n)) ℚ).submatrix
          (I ∘ Equiv.swap p ⟨p + 1, hp⟩) id =
            (submatrix 1 I id).submatrix (Equiv.swap p ⟨p + 1, hp⟩) id from rfl,
        Matrix.det_permute, Equiv.Perm.sign_swap hne]
      simp
  · rintro ⟨hX, hd⟩ a b g (⟨hS, hg⟩ | ⟨hS, rfl, rfl, hg⟩)
    · by_cases hA : S = .A
      · obtain rfl := hS.resolve_left (not_not_intro hA)
        match a, g, hg with
        | 0, _, hg => exact hg.elim
        | 1, _, hg => exact hg.elim
        | _ + 3, _, hg => exact hg.elim
        | 2, g, hg =>
          rw [Set.mem_singleton_iff.1 hg]
          refine (intertwines_braiding_iff X (S.rMatrix n (1 : ℚˣ))).2 ?_
          rw [rMatrix_one]
          exact isRTT_one_rat X
      · exact (forall_metricIntertwiners_one_iff S n X).2 (hX hA) a b g hg
    · refine (intertwines_iff_sum_prod_mul X g).2 fun I => ?_
      have h2 := eq_mul_det (f := fun I => g I ![])
        ((forall_exteriorRelations_one_iff S n (S.dim n) _).1 fun w hw => hg w hw ![])
      calc ∑ J, (∏ p, X (I p) (J p)) * g J ![]
          = g id ![] * ∑ J : Fin (S.dim n) → Fin (S.dim n), (∏ p, X (I p) (J p)) *
              ((1 : Matrix (Fin (S.dim n)) (Fin (S.dim n)) ℚ).submatrix J id).det := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun J _ => by rw [h2 J]; ring
        _ = g I ![] := by rw [sum_prod_mul_submatrix, hd hS, mul_one, ← h2]

/-- Counterexample. Minus the identity preserves the form of `so_3`, but is no point of the quantum
group at `t = 1`: its determinant is `-1`. -/
theorem not_intertwines_neg_one_so_three :
    ¬ ∀ a b, ∀ g ∈ classicalIntertwiners .B 1 (1 : ℚˣ) a b,
      Intertwines (-1 : Matrix (Fin (ClassicalSeries.B.dim 1)) (Fin (ClassicalSeries.B.dim 1)) ℚ)
        g := by
  rw [forall_classicalIntertwiners_one_iff]
  intro h
  have h1 := h.2 (by decide)
  rw [Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin] at h1
  norm_num [ClassicalSeries.dim] at h1

end One

end Published3.MetricIntertwinersSanity
