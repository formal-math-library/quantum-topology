import Canon.Published.DaggerCategory.ProjectiveMeasurement
import Canon.Models.HilbZ2

/-!
# Tests for projection-valued measures in a dagger category

* The probabilities of the outcomes add up to the squared norm of the state, and a measurement that
  is repeated at once gives the same outcome.
* For finite-dimensional Hilbert spaces, self-adjoint idempotents whose sum is the identity are the
  projections of a measurement.
* The projections to the lines of an orthonormal basis are an example; complementary projections
  along lines that are not orthogonal are none.
-/

namespace Published.DaggerCategory

namespace ProjectiveMeasurementSanity

universe v u

open CategoryTheory

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C]
variable {ι : Type*} [Fintype ι]

/-- Property. The probabilities `ψ† P i ψ` of the outcomes add up to `ψ† ψ`. -/
theorem sum_comp_comp {A I : C} {P : ι → End A} (h : IsProjectionValuedMeasure P) (ψ : I ⟶ A) :
    ∑ i, ψ ≫ P i ≫ ψ† = ψ ≫ ψ† := by
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp]
  have h1 : ∑ i, P i = 𝟙 A := h.complete
  rw [h1, Category.id_comp]

/-- Property. The probability of the outcome `i` is the squared norm of `P i ψ`. -/
theorem comp_comp_eq {A I : C} {P : ι → End A} (h : IsProjectionValuedMeasure P) (ψ : I ⟶ A)
    (i : ι) : ψ ≫ P i ≫ ψ† = (ψ ≫ P i) ≫ (ψ ≫ P i)† := by
  have h1 : P i ≫ P i = P i := h.idem i
  have h2 : (P i)† = P i := h.isSelfAdjointHom i
  rw [DaggerCategory.dagger_comp, h2, Category.assoc, ← Category.assoc (P i), h1]

/-- Property. A measurement repeated at once gives the same outcome: the projection for another
outcome sends the state after the measurement to zero. -/
theorem comp_eq_zero {A I : C} {P : ι → End A} (h : IsProjectionValuedMeasure P) (ψ : I ⟶ A)
    {i j : ι} (hij : i ≠ j) : (ψ ≫ P i) ≫ P j = 0 := by
  have h1 : P i ≫ P j = 0 := h.ortho hij.symm
  rw [Category.assoc, h1, Limits.comp_zero]

/-- Property. A unitary morphism carries measurements to measurements. -/
theorem conj {A B : C} {P : ι → End A} (h : IsProjectionValuedMeasure P) (u : B ⟶ A) [IsUnitary u] :
    IsProjectionValuedMeasure fun i => (u ≫ P i ≫ u† : End B) := by
  have key (i j : ι) : (u ≫ P i ≫ u†) ≫ u ≫ P j ≫ u† = u ≫ (P i ≫ P j) ≫ u† := by
    simp only [Category.assoc, reassoc_of% IsUnitary.dagger_hom_id (f := u)]
  refine ⟨⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩, fun i => ?_⟩
  · have h1 : P i ≫ P i = P i := h.idem i
    exact (key i i).trans (by rw [h1])
  · have h1 : P j ≫ P i = 0 := h.ortho hij
    exact (key j i).trans (by rw [h1, Limits.zero_comp, Limits.comp_zero])
  · have h1 : ∑ i, P i = 𝟙 A := h.complete
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, h1, Category.id_comp,
      IsUnitary.hom_dagger_id]
    rfl
  · have h2 : (P i)† = P i := h.isSelfAdjointHom i
    simp [IsSelfAdjointHom, h2]

/-- Example. The identity alone is the projection of a measurement with one outcome. -/
theorem isProjectionValuedMeasure_one (A : C) :
    IsProjectionValuedMeasure fun _ : Unit => (1 : End A) :=
  ⟨⟨⟨fun _ => mul_one _, fun _ _ h => (h rfl).elim⟩, by simp⟩, fun _ => DaggerCategory.dagger_id A⟩

end General

section HilbertSpaces

open HilbZ2 HMat

/-- For finite-dimensional Hilbert spaces the definition may be shortened: self-adjoint idempotents
whose sum is the identity are the projections of a measurement. -/
theorem isProjectionValuedMeasure_iff {X : HMat} {ι : Type*} [Fintype ι] (P : ι → End X) :
    IsProjectionValuedMeasure P ↔ (∀ i, P i ≫ P i = P i ∧ (P i)† = P i) ∧ ∑ i, P i = 𝟙 X := by
  classical
  refine ⟨fun h => ⟨fun i => ⟨h.idem i, h.isSelfAdjointHom i⟩, h.complete⟩, fun ⟨h, hs⟩ =>
    ⟨⟨⟨fun i => (h i).1, fun j i hij => ?_⟩, hs⟩, fun i => (h i).2⟩⟩
  change P i ≫ P j = 0
  have h1 : ∑ k ∈ Finset.univ.erase i, (P i ≫ P k) ≫ (P i ≫ P k)† = 0 := by
    have h2 (k : ι) : (P i ≫ P k) ≫ (P i ≫ P k)† = P i ≫ P k ≫ P i := by
      rw [DaggerCategory.dagger_comp, (h i).2, (h k).2, Category.assoc, ← Category.assoc (P k),
        (h k).1]
    have h3 : ∑ k, P i ≫ P k ≫ P i = P i := by
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hs, Category.id_comp, (h i).1]
    simp only [h2]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), (h i).1, (h i).1] at h3
    exact add_eq_left.1 h3
  refine HMat.hom_ext fun a b => ?_
  have h4 : ∑ k ∈ Finset.univ.erase i, ∑ c, Complex.normSq ((P i ≫ P k) a c) = 0 := by
    have h5 := congrFun (congrFun h1 a) a
    rw [hom_sum_apply] at h5
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h5
    rw [HMat.comp_apply _ (P i ≫ P k)†, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun c _ => (Complex.mul_conj _).symm
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun c _ =>
    Complex.normSq_nonneg _).1 h4 j (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩)
  exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
    Complex.normSq_nonneg _).1 h5 b (Finset.mem_univ b))

/-- Example. The projections to the lines of an orthonormal basis. -/
theorem isProjectionValuedMeasure_basis (X : HMat) :
    IsProjectionValuedMeasure fun a : X.ι =>
      (ofMat fun b c => if a = b ∧ a = c then 1 else 0 : X ⟶ X) := by
  refine (isProjectionValuedMeasure_iff _).2 ⟨fun a => ⟨?_, ?_⟩, ?_⟩
  · refine HMat.hom_ext fun b c => ?_
    rw [HMat.comp_apply, Finset.sum_eq_single a]
    · by_cases hb : a = b <;> by_cases hc : a = c <;> simp [ofMat, hb, hc]
    · intro x _ hx
      simp [ofMat, hx.symm]
    · simp
  · refine HMat.hom_ext fun b c => ?_
    rw [HMat.dagger_apply]
    by_cases hb : a = b <;> by_cases hc : a = c <;> simp [ofMat, hb, hc]
  · refine HMat.hom_ext fun b c => ?_
    rw [hom_sum_apply, HMat.id_apply]
    simp [ofMat, ite_and]

/-- Non-example. Idempotents that annihilate each other and have the sum `1` need not be the
projections of a measurement, because they may fail to be self-adjoint: for instance the projection
of the plane to the first axis along the diagonal and the one to the diagonal along this axis. -/
theorem exists_not_isProjectionValuedMeasure :
    ∃ P : Fin 2 → End (⟨Fin 2⟩ : HMat),
      CompleteOrthogonalIdempotents P ∧ ¬ IsProjectionValuedMeasure P := by
  let P (k : Fin 2) : End (⟨Fin 2⟩ : HMat) :=
    ofMat fun i j => (![!![1, 0; -1, 0], !![0, 0; 1, 1]] k : Matrix (Fin 2) (Fin 2) ℂ) i j
  have hP (i j : Fin 2) : P j ≫ P i = if i = j then P i else 0 := by
    refine HMat.hom_ext fun a b => ?_
    rw [HMat.comp_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [P, ofMat, Fin.sum_univ_two] <;> rfl
  refine ⟨P, ⟨⟨fun i => (hP i i).trans (if_pos rfl), fun i j hij =>
    (hP i j).trans (if_neg hij)⟩, ?_⟩, fun h => ?_⟩
  · refine HMat.hom_ext fun a b => ?_
    rw [hom_sum_apply, Fin.sum_univ_two]
    refine Eq.trans ?_ (HMat.id_apply _ a b).symm
    fin_cases a <;> fin_cases b <;> simp [P, ofMat]
  · have h1 := congrFun (congrFun (h.isSelfAdjointHom 0) 0) 1
    rw [HMat.dagger_apply] at h1
    simp [P, ofMat] at h1

end HilbertSpaces

end ProjectiveMeasurementSanity

end Published.DaggerCategory
