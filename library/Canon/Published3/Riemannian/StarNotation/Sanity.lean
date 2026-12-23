/-
Tests of Hamilton's star notation.
-/
import Canon.Lemmas.Links3.Riemannian.TensorFrame
import Canon.Published3.Riemannian.StarNotation

/-!
# Tests of Hamilton's star notation

* Contractions: the trace of the metric is the dimension; the full contraction of `A ⊗ B` is the
  inner product of `A` and `B`.
* `A ⊗ B`, `B ⊗ A` and the inner product of `A` and `B` are of the form `A * B`; the notation is
  symmetric in `A` and `B`, closed under linear combinations, permutations of the indices and
  further contractions.
* Hamilton's estimate `|A * B| ≤ c |A| |B|`, with one constant for all points and all times; in
  particular `A * B` vanishes where `A` vanishes.
* The coefficients are constants: neither a function times `A` nor the time times `A` is formed
  from `A` by contraction.
-/

namespace Published3.Riemannian

variable {n : ℕ}

section Contraction

variable {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- Value. The tensor product of two one-forms has the components `α_i β_j`. -/
theorem tensorProduct_oneForm (α β : CovariantTensor n 1) (i j : Fin n) :
    tensorProduct α β ![i, j] y = α ![i] y * β ![j] y := by
  have h : ∀ (γ : CovariantTensor n 1) (I : Fin 1 → Fin n) (i : Fin n), I 0 = i →
      γ I y = γ ![i] y := fun γ I i h =>
    congrArg (γ · y) (funext fun s => by rw [Subsingleton.elim s 0, h]; rfl)
  rw [tensorProduct, h α _ i rfl, h β _ j rfl]

/-- Property. The full contraction of `A ⊗ B` in which each index of `A` is paired with the index of
`B` in the same place is the inner product of `A` and `B`. -/
theorem contraction_tensorProduct {m : ℕ} (A B : CovariantTensor n m) :
    contraction g (finSumFinEquiv.symm.trans (Equiv.emptySum (Fin 0) _).symm) (tensorProduct A B)
      ![] y = tensorInner g A B y := by
  simp only [contraction, tensorProduct, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- Value. The trace of a two-tensor: its two indices are contracted with each other. -/
theorem contraction_two (S : CovariantTensor n 2) :
    contraction g (r := 1) ((finSumFinEquiv (m := 1) (n := 1)).symm.trans
        (Equiv.emptySum (Fin 0) _).symm) S ![] y =
      ∑ i, ∑ j, inverseMetric g y i j * S ![i, j] y := by
  have h : ∀ p q : Fin 1 → Fin n, (fun i => Sum.elim (![] : Fin 0 → Fin n) (Sum.elim p q)
      (((finSumFinEquiv (m := 1) (n := 1)).symm.trans (Equiv.emptySum (Fin 0) _).symm) i)) =
      ![p 0, q 0] := fun p q => by
    funext i
    fin_cases i <;> rfl
  simp only [contraction, h, Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero]
  rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
  rfl

/-- Value. The trace of the metric tensor is the dimension. -/
theorem contraction_metric (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    contraction g (r := 1) ((finSumFinEquiv (m := 1) (n := 1)).symm.trans
        (Equiv.emptySum (Fin 0) _).symm)
      (fun I z => g z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) ![] y =
      n := by
  have hdet : (Matrix.of fun i j => g y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)).det ≠ 0 := (posDef_gram hs hp).det_pos.ne'
  rw [contraction_two]
  have e : ∀ i : Fin n, ∑ j, inverseMetric g y i j * g y (EuclideanSpace.single (![i, j] 0) 1)
      (EuclideanSpace.single (![i, j] 1) 1) = 1 := by
    intro i
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [hs]
    rfl
  rw [Finset.sum_congr rfl fun i _ => e i]
  simp

end Contraction

section Star

variable {T : Type*} {g : T → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {a b k : ℕ} {A : T → CovariantTensor n a} {B : T → CovariantTensor n b}
  {C D : T → CovariantTensor n k}

/-- Example. The tensor product `A ⊗ B` is of the form `A * B`. -/
theorem isStarProduct_self (A : T → CovariantTensor n a) (B : T → CovariantTensor n b) :
    IsStarProduct g A B fun t => tensorProduct (A t) (B t) :=
  isContractionOf_self _

/-- Example. The inner product of two tensors is of the form `A * B`. -/
theorem isStarProduct_inner {m : ℕ} (A B : T → CovariantTensor n m) :
    IsStarProduct g A B fun t (_ : Fin 0 → Fin n) => tensorInner (g t) (A t) (B t) := by
  have h := isContractionOf_contraction (g := g)
    (finSumFinEquiv.symm.trans (Equiv.emptySum (Fin 0) (Fin m ⊕ Fin m)).symm)
    fun t => tensorProduct (A t) (B t)
  have e : (fun t => contraction (g t)
      (finSumFinEquiv.symm.trans (Equiv.emptySum (Fin 0) (Fin m ⊕ Fin m)).symm)
      (tensorProduct (A t) (B t))) =
      fun t (_ : Fin 0 → Fin n) => tensorInner (g t) (A t) (B t) := by
    funext t I y
    rw [Subsingleton.elim I ![], contraction_tensorProduct]
  rwa [e] at h

/-- Property. `B * A` is the same as `A * B`. -/
theorem isStarProduct_comm : IsStarProduct g A B C ↔ IsStarProduct g B A C := by
  have key : ∀ {a b : ℕ} {A : T → CovariantTensor n a} {B : T → CovariantTensor n b},
      IsStarProduct g A B C → IsStarProduct g B A C := by
    intro a b A B h
    refine IsContractionOf.trans ?_ h
    have := isContractionOf_perm (g := g) finAddFlip fun t => tensorProduct (B t) (A t)
    have e : (fun t (I : Fin (a + b) → Fin n) =>
        tensorProduct (B t) (A t) fun i => I (finAddFlip i)) =
        fun t => tensorProduct (A t) (B t) := by
      funext t I y
      simp only [tensorProduct, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]
      exact mul_comm _ _
    rwa [e] at this
  exact ⟨key, key⟩

/-- Property. The tensors of the form `A * B` are closed under linear combinations. -/
theorem isStarProduct_smul_add_smul (c d : ℝ) (hC : IsStarProduct g A B C)
    (hD : IsStarProduct g A B D) : IsStarProduct g A B (c • C + d • D) :=
  IsContractionOf.add (IsContractionOf.smul c hC) (IsContractionOf.smul d hD)

/-- Property. A contraction of a tensor of the form `A * B`, with its indices in any order, is of
the form `A * B`. -/
theorem isStarProduct_contraction {l r : ℕ} (hC : IsStarProduct g A B C)
    (σ : Fin k ≃ Fin l ⊕ Fin r ⊕ Fin r) :
    IsStarProduct g A B fun t => contraction (g t) σ (C t) :=
  IsContractionOf.contraction hC σ

/-- Property. **Hamilton's estimate**: if `C` is of the form `A * B`, then `|C|² ≤ c |A|² |B|²` with
a constant `c` that depends neither on the point nor on the parameter. -/
theorem isStarProduct_estimate (hC : IsStarProduct g A B C) :
    ∃ c : ℝ, ∀ t y, (∀ u v, g t y u v = g t y v u) → (∀ u, u ≠ 0 → 0 < g t y u u) →
      tensorNormSq (g t) (C t) y ≤
        c * tensorNormSq (g t) (A t) y * tensorNormSq (g t) (B t) y :=
  hC.exists_le

/-- Property. A tensor formed from `A` by contraction vanishes where `A` vanishes. -/
theorem isContractionOf_eq_zero (h : IsContractionOf g A C) {t : T}
    {y : EuclideanSpace ℝ (Fin n)} (hA : ∀ I, A t I y = 0) (K : Fin k → Fin n) :
    C t K y = 0 := by
  refine Submodule.span_induction (p := fun C _ => C t K y = 0) ?_ rfl ?_ ?_ h
  · rintro _ ⟨r, σ, rfl⟩
    simp [Riemannian.contraction, hA]
  · intro B C _ _ hB hC
    simp [hB, hC]
  · intro c B _ hB
    simp [hB]

end Star

/-- Non-example. The coefficients do not depend on the parameter: `t` times the constant function
`1` is not formed from that function by contraction. -/
theorem not_isContractionOf_parameter (g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ¬ IsContractionOf (fun _ : ℝ => g) (fun _ (_ : Fin 0 → Fin n) _ => 1)
      fun t (_ : Fin 0 → Fin n) _ => t := by
  intro h
  have key : ∀ C : ℝ → CovariantTensor n 0, IsContractionOf (fun _ : ℝ => g)
      (fun _ (_ : Fin 0 → Fin n) _ => 1) C → C 0 = C 1 := by
    intro C h
    refine Submodule.span_induction (p := fun C _ => C 0 = C 1) ?_ rfl ?_ ?_ h
    · rintro _ ⟨r, σ, rfl⟩
      rfl
    · intro B C _ _ hB hC
      simp [hB, hC]
    · intro c B _ hB
      simp [hB]
  have := congrFun (congrFun (key _ h) ![]) 0
  simp at this

/-- Non-example. The coefficients do not depend on the point: for a constant metric on the line the
coordinate function is not formed from the constant function `1` by contraction. -/
theorem not_isContractionOf_function (B : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :
    ¬ IsContractionOf (fun (_ : Unit) _ => B) (fun _ (_ : Fin 0 → Fin 1) _ => 1)
      fun _ (_ : Fin 0 → Fin 1) y => y 0 := by
  intro h
  have key : ∀ C : Unit → CovariantTensor 1 0, IsContractionOf (fun (_ : Unit) _ => B)
      (fun _ (_ : Fin 0 → Fin 1) _ => 1) C → ∀ t I y z, C t I y = C t I z := by
    intro C h
    refine Submodule.span_induction (p := fun C _ => ∀ t I y z, C t I y = C t I z) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨r, σ, rfl⟩ t I y z
      rfl
    · intro t I y z
      rfl
    · intro B C _ _ hB hC t I y z
      simp [hB t I y z, hC t I y z]
    · intro c B _ hB t I y z
      simp [hB t I y z]
  have := key _ h () ![] 0 (EuclideanSpace.single 0 1)
  simp at this

end Published3.Riemannian
