/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/LinearAlgebra/CliffordAlgebra/Grading.lean
  Copyright (c) 2021 Eric Wieser. Authors: Eric Wieser
-/
import Canon.RingTheory.Bialgebra.FilteredGraded
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.Data.ZMod.Basic

open TensorProduct

namespace FilteredGradedSanity

section Helpers

variable {K A : Type*} [Field K]

/-- The filtration concentrated in degree zero: `A₀ = A` and `Aₙ = 0` for `n ≥ 1`. -/
def trivialFiltration [AddCommGroup A] [Module K A] : DecreasingFiltration K A where
  toFun n := if n = 0 then ⊤ else ⊥
  zero_eq_top := if_pos rfl
  antitone i j h := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- Every vector lies in degree `0` of the trivial filtration. -/
theorem mem_trivialFiltration_zero [AddCommGroup A] [Module K A] (x : A) :
    x ∈ trivialFiltration (K := K) (A := A) 0 := by
  show x ∈ (if (0 : ℕ) = 0 then ⊤ else ⊥ : Submodule K A)
  simp only [↓reduceIte, Submodule.mem_top]

/-- Only `0` lies in a positive degree of the trivial filtration. -/
theorem eq_zero_of_mem_trivialFiltration [AddCommGroup A] [Module K A] {n : ℕ} {x : A}
    (hx : x ∈ trivialFiltration (K := K) (A := A) n) (hn : n ≠ 0) : x = 0 := by
  change x ∈ (if n = 0 then ⊤ else ⊥ : Submodule K A) at hx
  simpa only [hn, ↓reduceIte, Submodule.mem_bot] using hx

/-- The `I`-adic filtration `Aₙ = Iⁿ` of a commutative algebra by an ideal `I`. -/
abbrev adicFiltration [CommRing A] [Algebra K A] (I : Ideal A) : DecreasingFiltration K A where
  toFun n := (I ^ n).restrictScalars K
  zero_eq_top := by simp only [pow_zero, Ideal.one_eq_top, Submodule.restrictScalars_top]
  antitone _ _ h := fun _ hx => Ideal.pow_le_pow_right h hx

/-- Step `1` of the `I`-adic filtration is `I`. -/
theorem mem_adicFiltration_one [CommRing A] [Algebra K A] {I : Ideal A} {a : A} :
    a ∈ adicFiltration (K := K) I 1 ↔ a ∈ I := by
  rw [Submodule.restrictScalars_mem, pow_one]

/-- The functional `a ⊗ b ↦ f a * g b` on `A ⊗ A`. -/
def pairing [AddCommGroup A] [Module K A] (f g : A →ₗ[K] K) : A ⊗[K] A →ₗ[K] K :=
  TensorProduct.lift ((LinearMap.mul K K).compl₁₂ f g)

/-- `pairing f g (a ⊗ b) = f a * g b`. -/
theorem pairing_tmul [AddCommGroup A] [Module K A] (f g : A →ₗ[K] K) (a b : A) :
    pairing f g (a ⊗ₜ b) = f a * g b := by
  simp only [pairing, lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply_apply]

/-- If for every `p + q = n` the functional `f` kills `𝒜 p` or `g` kills `𝒜 q`, then
`a ⊗ b ↦ f a * g b` kills `∑_{p+q=n} 𝒜 p ⊗ 𝒜 q`. -/
theorem tensorAntidiagonal_le_ker [AddCommGroup A] [Module K A] {𝒜 : ℕ → Submodule K A} {n : ℕ}
    (f g : A →ₗ[K] K)
    (h : ∀ p q, p + q = n → (∀ a ∈ 𝒜 p, f a = 0) ∨ (∀ b ∈ 𝒜 q, g b = 0)) :
    Submodule.tensorAntidiagonal 𝒜 n ≤ LinearMap.ker (pairing f g) := by
  refine iSup₂_le fun pq hpq => Submodule.map₂_le.2 fun a ha b hb => ?_
  rw [LinearMap.mem_ker, TensorProduct.mk_apply, pairing_tmul]
  rcases h pq.1 pq.2 hpq with h | h
  · rw [h a ha, zero_mul]
  · rw [h b hb, mul_zero]

/-- The counit is neutral on the left: `∑ ε(a₁) g(a₂) = g(a)`. -/
theorem pairing_counit_comul [AddCommGroup A] [Module K A] [Coalgebra K A] (g : A →ₗ[K] K) (a : A) :
    pairing (Coalgebra.counit (R := K)) g (Coalgebra.comul (R := K) a) = g a := by
  have h : pairing (Coalgebra.counit (R := K)) g = g ∘ₗ (TensorProduct.lid K A).toLinearMap ∘ₗ
      (Coalgebra.counit (R := K) (A := A)).rTensor A :=
    TensorProduct.ext' fun x y => by simp [pairing_tmul]
  rw [h, LinearMap.comp_apply, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp

/-- The counit is neutral on the right: `∑ f(a₁) ε(a₂) = f(a)`. -/
theorem pairing_comul_counit [AddCommGroup A] [Module K A] [Coalgebra K A] (f : A →ₗ[K] K) (a : A) :
    pairing f (Coalgebra.counit (R := K)) (Coalgebra.comul (R := K) a) = f a := by
  have h : pairing f (Coalgebra.counit (R := K)) = f ∘ₗ (TensorProduct.rid K A).toLinearMap ∘ₗ
      (Coalgebra.counit (R := K) (A := A)).lTensor A :=
    TensorProduct.ext' fun x y => by simp [pairing_tmul, mul_comm]
  rw [h, LinearMap.comp_apply, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
  simp

end Helpers

/-- The `I`-adic filtration of a commutative algebra is an algebra filtration. -/
theorem isAlgebraFiltration_adicFiltration {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (I : Ideal A) : (adicFiltration (K := K) I).IsAlgebraFiltration where
  one_mem := by
    show (1 : A) ∈ (I ^ 0).restrictScalars K
    simp only [pow_zero, Ideal.one_eq_top, Submodule.restrictScalars_top, Submodule.mem_top]
  mul_le p q := Submodule.mul_le.2 fun a ha b hb => by
    change a * b ∈ (I ^ (p + q)).restrictScalars K
    rw [Submodule.restrictScalars_mem, pow_add]
    exact Ideal.mul_mem_mul ha hb

/-- The filtration `A₀ = A₁ = K`, `Aₙ = 0` for `n ≥ 2` of the field `K`. -/
def topTopFiltration (K : Type*) [Field K] : DecreasingFiltration K K where
  toFun n := if n ≤ 1 then ⊤ else ⊥
  zero_eq_top := if_pos (Nat.zero_le _)
  antitone i j h := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- An algebra filtration is exactly Mathlib's `SetLike.GradedMonoid` condition on the
filtration: `1 ∈ A₀` and `a ∈ Aᵢ → b ∈ Aⱼ → a * b ∈ A_{i+j}`. -/
theorem isAlgebraFiltration_iff_gradedMonoid {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (F : DecreasingFiltration K A) :
    F.IsAlgebraFiltration ↔ SetLike.GradedMonoid ⇑F :=
  ⟨fun h => { one_mem := h.one_mem
              mul_mem := fun i j _ _ hi hj => h.mul_le i j (Submodule.mul_mem_mul hi hj) },
    fun h => ⟨h.one_mem, fun _ _ => Submodule.mul_le.2 fun _ ha _ hb => h.mul_mem ha hb⟩⟩

/-- `K = A₀ = A₁ ⊋ A₂ = 0` is not an algebra filtration of `K`: `1 · 1 ∉ A₂`. -/
theorem not_isAlgebraFiltration_topTopFiltration (K : Type*) [Field K] :
    ¬ (topTopFiltration K).IsAlgebraFiltration := by
  intro h
  have h1 : (1 : K) ∈ topTopFiltration K 1 := by
    show (1 : K) ∈ (if 1 ≤ 1 then ⊤ else ⊥ : Submodule K K)
    simp only [le_refl, ↓reduceIte, Submodule.mem_top]
  have h2 := h.mul_le 1 1 (Submodule.mul_mem_mul h1 h1)
  change (1 : K) * 1 ∈ (if 1 + 1 ≤ 1 then ⊤ else ⊥ : Submodule K K) at h2
  simp only [Nat.reduceAdd, Nat.not_ofNat_le_one, ↓reduceIte, mul_one, Submodule.mem_bot,
    one_ne_zero] at h2

/-- The filtration concentrated in degree `0` is a coalgebra filtration of every coalgebra. -/
theorem isCoalgebraFiltration_trivialFiltration {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] [Coalgebra K A] : (trivialFiltration (K := K) (A := A)).IsCoalgebraFiltration where
  comul_mem n a ha := by
    by_cases hn : n = 0
    · subst hn
      refine Submodule.mem_iSup_of_mem ((0, 0) : ℕ × ℕ) (Submodule.mem_iSup_of_mem rfl ?_)
      induction Coalgebra.comul (R := K) a using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | tmul x y =>
        exact Submodule.apply_mem_map₂ _ (mem_trivialFiltration_zero x)
          (mem_trivialFiltration_zero y)
      | add x y hx hy => exact add_mem hx hy
    · rw [eq_zero_of_mem_trivialFiltration ha hn, map_zero]
      exact zero_mem _

/-- The filtration concentrated in degree `0` is a bialgebra filtration of every bialgebra. -/
theorem isBialgebraFiltration_trivialFiltration {K A : Type*} [Field K] [Ring A]
    [Bialgebra K A] : (trivialFiltration (K := K) (A := A)).IsBialgebraFiltration where
  isAlgebraFiltration :=
    { one_mem := mem_trivialFiltration_zero _
      mul_le := fun p q => Submodule.mul_le.2 fun a ha b hb => by
        by_cases hp : p = 0
        · by_cases hq : q = 0
          · subst hp hq
            exact mem_trivialFiltration_zero _
          · rw [eq_zero_of_mem_trivialFiltration hb hq, mul_zero]
            exact zero_mem _
        · rw [eq_zero_of_mem_trivialFiltration ha hp, zero_mul]
          exact zero_mem _ }
  isCoalgebraFiltration := isCoalgebraFiltration_trivialFiltration

/-- Evaluation `ℚ[ℕ] → ℚ` at `X = -1`. -/
noncomputable def evalNegOne : AddMonoidAlgebra ℚ ℕ →ₐ[ℚ] ℚ :=
  AddMonoidAlgebra.lift ℚ ℚ ℕ (powersHom ℚ (-1))

/-- Evaluation at `-1` on a monomial. -/
theorem evalNegOne_single (n : ℕ) (r : ℚ) :
    evalNegOne (AddMonoidAlgebra.single n r) = r * (-1) ^ n := by
  simp only [evalNegOne, AddMonoidAlgebra.lift_single, powersHom_apply, toAdd_ofAdd, smul_eq_mul]

/-- The `(1 + X)`-adic filtration of the bialgebra `ℚ[ℕ]` (with `X` group-like) is not a
coalgebra filtration: `δ(1 + X) = 1 ⊗ 1 + X ⊗ X ∉ A ⊗ (1 + X) + (1 + X) ⊗ A`. -/
theorem not_isCoalgebraFiltration_adicFiltration_evalNegOne :
    ¬ (adicFiltration (K := ℚ) (RingHom.ker evalNegOne)).IsCoalgebraFiltration := by
  intro h
  set y : AddMonoidAlgebra ℚ ℕ := AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1
  have hy : y ∈ adicFiltration (K := ℚ) (RingHom.ker evalNegOne) 1 := by
    change y ∈ (RingHom.ker evalNegOne ^ 1).restrictScalars ℚ
    rw [Submodule.restrictScalars_mem, pow_one, RingHom.mem_ker, map_add, evalNegOne_single,
      evalNegOne_single]
    simp only [pow_zero, pow_one, one_mul, add_neg_cancel]
  have hker := tensorAntidiagonal_le_ker evalNegOne.toLinearMap evalNegOne.toLinearMap ?_
    (h.comul_mem 1 y hy)
  · rw [LinearMap.mem_ker, map_add, AddMonoidAlgebra.comul_single,
      AddMonoidAlgebra.comul_single] at hker
    simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, map_add, pairing_tmul,
      AlgHom.toLinearMap_apply] at hker
    norm_num [evalNegOne_single] at hker
  · intro p q hpq
    have hI : ∀ a ∈ adicFiltration (K := ℚ) (RingHom.ker evalNegOne) 1,
        evalNegOne.toLinearMap a = 0 := fun a ha => by
      change a ∈ (RingHom.ker evalNegOne ^ 1).restrictScalars ℚ at ha
      rwa [Submodule.restrictScalars_mem, pow_one, RingHom.mem_ker] at ha
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
    · exact Or.inr hI
    · exact Or.inl hI

/-- The `(1 + X)`-adic filtration of `ℚ[ℕ]` is an algebra filtration but not a bialgebra
filtration. -/
theorem adicFiltration_evalNegOne_algebra_not_bialgebra :
    (adicFiltration (K := ℚ) (RingHom.ker evalNegOne)).IsAlgebraFiltration ∧
      ¬ (adicFiltration (K := ℚ) (RingHom.ker evalNegOne)).IsBialgebraFiltration :=
  ⟨isAlgebraFiltration_adicFiltration _, fun h =>
    not_isCoalgebraFiltration_adicFiltration_evalNegOne h.isCoalgebraFiltration⟩

/-- Evaluation `ℚ[ℕ] → ℚ` at `X = 2`. -/
noncomputable def evalTwo : AddMonoidAlgebra ℚ ℕ →ₐ[ℚ] ℚ :=
  AddMonoidAlgebra.lift ℚ ℚ ℕ (powersHom ℚ 2)

/-- Evaluation at `2` on a monomial. -/
theorem evalTwo_single (n : ℕ) (r : ℚ) : evalTwo (AddMonoidAlgebra.single n r) = r * 2 ^ n := by
  simp only [evalTwo, AddMonoidAlgebra.lift_single, powersHom_apply, toAdd_ofAdd, smul_eq_mul]

/-- Let `I` consist of the elements of `ℚ[ℕ]`, with `X` group-like, that vanish at `1` and at `2`.
The `I`-adic filtration is no coalgebra filtration, though the counit, the value at `1`, vanishes on
`I`: the coproduct of `2 - 3 X + X²` is `6` at `(2, 2)`. -/
theorem not_isCoalgebraFiltration_adicFiltration_evalTwo :
    ¬ (adicFiltration (K := ℚ) (RingHom.ker (Bialgebra.counitAlgHom ℚ (AddMonoidAlgebra ℚ ℕ)) ⊓
      RingHom.ker evalTwo)).IsCoalgebraFiltration := by
  intro h
  set y : AddMonoidAlgebra ℚ ℕ := AddMonoidAlgebra.single 0 2 - AddMonoidAlgebra.single 1 3 +
    AddMonoidAlgebra.single 2 1
  have hy : y ∈ adicFiltration (K := ℚ) (RingHom.ker
      (Bialgebra.counitAlgHom ℚ (AddMonoidAlgebra ℚ ℕ)) ⊓ RingHom.ker evalTwo) 1 := by
    rw [mem_adicFiltration_one, Ideal.mem_inf, RingHom.mem_ker, RingHom.mem_ker]
    constructor
    · simp only [y, map_add, map_sub, Bialgebra.counitAlgHom_apply, AddMonoidAlgebra.counit_single,
        CommSemiring.counit_apply]
      norm_num
    · simp only [y, map_add, map_sub, evalTwo_single]
      norm_num
  have hker := tensorAntidiagonal_le_ker evalTwo.toLinearMap evalTwo.toLinearMap ?_
    (h.comul_mem 1 y hy)
  · rw [LinearMap.mem_ker, map_add, map_sub, AddMonoidAlgebra.comul_single,
      AddMonoidAlgebra.comul_single, AddMonoidAlgebra.comul_single] at hker
    simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, map_add, map_sub, pairing_tmul,
      AlgHom.toLinearMap_apply, AddMonoidAlgebra.lsingle_apply, evalTwo_single] at hker
    norm_num at hker
  · intro p q hpq
    have hI : ∀ a ∈ adicFiltration (K := ℚ) (RingHom.ker
        (Bialgebra.counitAlgHom ℚ (AddMonoidAlgebra ℚ ℕ)) ⊓ RingHom.ker evalTwo) 1,
        evalTwo.toLinearMap a = 0 := fun a ha => (mem_adicFiltration_one.1 ha).2
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
    · exact Or.inr hI
    · exact Or.inl hI

section Graded

variable (K : Type*) [Field K]

/-- In the grading concentrated in degree `0`, the positive degrees are `0`. -/
theorem eq_zero_of_mem_gradeBy_zero {n : ℕ} (hn : n ≠ 0) {a : AddMonoidAlgebra K ℕ}
    (ha : a ∈ AddMonoidAlgebra.gradeBy K (⇑(0 : ℕ →+ ℕ)) n) : a = 0 := by
  have hc : a.coeff = 0 := Finsupp.support_eq_empty.1
    (Finset.eq_empty_of_forall_notMem fun m hm =>
      hn (by simpa only [AddMonoidHom.zero_apply] using (ha m hm).symm))
  rw [← AddMonoidAlgebra.coeff_inj, hc]
  simp only [AddMonoidAlgebra.coeff_zero]

/-- The bialgebra `K[ℕ]` graded with everything in degree `0`. -/
@[instance_reducible]
noncomputable def gradedBialgebraGradeByZero :
    GradedBialgebra (AddMonoidAlgebra.gradeBy K (⇑(0 : ℕ →+ ℕ))) where
  toGradedRing := inferInstance
  comul_mem n a ha := by
    by_cases hn : n = 0
    · subst hn
      refine Submodule.mem_iSup_of_mem ((0, 0) : ℕ × ℕ) (Submodule.mem_iSup_of_mem rfl ?_)
      induction Coalgebra.comul (R := K) a using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | tmul x y =>
        exact Submodule.apply_mem_map₂ _ (fun m _ => rfl) (fun m _ => rfl)
      | add x y hx hy => exact add_mem hx hy
    · rw [eq_zero_of_mem_gradeBy_zero K hn ha, map_zero]
      exact zero_mem _
  counit_eq_zero k hk a ha := by
    rw [eq_zero_of_mem_gradeBy_zero K hk ha, map_zero]

/-- `K[ℕ]` with the grading concentrated in degree `0` is a graded coalgebra; its counit is
nonzero on degree `0`. -/
theorem nonempty_gradedCoalgebra_gradeByZero :
    Nonempty (GradedCoalgebra (AddMonoidAlgebra.gradeBy K (⇑(0 : ℕ →+ ℕ)))) ∧
      Coalgebra.counit (R := K) (1 : AddMonoidAlgebra K ℕ) ≠ 0 :=
  ⟨⟨(gradedBialgebraGradeByZero K).toGradedCoalgebra⟩, by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.counit_single]
    simp only [CommSemiring.counit_apply, ne_eq, one_ne_zero, not_false_eq_true]⟩

/-- `K[ℕ]` with the grading concentrated in degree `0` is a graded bialgebra. -/
theorem nonempty_gradedBialgebra_gradeByZero :
    Nonempty (GradedBialgebra (AddMonoidAlgebra.gradeBy K (⇑(0 : ℕ →+ ℕ)))) :=
  ⟨gradedBialgebraGradeByZero K⟩

/-- The coefficient of `X` as a functional on `K[ℕ]`. -/
noncomputable def coeffOne : AddMonoidAlgebra K ℕ →ₗ[K] K :=
  Finsupp.lapply 1 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- `coeffOne` reads off the coefficient of `X`. -/
theorem coeffOne_apply (a : AddMonoidAlgebra K ℕ) : coeffOne K a = a.coeff 1 := rfl

/-- The degree grading of `K[ℕ]` with `X` group-like is not a coalgebra grading:
`δ X = X ⊗ X` has degree `2`, not `1`. -/
theorem isEmpty_gradedCoalgebra_grade :
    IsEmpty (GradedCoalgebra (AddMonoidAlgebra.grade K : ℕ → Submodule K (AddMonoidAlgebra K ℕ))) :=
  ⟨fun h => by
    have hX := h.comul_mem 1 (AddMonoidAlgebra.single 1 1) (AddMonoidAlgebra.single_mem_grade 1 1)
    have h0 : ∀ a ∈ AddMonoidAlgebra.grade K (0 : ℕ), coeffOne K a = 0 := fun a ha => by
      rw [coeffOne_apply, ← Finsupp.notMem_support_iff]
      intro h1
      simpa only [Finset.mem_singleton, one_ne_zero] using
        (AddMonoidAlgebra.mem_grade_iff K 0 a).1 ha h1
    have hker := tensorAntidiagonal_le_ker (coeffOne K) (coeffOne K) ?_ hX
    · rw [LinearMap.mem_ker, AddMonoidAlgebra.comul_single] at hker
      simp only [CommSemiring.comul_apply, map_tmul, AddMonoidAlgebra.lsingle_apply,
        pairing_tmul, coeffOne_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
        mul_one, one_ne_zero] at hker
    · intro p q hpq
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
      · exact Or.inl h0
      · exact Or.inr h0⟩

/-- The degree grading of `K[ℕ]` is a graded algebra (Mathlib) but not a graded bialgebra. -/
theorem gradedAlgebra_grade_not_gradedBialgebra :
    Nonempty (GradedAlgebra (AddMonoidAlgebra.grade K : ℕ → Submodule K (AddMonoidAlgebra K ℕ))) ∧
      IsEmpty
        (GradedBialgebra (AddMonoidAlgebra.grade K : ℕ → Submodule K (AddMonoidAlgebra K ℕ))) :=
  ⟨⟨inferInstance⟩, ⟨fun h => (isEmpty_gradedCoalgebra_grade K).false h.toGradedCoalgebra⟩⟩

end Graded

section Inhabitants

/-- The monomials `Xᵐ = single m 1` of degree `m ≥ n` in `ℚ[ℕ]`. -/
def monomialsFrom (n : ℕ) : Set (AddMonoidAlgebra ℚ ℕ) :=
  (fun m : ℕ => AddMonoidAlgebra.single m (1 : ℚ)) '' {m | n ≤ m}

/-- Every element of `ℚ[ℕ]` is a combination of monomials: `A₀ = A`. -/
theorem mem_span_monomialsFrom_zero (a : AddMonoidAlgebra ℚ ℕ) :
    a ∈ Submodule.span ℚ (monomialsFrom 0) := by
  induction a using AddMonoidAlgebra.induction_on with
  | of m =>
    rw [AddMonoidAlgebra.of_apply]
    exact Submodule.subset_span ⟨_, Nat.zero_le _, rfl⟩
  | add f g hf hg => exact add_mem hf hg
  | smul r f hf => exact Submodule.smul_mem _ r hf

/-- The `X`-adic filtration `Aₙ = span {Xᵐ | m ≥ n} = Xⁿ ℚ[X]` of the monoid bialgebra
`ℚ[ℕ]` (`X` group-like). This example is not taken from the source: Chmutov–Duzhin–Mostovoy,
pp. 476–478, give no specific filtered bialgebra. -/
noncomputable def xAdicFiltrationRat : DecreasingFiltration ℚ (AddMonoidAlgebra ℚ ℕ) where
  toFun n := Submodule.span ℚ (monomialsFrom n)
  zero_eq_top := eq_top_iff.2 fun a _ => mem_span_monomialsFrom_zero a
  antitone _ _ h := Submodule.span_mono fun _ ⟨m, hm, e⟩ => ⟨m, le_trans h hm, e⟩

/-- `Xᵐ ∈ Aₙ` for `m ≥ n`. -/
theorem single_mem_xAdicFiltrationRat {n m : ℕ} (h : n ≤ m) :
    AddMonoidAlgebra.single m (1 : ℚ) ∈ xAdicFiltrationRat n :=
  Submodule.subset_span ⟨m, h, rfl⟩

/-- The `X`-adic filtration is an algebra filtration: `1 = X⁰ ∈ A₀` and `Xᵃ Xᵇ = Xᵃ⁺ᵇ`. -/
theorem isAlgebraFiltration_xAdicFiltrationRat : xAdicFiltrationRat.IsAlgebraFiltration where
  one_mem := by
    rw [AddMonoidAlgebra.one_def]
    exact single_mem_xAdicFiltrationRat le_rfl
  mul_le p q := by
    change Submodule.span ℚ (monomialsFrom p) * Submodule.span ℚ (monomialsFrom q) ≤
      Submodule.span ℚ (monomialsFrom (p + q))
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a + b, Nat.add_le_add ha hb, ?_⟩
    show AddMonoidAlgebra.single (a + b) (1 : ℚ) =
      AddMonoidAlgebra.single a (1 : ℚ) * AddMonoidAlgebra.single b 1
    rw [AddMonoidAlgebra.single_mul_single, mul_one]

/-- The example of the source: the `X`-adic filtration of `ℚ[ℕ]`, with `X` group-like, is a coalgebra
filtration, as `δ(Xᵐ) = Xᵐ ⊗ Xᵐ ∈ Aₙ ⊗ A₀` for `m ≥ n`. -/
theorem isCoalgebraFiltration_xAdicFiltrationRat : xAdicFiltrationRat.IsCoalgebraFiltration where
  comul_mem n a ha := by
    have h : Submodule.span ℚ (monomialsFrom n) ≤
        (Submodule.tensorAntidiagonal (⇑xAdicFiltrationRat) n).comap
          (Coalgebra.comul (R := ℚ) (A := AddMonoidAlgebra ℚ ℕ)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨m, hm, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, AddMonoidAlgebra.comul_single]
      simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply]
      refine Submodule.mem_iSup_of_mem ((n, 0) : ℕ × ℕ) (Submodule.mem_iSup_of_mem rfl ?_)
      exact Submodule.apply_mem_map₂ _ (single_mem_xAdicFiltrationRat hm)
        (single_mem_xAdicFiltrationRat (Nat.zero_le m))
    exact h ha

/-- The example of the source: the `X`-adic filtration of the monoid bialgebra `ℚ[ℕ]`, with `X`
group-like, is a bialgebra filtration. -/
theorem isBialgebraFiltration_xAdicFiltrationRat : xAdicFiltrationRat.IsBialgebraFiltration :=
  ⟨isAlgebraFiltration_xAdicFiltrationRat, isCoalgebraFiltration_xAdicFiltrationRat⟩

/-- Nothing is asked of the counit: it vanishes on no step of the `X`-adic filtration, a bialgebra
filtration, as `Xⁿ ∈ Aₙ` and `ε(Xⁿ) = 1`. -/
theorem exists_counit_eq_one_xAdicFiltrationRat (n : ℕ) :
    ∃ a ∈ xAdicFiltrationRat n, Coalgebra.counit (R := ℚ) a = 1 :=
  ⟨_, single_mem_xAdicFiltrationRat le_rfl, by
    rw [AddMonoidAlgebra.counit_single, CommSemiring.counit_apply]⟩

/-- The coefficient of `X⁰ = 1` as a functional on `ℚ[ℕ]`. -/
noncomputable def coeffZeroRat : AddMonoidAlgebra ℚ ℕ →ₗ[ℚ] ℚ :=
  Finsupp.lapply 0 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- The `X`-adic filtration is not constant: `1 ∉ A₁`, so `A₁ ≠ A₀`. The filtration concentrated
in degree `0` passes this check too. -/
theorem one_notMem_xAdicFiltrationRat_one : (1 : AddMonoidAlgebra ℚ ℕ) ∉ xAdicFiltrationRat 1 := by
  intro h
  have hle : Submodule.span ℚ (monomialsFrom 1) ≤ LinearMap.ker coeffZeroRat := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    show (AddMonoidAlgebra.single m (1 : ℚ)).coeff 0 = 0
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Nat.one_le_iff_ne_zero.1 hm)]
  have h0 := hle h
  rw [LinearMap.mem_ker, AddMonoidAlgebra.one_def] at h0
  change (AddMonoidAlgebra.single 0 (1 : ℚ)).coeff 0 = 0 at h0
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
  exact one_ne_zero h0

/-- The coefficient of `Xⁿ` as a functional on `ℚ[ℕ]`. -/
noncomputable def coeffRat (n : ℕ) : AddMonoidAlgebra ℚ ℕ →ₗ[ℚ] ℚ :=
  Finsupp.lapply n ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- The `X`-adic filtration is strictly decreasing at every step: `Xⁿ ∈ Aₙ` and `Xⁿ ∉ Aₙ₊₁`.
The filtration concentrated in degree `0` fails this at `n = 1`, a constant filtration at every
`n`. -/
theorem xAdicFiltrationRat_strict (n : ℕ) :
    AddMonoidAlgebra.single n (1 : ℚ) ∈ xAdicFiltrationRat n ∧
      AddMonoidAlgebra.single n (1 : ℚ) ∉ xAdicFiltrationRat (n + 1) := by
  refine ⟨single_mem_xAdicFiltrationRat le_rfl, fun h => ?_⟩
  have hle : Submodule.span ℚ (monomialsFrom (n + 1)) ≤ LinearMap.ker (coeffRat n) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    show (AddMonoidAlgebra.single m (1 : ℚ)).coeff n = 0
    have hm' : n + 1 ≤ m := hm
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by omega)]
  have h0 := hle h
  rw [LinearMap.mem_ker] at h0
  change (AddMonoidAlgebra.single n (1 : ℚ)).coeff n = 0 at h0
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
  exact one_ne_zero h0

/-- The unit clause of a filtered algebra holds of every decreasing filtration, because
`A₀ = A`; only the product clause `Aₚ A_q ⊆ A_{p+q}` can fail. -/
theorem one_mem_zero_of_decreasingFiltration {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (F : DecreasingFiltration K A) : (1 : A) ∈ F 0 := by
  rw [F.zero_eq_top]
  exact Submodule.mem_top

/-- The coproduct of the `X`-adic filtration uses only the summand `Aₙ ⊗ A₀`: every `a ∈ Aₙ` has
`δ a ∈ Aₙ ⊗ A₀`, because `Aₙ` is spanned by the group-like monomials `Xᵐ`, `m ≥ n`. -/
theorem comul_mem_xAdicFiltrationRat_tensor_zero (n : ℕ) :
    ∀ a ∈ xAdicFiltrationRat n, Coalgebra.comul (R := ℚ) a ∈
      Submodule.map₂ (TensorProduct.mk ℚ (AddMonoidAlgebra ℚ ℕ) (AddMonoidAlgebra ℚ ℕ))
        (xAdicFiltrationRat n) (xAdicFiltrationRat 0) := by
  intro a ha
  have h : Submodule.span ℚ (monomialsFrom n) ≤
      (Submodule.map₂ (TensorProduct.mk ℚ (AddMonoidAlgebra ℚ ℕ) (AddMonoidAlgebra ℚ ℕ))
        (xAdicFiltrationRat n) (xAdicFiltrationRat 0)).comap
        (Coalgebra.comul (R := ℚ) (A := AddMonoidAlgebra ℚ ℕ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AddMonoidAlgebra.comul_single]
    simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply]
    exact Submodule.apply_mem_map₂ _ (single_mem_xAdicFiltrationRat hm)
      (single_mem_xAdicFiltrationRat (Nat.zero_le m))
  exact h ha

/-- The product law of the `X`-adic filtration holds with equality: `Aₚ A_q = A_{p+q}`. -/
theorem xAdicFiltrationRat_mul_eq (p q : ℕ) :
    xAdicFiltrationRat p * xAdicFiltrationRat q = xAdicFiltrationRat (p + q) := by
  refine le_antisymm (isAlgebraFiltration_xAdicFiltrationRat.mul_le p q) ?_
  change Submodule.span ℚ (monomialsFrom (p + q)) ≤
    Submodule.span ℚ (monomialsFrom p) * Submodule.span ℚ (monomialsFrom q)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm' : p + q ≤ m := hm
  have he : AddMonoidAlgebra.single m (1 : ℚ) =
      AddMonoidAlgebra.single p (1 : ℚ) * AddMonoidAlgebra.single (m - p) 1 := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one, Nat.add_sub_cancel' (by omega)]
  rw [SetLike.mem_coe]
  dsimp only
  rw [he]
  exact Submodule.mul_mem_mul (single_mem_xAdicFiltrationRat le_rfl)
    (single_mem_xAdicFiltrationRat (by omega))

/-- Identification: the `X`-adic filtration is the canonical decreasing filtration
`Aₙ = ⊕_{i ≥ n} ℚ Xⁱ` of the degree grading of `ℚ[ℕ]`. -/
theorem xAdicFiltrationRat_eq_canonicalDecreasingFiltration (n : ℕ) :
    xAdicFiltrationRat n = DirectSum.canonicalDecreasingFiltration
      (AddMonoidAlgebra.grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ)) n := by
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup₂_le fun i hi b hb => ?_)
  · rintro _ ⟨m, hm, rfl⟩
    exact Submodule.mem_iSup_of_mem m
      (Submodule.mem_iSup_of_mem hm (AddMonoidAlgebra.single_mem_grade m 1))
  · obtain ⟨c, rfl⟩ := (AddMonoidAlgebra.mem_grade_iff' ℚ i b).1 hb
    rw [AddMonoidAlgebra.lsingle_apply, ← mul_one c, ← smul_eq_mul,
      ← AddMonoidAlgebra.smul_single]
    exact Submodule.smul_mem _ c (single_mem_xAdicFiltrationRat hi)

end Inhabitants

section Floor

/-- The filtration `ℚ = A₀ = A₁ ⊋ A₂ = 0` of the field `ℚ` is a filtration by ideals but not an
algebra filtration: `1 · 1 ∈ A₁ A₁` but `1 ∉ A₂`. It catches a product law weakened to
`Aₚ A_q ⊆ A_{max p q}` (each `Aₙ` an ideal), which this filtration satisfies.
Catalogue: qt-def-filtered-algebra. -/
theorem not_isAlgebraFiltration_ratTopTop :
    ¬ DecreasingFiltration.IsAlgebraFiltration
      ({ toFun := fun n => if n ≤ 1 then ⊤ else ⊥
         zero_eq_top := if_pos (Nat.zero_le 1)
         antitone := fun i j h => by
           show (if j ≤ 1 then (⊤ : Submodule ℚ ℚ) else ⊥) ≤ if i ≤ 1 then ⊤ else ⊥
           by_cases hj : j ≤ 1
           · rw [if_pos hj, if_pos (h.trans hj)]
           · rw [if_neg hj]
             exact bot_le } : DecreasingFiltration ℚ ℚ) :=
  not_isAlgebraFiltration_topTopFiltration ℚ

/-- The `(1 + X)`-adic filtration `Aₙ = Iⁿ`, `I = ker (X ↦ -1)`, of the monoid bialgebra `ℚ[ℕ]`
(`X` group-like) is an algebra filtration but not a coalgebra filtration, hence not a bialgebra
filtration. It catches a filtered bialgebra that asks only for the algebra condition.
Catalogue: qt-def-filtered-bialgebra. -/
theorem not_isBialgebraFiltration_onePlusXAdic :
    ¬ DecreasingFiltration.IsBialgebraFiltration
      ({ toFun := fun n =>
           (RingHom.ker (AddMonoidAlgebra.lift ℚ ℚ ℕ (powersHom ℚ (-1))) ^ n).restrictScalars ℚ
         zero_eq_top := by
           simp only [pow_zero, Ideal.one_eq_top, Submodule.restrictScalars_top]
         antitone := fun _ _ h _ hx => Ideal.pow_le_pow_right h hx } :
        DecreasingFiltration ℚ (AddMonoidAlgebra ℚ ℕ)) :=
  adicFiltration_evalNegOne_algebra_not_bialgebra.2

/-- The steps `A ⊇ V ⊇ V ⊇ ⋯` of the monoid bialgebra `ℚ[ℕ]`, with `X` group-like and `V` spanned by
`1 - X`, form a coalgebra filtration, since `δ(1 - X) = (1 - X) ⊗ 1 + X ⊗ (1 - X)` and `ε(1 - X) = 0`,
but no bialgebra filtration: `X (1 - X)` does not lie in `V`. -/
theorem not_isBialgebraFiltration_oneSubX :
    ¬ DecreasingFiltration.IsBialgebraFiltration
      ({ toFun := fun n => if n = 0 then ⊤ else Submodule.span ℚ {1 - AddMonoidAlgebra.single 1 1}
         zero_eq_top := if_pos rfl
         antitone := fun i j h => by
           by_cases hi : i = 0
           · simp only [hi, ↓reduceIte, le_top]
           · simp only [hi, show j ≠ 0 by omega, ↓reduceIte, le_refl] } :
        DecreasingFiltration ℚ (AddMonoidAlgebra ℚ ℕ)) := fun h => by
  set v : AddMonoidAlgebra ℚ ℕ := 1 - AddMonoidAlgebra.single 1 1 with hv
  have h1 : AddMonoidAlgebra.single 1 1 * v ∈ Submodule.span ℚ {v} :=
    h.isAlgebraFiltration.mul_le 0 1
      (Submodule.mul_mem_mul Submodule.mem_top (Submodule.mem_span_singleton_self v))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have h2 := congrArg (fun a => a.coeff 0) hc
  have h3 := congrArg (fun a => a.coeff 1) hc
  simp [hv, mul_sub, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_mul_single] at h2 h3
  simp [h2] at h3

/-- The `I`-adic filtration of the monoid bialgebra `ℚ[ℕ]` (`X` group-like), for the ideal `I` of the
elements that vanish at `1` and at `2`, is no coalgebra filtration, though the counit vanishes on `I`.
It catches a filtered coalgebra without a condition on the coproduct, and the inclusion turned over,
`δ⁻¹(∑_{p+q=n} Aₚ ⊗ A_q) ⊆ Aₙ`, which holds wherever the counit vanishes on `A₁`. -/
theorem not_isCoalgebraFiltration_oneTwoAdic :
    ¬ DecreasingFiltration.IsCoalgebraFiltration
      ({ toFun := fun n => ((RingHom.ker (Bialgebra.counitAlgHom ℚ (AddMonoidAlgebra ℚ ℕ)) ⊓
           RingHom.ker (AddMonoidAlgebra.lift ℚ ℚ ℕ (powersHom ℚ 2))) ^ n).restrictScalars ℚ
         zero_eq_top := by
           simp only [pow_zero, Ideal.one_eq_top, Submodule.restrictScalars_top]
         antitone := fun _ _ h _ hx => Ideal.pow_le_pow_right h hx } :
        DecreasingFiltration ℚ (AddMonoidAlgebra ℚ ℕ)) :=
  not_isCoalgebraFiltration_adicFiltration_evalTwo

/-- The canonical decreasing filtration `Aₙ = ⊕_{i ≥ n} ℚ Xⁱ` of the degree grading of the monoid
bialgebra `ℚ[ℕ]`, with `X` group-like, is a coalgebra filtration: `δ(c Xⁱ) = c Xⁱ ⊗ Xⁱ ∈ Aₙ ⊗ A₀` for
`i ≥ n`. It catches a filtered coalgebra whose counit has to vanish on `A₁`, as the counit of `X` is
`1`, and the inclusion turned over, as `δ X` lies in degree `2` and `X ∉ A₂`. -/
theorem isCoalgebraFiltration_canonicalDecreasingFiltration_grade :
    DecreasingFiltration.IsCoalgebraFiltration (DirectSum.canonicalDecreasingFiltration
      (AddMonoidAlgebra.grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ))) := by
  have h : ⇑(DirectSum.canonicalDecreasingFiltration
      (AddMonoidAlgebra.grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ))) = ⇑xAdicFiltrationRat :=
    funext fun n => (xAdicFiltrationRat_eq_canonicalDecreasingFiltration n).symm
  refine ⟨fun n a ha => ?_⟩
  rw [h] at ha ⊢
  exact isCoalgebraFiltration_xAdicFiltrationRat.comul_mem n a ha

/-- The degree grading of the monoid bialgebra `ℚ[ℕ]` (`X` group-like) is a graded algebra but
admits no graded bialgebra structure (`δ X = X ⊗ X` has degree `2`). It catches a graded
bialgebra that asks only for the algebra grading.
Catalogue: qt-def-graded-bialgebra. -/
theorem isEmpty_gradedBialgebra_grade_rat :
    IsEmpty (GradedBialgebra (AddMonoidAlgebra.grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ))) :=
  (gradedAlgebra_grade_not_gradedBialgebra ℚ).2

end Floor

namespace Prep

section Antidiagonal

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- A pure tensor `a ⊗ b` with `a ∈ 𝒜 p`, `b ∈ 𝒜 q`, `p + q = n` lies in `∑_{p+q=n} 𝒜 p ⊗ 𝒜 q`. -/
theorem tmul_mem_tensorAntidiagonal {𝒜 : ℕ → Submodule K A} {p q n : ℕ} (h : p + q = n)
    {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    a ⊗ₜ[K] b ∈ Submodule.tensorAntidiagonal 𝒜 n :=
  Submodule.mem_iSup_of_mem ((p, q) : ℕ × ℕ)
    (Submodule.mem_iSup_of_mem h (Submodule.apply_mem_map₂ _ ha hb))

/-- The pure tensors spanning `∑_{p+q=n} 𝒜 p ⊗ 𝒜 q`. -/
def antidiagonalTensors (𝒜 : ℕ → Submodule K A) (n : ℕ) : Set (A ⊗[K] A) :=
  {x | ∃ p q a b, p + q = n ∧ a ∈ 𝒜 p ∧ b ∈ 𝒜 q ∧ x = a ⊗ₜ[K] b}

/-- `∑_{p+q=n} 𝒜 p ⊗ 𝒜 q` is spanned by its pure tensors. -/
theorem tensorAntidiagonal_eq_span (𝒜 : ℕ → Submodule K A) (n : ℕ) :
    Submodule.tensorAntidiagonal 𝒜 n = Submodule.span K (antidiagonalTensors 𝒜 n) := by
  apply le_antisymm
  · refine iSup₂_le fun pq hpq => Submodule.map₂_le.2 fun a ha b hb => ?_
    exact Submodule.subset_span ⟨pq.1, pq.2, a, b, hpq, ha, hb, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨p, q, a, b, h, ha, hb, rfl⟩
    exact tmul_mem_tensorAntidiagonal h ha hb

/-- For a multiplicative family, `∑_{p+q=m} ⊗ · ∑_{p+q=k} ⊗ ⊆ ∑_{p+q=m+k} ⊗`. -/
theorem tensorAntidiagonal_mul_le {𝒜 : ℕ → Submodule K A}
    (h𝒜 : ∀ p q, 𝒜 p * 𝒜 q ≤ 𝒜 (p + q)) (m k : ℕ) :
    Submodule.tensorAntidiagonal 𝒜 m * Submodule.tensorAntidiagonal 𝒜 k ≤
      Submodule.tensorAntidiagonal 𝒜 (m + k) := by
  rw [tensorAntidiagonal_eq_span, tensorAntidiagonal_eq_span, Submodule.span_mul_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨p, q, a, b, h, ha, hb, rfl⟩, _, ⟨r, s, c, d, h', hc, hd, rfl⟩, rfl⟩
  dsimp only
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  exact tmul_mem_tensorAntidiagonal (by omega : (p + r) + (q + s) = m + k)
    (h𝒜 p r (Submodule.mul_mem_mul ha hc)) (h𝒜 q s (Submodule.mul_mem_mul hb hd))

end Antidiagonal

section Symmetric

open scoped DirectSum

variable (K M : Type*) [Field K] [AddCommGroup M] [Module K M]

/-- The degree-`n` part `Mⁿ` of the symmetric algebra `S(M)`. -/
abbrev symDegree (n : ℕ) : Submodule K (SymmetricAlgebra K M) :=
  LinearMap.range (SymmetricAlgebra.ι K M) ^ n

/-- `SymmetricAlgebra.ι` into the graded direct sum, in degree `1`. -/
noncomputable def symGradedι : M →ₗ[K] ⨁ i : ℕ, ↥(symDegree K M i) :=
  DirectSum.lof K ℕ (fun i => ↥(symDegree K M i)) 1 ∘ₗ
    (SymmetricAlgebra.ι K M).codRestrict _ fun m => by
      simpa only [pow_one] using LinearMap.mem_range_self _ m

/-- `symGradedι m` is `ι m` placed in degree `1`. -/
theorem symGradedι_apply (m : M) :
    symGradedι K M m =
      DirectSum.of (fun i : ℕ => ↥(symDegree K M i)) 1
        ⟨SymmetricAlgebra.ι K M m, by simpa only [pow_one] using LinearMap.mem_range_self _ m⟩ :=
  rfl

/-- `Mᵖ Mᵠ ⊆ Mᵖ⁺ᵠ`. -/
theorem symDegree_mul_le (p q : ℕ) : symDegree K M p * symDegree K M q ≤ symDegree K M (p + q) :=
  (pow_add _ p q).ge

/-- The model is not concentrated in degree `0`: `x ∈ ℚ[x]₁` is nonzero. -/
theorem symDegree_one_ne_bot : symDegree ℚ ℚ 1 ≠ ⊥ := by
  intro h
  have hx : SymmetricAlgebra.ι ℚ ℚ 1 ∈ symDegree ℚ ℚ 1 := by
    simpa only [pow_one] using LinearMap.mem_range_self _ (1 : ℚ)
  rw [h, Submodule.mem_bot] at hx
  have := congrArg (SymmetricAlgebra.lift (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) hx
  rw [SymmetricAlgebra.lift_ι_apply, map_zero, LinearMap.id_apply] at this
  exact one_ne_zero this

/-- The symmetric algebra is graded by the powers of `M` (a definition, not an instance). -/
@[instance_reducible]
noncomputable def symGradedAlgebra : GradedAlgebra (symDegree K M) :=
  GradedAlgebra.ofAlgHom _ (SymmetricAlgebra.lift (symGradedι K M))
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun m => by
      change DirectSum.coeAlgHom _
          (SymmetricAlgebra.lift (symGradedι K M) (SymmetricAlgebra.ι K M m)) =
        SymmetricAlgebra.ι K M m
      rw [SymmetricAlgebra.lift_ι_apply, symGradedι_apply, DirectSum.coeAlgHom_of])
    fun i x => by
    obtain ⟨x, hx⟩ := x
    dsimp only [Subtype.coe_mk, DirectSum.lof_eq_of]
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [AlgHom.commutes, DirectSum.algebraMap_apply]; rfl
    | add x y i hx hy ihx ihy =>
      rw [map_add, ihx, ihy, ← map_add]
      rfl
    | mem_mul m hm i x hx ih =>
      obtain ⟨_, rfl⟩ := hm
      rw [map_mul, ih, SymmetricAlgebra.lift_ι_apply, symGradedι_apply, DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)

variable {K M}

/-- The coproduct (generators primitive) sends `Mⁿ` into `∑_{k+l=n} Mᵏ ⊗ Mˡ`. -/
theorem comul_mem_symDegree (n : ℕ) :
    ∀ a ∈ symDegree K M n, Coalgebra.comul (R := K) a ∈
      Submodule.tensorAntidiagonal (symDegree K M) n := by
  induction n with
  | zero =>
    intro a ha
    rw [symDegree, pow_zero, Submodule.one_eq_range] at ha
    obtain ⟨r, rfl⟩ := ha
    rw [Algebra.linearMap_apply, ← Bialgebra.comulAlgHom_apply, AlgHom.commutes,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one, ← smul_tmul']
    have h0 : (1 : SymmetricAlgebra K M) ∈ symDegree K M 0 := by
      rw [symDegree, pow_zero]; exact Submodule.one_le.1 le_rfl
    exact Submodule.smul_mem _ _ (tmul_mem_tensorAntidiagonal (p := 0) (q := 0) rfl h0 h0)
  | succ n ih =>
    intro a ha
    rw [symDegree, pow_succ] at ha
    refine Submodule.mul_induction_on (C := fun a => Coalgebra.comul (R := K) a ∈
      Submodule.tensorAntidiagonal (symDegree K M) (n + 1)) ha ?_ ?_
    · intro m hm b hb
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hb
      rw [← Bialgebra.comulAlgHom_apply, map_mul, Bialgebra.comulAlgHom_apply,
        Bialgebra.comulAlgHom_apply]
      refine tensorAntidiagonal_mul_le (symDegree_mul_le K M) n 1
        (Submodule.mul_mem_mul (ih m hm) ?_)
      have hι : SymmetricAlgebra.ι K M x ∈ symDegree K M 1 := by
        simpa only [pow_one] using LinearMap.mem_range_self _ x
      rw [SymmetricAlgebra.comul_ι]
      have h0 : (1 : SymmetricAlgebra K M) ∈ symDegree K M 0 := by
        rw [symDegree, pow_zero]; exact Submodule.one_le.1 le_rfl
      exact add_mem (tmul_mem_tensorAntidiagonal (p := 1) (q := 0) rfl hι h0)
        (tmul_mem_tensorAntidiagonal (p := 0) (q := 1) rfl h0 hι)
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy

/-- The counit vanishes on `Mᵏ` for `k ≠ 0`. -/
theorem counit_eq_zero_symDegree (k : ℕ) (hk : k ≠ 0) :
    ∀ a ∈ symDegree K M k, Coalgebra.counit (R := K) a = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  intro a ha
  rw [symDegree, pow_succ] at ha
  refine Submodule.mul_induction_on (C := fun a => Coalgebra.counit (R := K) a = 0) ha ?_ ?_
  · intro m _ b hb
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hb
    rw [← Bialgebra.counitAlgHom_apply, map_mul, SymmetricAlgebra.counitAlgHom_eq,
      SymmetricAlgebra.algebraMapInv_ι, mul_zero]
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

variable (K M)

/-- The symmetric algebra `S(M)` with primitive generators, graded by polynomial degree, is a
graded bialgebra. -/
@[instance_reducible]
noncomputable def symGradedBialgebra : GradedBialgebra (symDegree K M) where
  toGradedRing := symGradedAlgebra K M
  comul_mem := comul_mem_symDegree
  counit_eq_zero := counit_eq_zero_symDegree

end Symmetric

end Prep

/-- The polynomial bialgebra `ℚ[x] = S(ℚ)`, `x` primitive (`δx = x ⊗ 1 + 1 ⊗ x`), graded by
degree, is a graded coalgebra; its degree-`1` part is nonzero (`Prep.symDegree_one_ne_bot`).
See more: Chmutov–Duzhin–Mostovoy, Example (p. 481), where the symmetric algebra of a graded space
is given as an example of a Hopf algebra; a Hopf algebra is there a graded bialgebra, hence
(p. 477) a graded coalgebra. Evidence on the same grading:
`polynomialGradedBialgebra_degree_line`, `polynomialGradedBialgebra_generator`,
`polynomialGradedBialgebra_separation`, `polynomialGradedBialgebra_comul_sq`; non-example
`isEmpty_gradedCoalgebra_grade`. For ℕ-gradings the counit clause follows from the coproduct
clause (not formalized here).
Catalogue: qt-def-graded-coalgebra. -/
@[instance_reducible]
noncomputable def polyGradedCoalgebra_prepWitness : GradedCoalgebra (Prep.symDegree ℚ ℚ) :=
  (Prep.symGradedBialgebra ℚ ℚ).toGradedCoalgebra

/-- Nondegeneracy of the model: `ℚ[x] = S(ℚ)` carries a graded coalgebra structure for the degree
grading, and its degree-`1` part is nonzero (the grading is not concentrated in degree `0`).
Catalogue: qt-def-graded-coalgebra. -/
theorem exists_gradedCoalgebra_symDegree_one_ne_bot :
    ∃ _ : GradedCoalgebra (Prep.symDegree ℚ ℚ), Prep.symDegree ℚ ℚ 1 ≠ ⊥ :=
  ⟨polyGradedCoalgebra_prepWitness, Prep.symDegree_one_ne_bot⟩

/-- The degree grading of the polynomial bialgebra `ℚ[x] = S(ℚ)` (`x` primitive) is a graded
coalgebra. It catches a coproduct law `δ(Aₙ) ⊆ Aₙ ⊗ Aₙ` (the group-like shape): with `ε(A₁) = 0`
that law forces `x = (ε ⊗ id)(δ x) = 0`.
Catalogue: qt-def-graded-coalgebra. -/
theorem exists_gradedCoalgebra_symmetricAlgebra :
    ∃ _ : GradedCoalgebra (fun n : ℕ => LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) ^ n), True :=
  ⟨polyGradedCoalgebra_prepWitness, trivial⟩

/-- Mathlib's `GradedAlgebra 𝒜` is the source's graded algebra: a decomposition `A = ⨁ₙ 𝒜 n`
with `1 ∈ 𝒜 0` (the algebra is unital) and `𝒜 p 𝒜 q ⊆ 𝒜 (p + q)` for all `p, q ≥ 0`.
Catalogue: qt-def-graded-algebra. -/
theorem gradedAlgebra_agreement {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) :
    Nonempty (GradedAlgebra 𝒜) ↔
      Nonempty (DirectSum.Decomposition 𝒜) ∧ (1 : A) ∈ 𝒜 0 ∧ ∀ p q, 𝒜 p * 𝒜 q ≤ 𝒜 (p + q) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨h.toDecomposition⟩, SetLike.GradedOne.one_mem,
      fun p q => Submodule.mul_le.2 fun a ha b hb => SetLike.GradedMul.mul_mem ha hb⟩
  · rintro ⟨⟨d⟩, h1, hmul⟩
    exact ⟨{ toDecomposition := d
             one_mem := h1
             mul_mem := fun ⦃p q⦄ {_ _} ha hb => hmul p q (Submodule.mul_mem_mul ha hb) }⟩

/-- The `X`-adic filtration of `ℚ[ℕ]` is an algebra filtration. This example is not taken from
the source, which gives no specific filtered algebra. It is the canonical decreasing filtration
of the degree grading (`xAdicFiltrationRat_eq_canonicalDecreasingFiltration`), following the
source's description (p. 476) of the filtration associated with a grading. The product clause
holds with equality, `Aₚ A_q = A_{p+q}` (`xAdicFiltrationRat_mul_eq`), on a strictly decreasing
chain (`xAdicFiltrationRat_strict`); the unit clause holds of every decreasing filtration
(`one_mem_zero_of_decreasingFiltration`).
Catalogue: qt-def-filtered-algebra. -/
theorem isAlgFiltration_xAdic : xAdicFiltrationRat.IsAlgebraFiltration :=
  isAlgebraFiltration_xAdicFiltrationRat

section PolynomialGradedBialgebra

open scoped Pointwise TensorProduct

/-- An instance of the source's example of a graded bialgebra: the symmetric algebra `S(V)` of a
graded space, monomials graded by total degree, here with `V = ℚ` in degree `1`, i.e. the
polynomial bialgebra `ℚ[x]` with `x` primitive (`δ x = x ⊗ 1 + 1 ⊗ x`), `Aₙ = ℚ xⁿ`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, Example
(p. 481); there a Hopf algebra is by definition a graded bialgebra (Definition, p. 480).
Catalogue: qt-def-graded-bialgebra. -/
@[instance_reducible]
noncomputable def polynomialGradedBialgebra :
    GradedBialgebra (fun n : ℕ => LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) ^ n) :=
  Prep.symGradedBialgebra ℚ ℚ

/-- A degenerate graded bialgebra over `ℚ`: the monoid bialgebra `ℚ[ℕ]` with its whole space in
degree `0` (every bialgebra is graded this way).
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, Example
(p. 481), which notes that any bialgebra can be regarded as graded by placing it entirely in
degree `0`.
Catalogue: qt-def-graded-bialgebra. -/
@[instance_reducible]
noncomputable def gradedBialgebraGradeByZeroRat :
    GradedBialgebra (AddMonoidAlgebra.gradeBy ℚ (⇑(0 : ℕ →+ ℕ))) :=
  gradedBialgebraGradeByZero ℚ

/-- The generator line of `S(ℚ)` is the line spanned by `x = ι 1`. -/
theorem range_symmetricAlgebraι_eq_span :
    LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) =
      Submodule.span ℚ {SymmetricAlgebra.ι ℚ ℚ 1} := by
  apply le_antisymm
  · rintro _ ⟨r, rfl⟩
    rw [← mul_one r, ← smul_eq_mul, map_smul]
    exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact LinearMap.mem_range_self _ 1

/-- Identification of the term: its degree-`n` part is the line `ℚ xⁿ` spanned by the monomial
`xⁿ`, `x = ι 1` (the `n`-th power of the line `ℚ x` is spanned by the `n`-th power of `x`). -/
theorem polynomialGradedBialgebra_degree_eq (n : ℕ) :
    LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) ^ n =
      Submodule.span ℚ {SymmetricAlgebra.ι ℚ ℚ 1 ^ n} := by
  rw [range_symmetricAlgebraι_eq_span, Submodule.span_pow, Set.singleton_pow]

/-- The monomial `xⁿ` of `S(ℚ)` is nonzero: evaluation at `x = 1` sends it to `1`. -/
theorem symmetricAlgebraι_one_pow_ne_zero (n : ℕ) : SymmetricAlgebra.ι ℚ ℚ 1 ^ n ≠ 0 := by
  intro h
  have := congrArg (SymmetricAlgebra.lift (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) h
  rw [map_pow, SymmetricAlgebra.lift_ι_apply, LinearMap.id_apply, one_pow, map_zero] at this
  exact one_ne_zero this

/-- The source's assertion about the graded space of polynomials in one variable, at the term's
grading (the coproduct plays no part): every homogeneous component is a line `ℚ v`, `v ≠ 0`;
hence (not proved here) its Poincaré series is
`1 + t + t² + ⋯ = 1/(1 - t)`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.2.3, Example
(p. 477), which computes the dimensions of the homogeneous components of the polynomial
algebra in one variable. -/
theorem polynomialGradedBialgebra_degree_line (n : ℕ) :
    ∃ v : SymmetricAlgebra ℚ ℚ, v ≠ 0 ∧
      LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) ^ n = Submodule.span ℚ {v} :=
  ⟨_, symmetricAlgebraι_one_pow_ne_zero n, polynomialGradedBialgebra_degree_eq n⟩

/-- Evidence on the carrier (Mathlib's coproduct and counit of `S(ℚ)`) that the coalgebra clauses
are not vacuous in degree `1`: the generator `x` is a nonzero element of
degree `1`, it is primitive, `δ x = x ⊗ 1 + 1 ⊗ x` (two summands of bidegrees `(1, 0)` and
`(0, 1)`), and the counit kills it while `ε 1 = 1 ≠ 0` in degree `0`. -/
theorem polynomialGradedBialgebra_generator :
    SymmetricAlgebra.ι ℚ ℚ 1 ∈ LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) ^ 1 ∧
      SymmetricAlgebra.ι ℚ ℚ 1 ≠ 0 ∧
      Coalgebra.comul (R := ℚ) (SymmetricAlgebra.ι ℚ ℚ 1) =
        SymmetricAlgebra.ι ℚ ℚ 1 ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] SymmetricAlgebra.ι ℚ ℚ 1 ∧
      Coalgebra.counit (R := ℚ) (SymmetricAlgebra.ι ℚ ℚ 1) = 0 ∧
      Coalgebra.counit (R := ℚ) (1 : SymmetricAlgebra ℚ ℚ) = 1 := by
  refine ⟨by simpa only [pow_one] using LinearMap.mem_range_self _ (1 : ℚ),
    by simpa only [pow_one] using symmetricAlgebraι_one_pow_ne_zero 1,
    SymmetricAlgebra.comul_ι _ _ _, ?_, ?_⟩
  · rw [← Bialgebra.counitAlgHom_apply, SymmetricAlgebra.counitAlgHom_eq,
      SymmetricAlgebra.algebraMapInv_ι]
  · rw [← Bialgebra.counitAlgHom_apply, map_one]

/-- Separation from the degenerate term on record (`gradedBialgebraGradeByZero`, the bialgebra
`ℚ[ℕ]` with everything in degree `0`): every positive degree of the degenerate grading is `0`,
while every degree of the polynomial graded bialgebra is a nonzero line. -/
theorem polynomialGradedBialgebra_separation :
    (∀ n : ℕ, LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) ^ n ≠ ⊥) ∧
      ∀ n : ℕ, n ≠ 0 → AddMonoidAlgebra.gradeBy ℚ (⇑(0 : ℕ →+ ℕ)) n = ⊥ := by
  refine ⟨fun n h => ?_, fun n hn => ?_⟩
  · have hx : SymmetricAlgebra.ι ℚ ℚ 1 ^ n ∈ LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) ^ n := by
      rw [polynomialGradedBialgebra_degree_eq]
      exact Submodule.mem_span_singleton_self _
    rw [h, Submodule.mem_bot] at hx
    exact symmetricAlgebraι_one_pow_ne_zero n hx
  · exact (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_mem_gradeBy_zero ℚ hn ha

/-- The coproduct of `x²` in `S(ℚ)`, `x = ι 1`, has a summand of bidegree `(1, 1)`:
`δ(x²) = x² ⊗ 1 + 2 (x ⊗ x) + 1 ⊗ x²` with `x ⊗ x ≠ 0`. A coproduct law
`δ(Aₙ) ⊆ Aₙ ⊗ A₀ + A₀ ⊗ Aₙ` would fail here (not proved here). -/
theorem polynomialGradedBialgebra_comul_sq :
    Coalgebra.comul (R := ℚ) (SymmetricAlgebra.ι ℚ ℚ 1 ^ 2) =
        (SymmetricAlgebra.ι ℚ ℚ 1 ^ 2) ⊗ₜ[ℚ] 1 +
          (2 : ℚ) • (SymmetricAlgebra.ι ℚ ℚ 1 ⊗ₜ[ℚ] SymmetricAlgebra.ι ℚ ℚ 1) +
          1 ⊗ₜ[ℚ] (SymmetricAlgebra.ι ℚ ℚ 1 ^ 2) ∧
      SymmetricAlgebra.ι ℚ ℚ 1 ⊗ₜ[ℚ] SymmetricAlgebra.ι ℚ ℚ 1 ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply,
      SymmetricAlgebra.comul_ι, add_sq, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, one_pow, mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, two_mul, two_smul]
  · have := congrArg (Algebra.TensorProduct.lift
      (SymmetricAlgebra.lift (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
      (SymmetricAlgebra.lift (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) fun _ _ => Commute.all _ _) h
    rw [Algebra.TensorProduct.lift_tmul, SymmetricAlgebra.lift_ι_apply, LinearMap.id_apply,
      mul_one, map_zero] at this
    exact one_ne_zero this

end PolynomialGradedBialgebra

section CanonicalFiltration

variable {K A : Type*} [Field K]

/-- If `𝒜` is multiplicative, its canonical decreasing filtration
`⊕_{i ≥ n} 𝒜 i` is an algebra filtration. -/
theorem isAlgebraFiltration_canonicalDecreasingFiltration [Ring A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [DirectSum.Decomposition 𝒜]
    (hmul : ∀ p q, 𝒜 p * 𝒜 q ≤ 𝒜 (p + q)) :
    (DirectSum.canonicalDecreasingFiltration 𝒜).IsAlgebraFiltration := by
  refine ⟨one_mem_zero_of_decreasingFiltration _, fun p q => ?_⟩
  change (⨆ (i) (_ : p ≤ i), 𝒜 i) * (⨆ (j) (_ : q ≤ j), 𝒜 j) ≤ ⨆ (k) (_ : p + q ≤ k), 𝒜 k
  rw [Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.iSup_mul]
  refine iSup_le fun hi => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hj => ?_
  exact (hmul i j).trans (le_iSup₂_of_le (i + j) (Nat.add_le_add hi hj) le_rfl)

/-- For `n ≤ i`, `∑_{p+q=i} 𝒜 p ⊗ 𝒜 q` lies in `∑_{p+q=n} Fₚ ⊗ F_q` for the canonical
decreasing filtration `F` of `𝒜`. -/
theorem tensorAntidiagonal_le_canonicalDecreasingFiltration [AddCommGroup A] [Module K A]
    (𝒜 : ℕ → Submodule K A) [DirectSum.Decomposition 𝒜] {n i : ℕ} (h : n ≤ i) :
    Submodule.tensorAntidiagonal 𝒜 i ≤
      Submodule.tensorAntidiagonal (⇑(DirectSum.canonicalDecreasingFiltration 𝒜)) n := by
  refine iSup₂_le fun pq hpq => ?_
  have hF : ∀ {k l : ℕ}, k ≤ l → 𝒜 l ≤ DirectSum.canonicalDecreasingFiltration 𝒜 k :=
    fun hkl => le_iSup₂_of_le (f := fun l (_ : _ ≤ l) => 𝒜 l) _ hkl le_rfl
  refine (Submodule.map₂_le_map₂ (hF (min_le_left pq.1 n))
    (hF (show n - min pq.1 n ≤ pq.2 by omega))).trans ?_
  exact le_iSup₂_of_le ((min pq.1 n, n - min pq.1 n) : ℕ × ℕ) (by dsimp only; omega) le_rfl

/-- If the coproduct sends `𝒜 n` into `∑_{p+q=n} 𝒜 p ⊗ 𝒜 q` for a decomposition `𝒜` indexed by `ℕ`,
the counit vanishes in the positive degrees. For a filtration there is no such rule: see
`exists_counit_eq_one_xAdicFiltrationRat`. -/
theorem counit_eq_zero_of_comul_mem_tensorAntidiagonal [AddCommGroup A] [Module K A]
    [Coalgebra K A] (𝒜 : ℕ → Submodule K A) [DirectSum.Decomposition 𝒜]
    (hcomul : ∀ n, ∀ a ∈ 𝒜 n, Coalgebra.comul (R := K) a ∈ Submodule.tensorAntidiagonal 𝒜 n)
    {n : ℕ} (hn : n ≠ 0) {a : A} (ha : a ∈ 𝒜 n) : Coalgebra.counit (R := K) a = 0 := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ → A →ₗ[K] A,
      ∀ k l, ∀ x ∈ 𝒜 l, P k x = if l = k then x else 0 := by
    refine ⟨fun k => (𝒜 k).subtype ∘ₗ DirectSum.component K ℕ (fun i => 𝒜 i) k ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap, fun k l x hx => ?_⟩
    split_ifs with h
    · subst h
      exact DirectSum.decompose_of_mem_same 𝒜 hx
    · exact DirectSum.decompose_of_mem_ne 𝒜 hx h
  have hle : Submodule.tensorAntidiagonal 𝒜 n ≤ LinearMap.ker
      (pairing (Coalgebra.counit (R := K)) (Coalgebra.counit (R := K) ∘ₗ P n) -
        pairing (Coalgebra.counit (R := K) ∘ₗ P 0) (Coalgebra.counit (R := K))) :=
    iSup₂_le fun pq hpq => Submodule.map₂_le.2 fun x hx y hy => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, TensorProduct.mk_apply, pairing_tmul, pairing_tmul,
        LinearMap.comp_apply, LinearMap.comp_apply, hP _ _ x hx, hP _ _ y hy]
      by_cases h : pq.1 = 0
      · rw [if_pos h, if_pos (by omega), sub_self]
      · rw [if_neg h, if_neg (by omega), map_zero, mul_zero, zero_mul, sub_self]
  have h := hle (hcomul n a ha)
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, pairing_counit_comul, pairing_comul_counit,
    LinearMap.comp_apply, LinearMap.comp_apply, hP _ _ a ha, hP _ _ a ha, if_pos rfl, if_neg hn,
    map_zero, sub_zero] at h

/-- If the coproduct sends `𝒜 n` into `∑_{p+q=n} 𝒜 p ⊗ 𝒜 q`, the canonical decreasing
filtration of `𝒜` is a coalgebra filtration. -/
theorem isCoalgebraFiltration_canonicalDecreasingFiltration [AddCommGroup A] [Module K A]
    [Coalgebra K A] (𝒜 : ℕ → Submodule K A) [DirectSum.Decomposition 𝒜]
    (hcomul : ∀ n, ∀ a ∈ 𝒜 n,
      Coalgebra.comul (R := K) a ∈ Submodule.tensorAntidiagonal 𝒜 n) :
    (DirectSum.canonicalDecreasingFiltration 𝒜).IsCoalgebraFiltration := by
  refine ⟨fun n a ha => ?_⟩
  have h : DirectSum.canonicalDecreasingFiltration 𝒜 n ≤
      (Submodule.tensorAntidiagonal (⇑(DirectSum.canonicalDecreasingFiltration 𝒜)) n).comap
        (Coalgebra.comul (R := K) (A := A)) :=
    iSup₂_le fun i hi b hb =>
      tensorAntidiagonal_le_canonicalDecreasingFiltration 𝒜 hi (hcomul i b hb)
  exact h ha

/-- In a coalgebra, if the counit kills `F₁` then no nonzero `a` has `δ a ∈ F₁ ⊗ F₀`:
`(ε ⊗ id)(δ a) = 1 ⊗ a`. -/
theorem eq_zero_of_comul_mem_map₂ [AddCommGroup A] [Module K A] [Coalgebra K A]
    (F : DecreasingFiltration K A) (hε : ∀ b ∈ F 1, Coalgebra.counit (R := K) b = 0) {a : A}
    (ha : Coalgebra.comul (R := K) a ∈ Submodule.map₂ (TensorProduct.mk K A A) (F 1) (F 0)) :
    a = 0 := by
  have hle : Submodule.map₂ (TensorProduct.mk K A A) (F 1) (F 0) ≤
      LinearMap.ker ((TensorProduct.lid K A).toLinearMap ∘ₗ
        (Coalgebra.counit (R := K) (A := A)).rTensor A) :=
    Submodule.map₂_le.2 fun b hb c _ => by
      rw [LinearMap.mem_ker, TensorProduct.mk_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, hε b hb, TensorProduct.zero_tmul, map_zero]
  have h := hle ha
  rwa [LinearMap.mem_ker, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul] at h

/-- The canonical decreasing filtration `Aₙ = ⊕_{i ≥ n} ℚ xⁱ` of the degree grading of the
polynomial bialgebra `S(ℚ) = ℚ[x]`, `x` primitive (the grading of `polynomialGradedBialgebra`).
The source prints no specific filtered bialgebra; the filtration is the canonical filtration of
a graded space described in the source (p. 476). -/
noncomputable def symCanonicalFiltration : DecreasingFiltration ℚ (SymmetricAlgebra ℚ ℚ) :=
  letI : DirectSum.Decomposition (Prep.symDegree ℚ ℚ) := (Prep.symGradedAlgebra ℚ ℚ).toDecomposition
  DirectSum.canonicalDecreasingFiltration (Prep.symDegree ℚ ℚ)

/-- Identification of the term: `Aₙ = ⨆_{i ≥ n} (range ι)ⁱ`, the sum of the homogeneous
components of degree at least `n`. -/
theorem symCanonicalFiltration_apply (n : ℕ) :
    symCanonicalFiltration n =
      ⨆ (i : ℕ) (_ : n ≤ i), LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) ^ i :=
  rfl

/-- The canonical decreasing filtration of `S(ℚ)` is a coalgebra filtration. -/
theorem isCoalgebraFiltration_symCanonicalFiltration :
    symCanonicalFiltration.IsCoalgebraFiltration :=
  letI : DirectSum.Decomposition (Prep.symDegree ℚ ℚ) := (Prep.symGradedAlgebra ℚ ℚ).toDecomposition
  isCoalgebraFiltration_canonicalDecreasingFiltration _ Prep.comul_mem_symDegree

/-- The canonical decreasing filtration of `S(ℚ)` is a bialgebra filtration. -/
theorem isBialgebraFiltration_symCanonicalFiltration :
    symCanonicalFiltration.IsBialgebraFiltration :=
  letI : DirectSum.Decomposition (Prep.symDegree ℚ ℚ) := (Prep.symGradedAlgebra ℚ ℚ).toDecomposition
  ⟨isAlgebraFiltration_canonicalDecreasingFiltration _ (Prep.symDegree_mul_le ℚ ℚ),
    isCoalgebraFiltration_symCanonicalFiltration⟩

/-- The counit kills `A₁ = ⊕_{i ≥ 1} ℚ xⁱ`. -/
theorem counit_eq_zero_of_mem_symCanonicalFiltration_one :
    ∀ b ∈ symCanonicalFiltration 1, Coalgebra.counit (R := ℚ) b = 0 := by
  intro b hb
  have h : symCanonicalFiltration 1 ≤ LinearMap.ker (Coalgebra.counit (R := ℚ)
      (A := SymmetricAlgebra ℚ ℚ)) :=
    iSup₂_le fun i hi c hc => Prep.counit_eq_zero_symDegree i (by omega) c hc
  exact h hb

/-- The source's Proposition (p. 478) at the term, on the graded space: the associated graded
space of the canonical filtration of a graded space recovers the graded space.
Degree by degree, `Aₙ = ℚ xⁿ ⊕ Aₙ₊₁`, so `grⁿ = Aₙ / Aₙ₊₁` is the homogeneous component `ℚ xⁿ`
of the graded bialgebra `polynomialGradedBialgebra`; the structure maps on `gr` are not constructed
here. In particular `xⁿ ∈ Aₙ` and `xⁿ ∉ Aₙ₊₁`. -/
theorem symCanonicalFiltration_gr (n : ℕ) :
    symCanonicalFiltration n =
        LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) ^ n ⊔ symCanonicalFiltration (n + 1) ∧
      LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) ^ n ⊓ symCanonicalFiltration (n + 1) = ⊥ ∧
      SymmetricAlgebra.ι ℚ ℚ 1 ^ n ∈ symCanonicalFiltration n ∧
      SymmetricAlgebra.ι ℚ ℚ 1 ^ n ∉ symCanonicalFiltration (n + 1) := by
  let _ : DirectSum.Decomposition (Prep.symDegree ℚ ℚ) :=
    (Prep.symGradedAlgebra ℚ ℚ).toDecomposition
  have hF : ∀ {k l : ℕ}, k ≤ l → Prep.symDegree ℚ ℚ l ≤ symCanonicalFiltration k :=
    fun hkl => le_iSup₂_of_le (f := fun l (_ : _ ≤ l) => Prep.symDegree ℚ ℚ l) _ hkl le_rfl
  have hxn : SymmetricAlgebra.ι ℚ ℚ 1 ^ n ∈ Prep.symDegree ℚ ℚ n := by
    rw [Prep.symDegree, polynomialGradedBialgebra_degree_eq]
    exact Submodule.mem_span_singleton_self _
  let g : SymmetricAlgebra ℚ ℚ →ₗ[ℚ] SymmetricAlgebra ℚ ℚ :=
    (Prep.symDegree ℚ ℚ n).subtype ∘ₗ
      DirectSum.component ℚ ℕ (fun i => ↥(Prep.symDegree ℚ ℚ i)) n ∘ₗ
        (DirectSum.decomposeLinearEquiv (Prep.symDegree ℚ ℚ)).toLinearMap
  have hg : ∀ a, g a = (DirectSum.decompose (Prep.symDegree ℚ ℚ) a n : SymmetricAlgebra ℚ ℚ) :=
    fun _ => rfl
  have hker : symCanonicalFiltration (n + 1) ≤ LinearMap.ker g :=
    iSup₂_le fun i hi c hc => by
      rw [LinearMap.mem_ker, hg, DirectSum.decompose_of_mem_ne _ hc (by omega)]
  have hdisj : Prep.symDegree ℚ ℚ n ⊓ symCanonicalFiltration (n + 1) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun a ⟨ha, ha'⟩ => by
      have := hker ha'
      rwa [LinearMap.mem_ker, hg, DirectSum.decompose_of_mem_same _ ha] at this
  refine ⟨le_antisymm ?_ (sup_le (hF le_rfl) (symCanonicalFiltration.antitone n.le_succ)),
    hdisj, hF le_rfl hxn, fun h => ?_⟩
  · refine iSup₂_le fun i hi => ?_
    rcases hi.eq_or_lt with rfl | hlt
    · exact le_sup_left
    · exact le_sup_of_le_right (hF hlt)
  · have : SymmetricAlgebra.ι ℚ ℚ 1 ^ n ∈ Prep.symDegree ℚ ℚ n ⊓ symCanonicalFiltration (n + 1) :=
      ⟨hxn, h⟩
    rw [hdisj, Submodule.mem_bot] at this
    exact symmetricAlgebraι_one_pow_ne_zero n this

/-- Separation from the `X`-adic term: at `S(ℚ)` some `a ∈ A₁` (in the proof, `x`) has
`δ a ∉ A₁ ⊗ A₀` (the coproduct needs the summand `A₀ ⊗ A₁`), while at the `X`-adic filtration
of `ℚ[ℕ]` every `a ∈ A₁` has `δ a ∈ A₁ ⊗ A₀`. -/
theorem symCanonicalFiltration_separation :
    (∃ a ∈ symCanonicalFiltration 1, Coalgebra.comul (R := ℚ) a ∉
      Submodule.map₂ (TensorProduct.mk ℚ (SymmetricAlgebra ℚ ℚ) (SymmetricAlgebra ℚ ℚ))
        (symCanonicalFiltration 1) (symCanonicalFiltration 0)) ∧
      ¬ ∃ a ∈ xAdicFiltrationRat 1, Coalgebra.comul (R := ℚ) a ∉
        Submodule.map₂ (TensorProduct.mk ℚ (AddMonoidAlgebra ℚ ℕ) (AddMonoidAlgebra ℚ ℕ))
          (xAdicFiltrationRat 1) (xAdicFiltrationRat 0) := by
  refine ⟨⟨SymmetricAlgebra.ι ℚ ℚ 1,
    by simpa only [pow_one] using (symCanonicalFiltration_gr 1).2.2.1, fun h => ?_⟩,
    fun ⟨a, ha, h⟩ => h (comul_mem_xAdicFiltrationRat_tensor_zero 1 a ha)⟩
  · exact symmetricAlgebraι_one_pow_ne_zero 1 (by
      rw [pow_one]
      exact eq_zero_of_comul_mem_map₂ symCanonicalFiltration
        counit_eq_zero_of_mem_symCanonicalFiltration_one h)

/-- The canonical decreasing filtration of `S(ℚ)`, `x` primitive, is a coalgebra filtration.
Identification `symCanonicalFiltration_apply`; the source's Proposition on the
graded space `symCanonicalFiltration_gr`; separation from the `X`-adic term
`symCanonicalFiltration_separation`.
Catalogue: qt-def-filtered-coalgebra. -/
theorem isCoalgFiltration_symCanonical : symCanonicalFiltration.IsCoalgebraFiltration :=
  isCoalgebraFiltration_symCanonicalFiltration

/-- The canonical decreasing filtration of `S(ℚ)`, `x` primitive, is a bialgebra filtration.
Identification `symCanonicalFiltration_apply`; the source's Proposition on the
graded space `symCanonicalFiltration_gr`; separation from the `X`-adic term
`symCanonicalFiltration_separation`.
Catalogue: qt-def-filtered-bialgebra. -/
theorem isBialgFiltration_symCanonical : symCanonicalFiltration.IsBialgebraFiltration :=
  isBialgebraFiltration_symCanonicalFiltration

end CanonicalFiltration

end FilteredGradedSanity

namespace FilteredGradedSanity

section GradedBialgebraLaws

variable {K A : Type*} [Field K] [Ring A] [Bialgebra K A]

/-- Taking the parts of degree at least `n` turns a graded bialgebra into a filtered one. -/
theorem isBialgebraFiltration_of_gradedBialgebra (𝒜 : ℕ → Submodule K A) [h : GradedBialgebra 𝒜] :
    (DirectSum.canonicalDecreasingFiltration 𝒜).IsBialgebraFiltration :=
  ⟨isAlgebraFiltration_canonicalDecreasingFiltration 𝒜
      fun _ _ => Submodule.mul_le.2 fun _ ha _ hb => SetLike.GradedMul.mul_mem ha hb,
    isCoalgebraFiltration_canonicalDecreasingFiltration 𝒜 h.comul_mem⟩

/-- Degree `0` is closed under the coproduct: `δ(A₀) ⊆ A₀ ⊗ A₀`. -/
theorem comul_mem_zero_of_gradedBialgebra (𝒜 : ℕ → Submodule K A) [h : GradedBialgebra 𝒜] {a : A}
    (ha : a ∈ 𝒜 0) :
    Coalgebra.comul (R := K) a ∈ Submodule.map₂ (TensorProduct.mk K A A) (𝒜 0) (𝒜 0) := by
  have hle : Submodule.tensorAntidiagonal 𝒜 0 ≤
      Submodule.map₂ (TensorProduct.mk K A A) (𝒜 0) (𝒜 0) :=
    iSup₂_le fun pq hpq => by
      obtain ⟨hp, hq⟩ : pq.1 = 0 ∧ pq.2 = 0 := by omega
      rw [hp, hq]
  exact hle (h.comul_mem 0 a ha)

/-- The counit reads off the component of degree `0`. -/
theorem counit_eq_counit_decompose_zero (𝒜 : ℕ → Submodule K A) [h : GradedBialgebra 𝒜] (a : A) :
    Coalgebra.counit (R := K) a = Coalgebra.counit (R := K) (DirectSum.decompose 𝒜 a 0 : A) := by
  classical
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i a =>
    by_cases hi : i = 0
    · subst hi
      rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
    · rw [DirectSum.decompose_coe, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi),
        h.counit_eq_zero i hi a a.2]
      simp
  | add a b ha hb => simp [map_add, ha, hb]

end GradedBialgebraLaws

section CounitClause

/-- The monoid bialgebra of the idempotent monoid `({0, 1}, ·)`, graded by the monoid itself, is a
graded algebra whose coproduct respects degrees, and is no graded bialgebra: the counit is `1` on
the element of degree `ofMul 0`, which is not the neutral degree. -/
theorem isEmpty_gradedBialgebra_grade_idempotent :
    (∀ i, ∀ a ∈ AddMonoidAlgebra.grade ℚ i,
        Coalgebra.comul (R := ℚ) a ∈ Submodule.tensorAntidiagonal
          (AddMonoidAlgebra.grade ℚ (M := Additive (ZMod 2))) i) ∧
      IsEmpty (GradedBialgebra (AddMonoidAlgebra.grade ℚ (M := Additive (ZMod 2)))) := by
  refine ⟨fun i a ha => ?_, ⟨fun h => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := (AddMonoidAlgebra.mem_grade_iff' ℚ i a).1 ha
    rw [AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.comul_single]
    simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply]
    have hi : i + i = i := congrArg Additive.ofMul
      ((by decide : ∀ j : ZMod 2, j * j = j) i.toMul)
    exact Submodule.mem_iSup_of_mem (i, i) (Submodule.mem_iSup_of_mem hi
      (Submodule.apply_mem_map₂ _ (AddMonoidAlgebra.single_mem_grade i _)
        (AddMonoidAlgebra.single_mem_grade i _)))
  · have := h.counit_eq_zero (Additive.ofMul 0) (by decide)
      (AddMonoidAlgebra.single (Additive.ofMul 0) 1) (AddMonoidAlgebra.single_mem_grade _ 1)
    simp at this

end CounitClause

end FilteredGradedSanity

namespace FilteredGradedSanity

section AlgebraClause

/-- The filtration `ℚ = A₀ = A₁ ⊋ A₂ = 0` of the bialgebra `ℚ` respects the coproduct, since
`δ r = 1 ⊗ r`, but not the product: `1 · 1 ∉ A₂`. So it is no bialgebra filtration. -/
theorem not_isBialgebraFiltration_ratTopTop :
    ¬ DecreasingFiltration.IsBialgebraFiltration
      ({ toFun := fun n => if n ≤ 1 then ⊤ else ⊥
         zero_eq_top := if_pos (Nat.zero_le 1)
         antitone := fun i j h => by
           show (if j ≤ 1 then (⊤ : Submodule ℚ ℚ) else ⊥) ≤ if i ≤ 1 then ⊤ else ⊥
           by_cases hj : j ≤ 1
           · rw [if_pos hj, if_pos (h.trans hj)]
           · rw [if_neg hj]
             exact bot_le } : DecreasingFiltration ℚ ℚ) :=
  fun h => not_isAlgebraFiltration_ratTopTop h.isAlgebraFiltration

end AlgebraClause

end FilteredGradedSanity
