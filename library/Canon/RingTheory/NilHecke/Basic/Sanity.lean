import Canon.RingTheory.NilHecke.Basic
import Canon.RingTheory.NilHecke.Basic.Widening.Agreement
import Canon.RingTheory.NilHecke.Schubert.Word
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum

/-!
# Tests for the Demazure operators and the nilCoxeter algebra

The first part tests `MvPolynomial.demazure R i`, the operator `P ↦ (P - sᵢ P) / (Xᵢ₊₁ - Xᵢ)` on
`R[X₀, …, Xₙ]`: the defining equation and its uniqueness, the values on the variables, on
constants and on powers, the twisted Leibniz rule, `∂ᵢ² = 0`, the kernel and the image, the braid
and commutation relations, the bound on the degree, base change from the integers, and explicit
values over `ℤ` in two and in three variables.

The second part tests `NilCoxeterAlgebra R n`, the quotient of the free algebra on `T₀, …, Tₙ₋₁`
by `NilCoxeterAlgebra.Rel R n`: the three families of relations, the universal property, the
dual numbers for one generator, and, for two generators over `ℤ`, that the generators do not
commute and that the longest word is not zero.
-/

noncomputable section

open Equiv MvPolynomial

namespace MvPolynomial

namespace DemazureSanity

section Domain

variable (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}

/-- The quotient exists: `(Xᵢ₊₁ - Xᵢ) * ∂ᵢ P = P - sᵢ P`, where `sᵢ` exchanges the variables `Xᵢ`
and `Xᵢ₊₁`. -/
theorem sub_mul_demazure (i : Fin n) (P : MvPolynomial (Fin (n + 1)) R) :
    (X i.succ - X i.castSucc) * demazure R i P = P - rename (swap i.castSucc i.succ) P :=
  Schubert.demazure_spec R n i P

/-- The quotient is unique: a polynomial `Q` with `(Xᵢ₊₁ - Xᵢ) * Q = P - sᵢ P` is `∂ᵢ P`. -/
theorem eq_demazure_of_sub_mul_eq (i : Fin n) (P Q : MvPolynomial (Fin (n + 1)) R)
    (h : (X i.succ - X i.castSucc) * Q = P - rename (swap i.castSucc i.succ) P) :
    Q = demazure R i P :=
  (Schubert.demazure_unique R n i P Q h).symm

/-- `∂ᵢ Xᵢ₊₁ = 1`. -/
theorem demazure_X_succ (i : Fin n) : demazure R i (X i.succ) = 1 :=
  (eq_demazure_of_sub_mul_eq R i _ _ (by rw [rename_X, swap_apply_right, mul_one])).symm

/-- `∂ᵢ Xᵢ = -1`. -/
theorem demazure_X_castSucc (i : Fin n) : demazure R i (X i.castSucc) = -1 :=
  (eq_demazure_of_sub_mul_eq R i _ _ (by rw [rename_X, swap_apply_left]; ring)).symm

/-- `∂ᵢ Xₖ = 0` for a variable `Xₖ` other than `Xᵢ` and `Xᵢ₊₁`. -/
theorem demazure_X_of_ne (i : Fin n) (k : Fin (n + 1)) (h1 : k ≠ i.castSucc) (h2 : k ≠ i.succ) :
    demazure R i (X k) = 0 :=
  (eq_demazure_of_sub_mul_eq R i _ _
    (by rw [rename_X, swap_apply_of_ne_of_ne h1 h2, sub_self, mul_zero])).symm

/-- `∂ᵢ` kills the constants. -/
theorem demazure_C (i : Fin n) (a : R) : demazure R i (C a) = 0 :=
  (eq_demazure_of_sub_mul_eq R i _ _ (by rw [rename_C, sub_self, mul_zero])).symm

/-- `∂ᵢ (Xᵢ₊₁ ^ (m + 1))` is the sum of all monomials of degree `m` in `Xᵢ` and `Xᵢ₊₁`. -/
theorem demazure_X_succ_pow (i : Fin n) (m : ℕ) :
    demazure R i (X i.succ ^ (m + 1)) =
      ∑ k ∈ Finset.range (m + 1), X i.succ ^ k * X i.castSucc ^ (m - k) := by
  refine (eq_demazure_of_sub_mul_eq R i _ _ ?_).symm
  rw [map_pow, rename_X, swap_apply_right, mul_comm]
  exact (Commute.all _ _).geom_sum₂_mul (m + 1)

/-- The twisted Leibniz rule: `∂ᵢ (P * Q) = ∂ᵢ P * Q + sᵢ P * ∂ᵢ Q`. -/
theorem demazure_mul (i : Fin n) (P Q : MvPolynomial (Fin (n + 1)) R) :
    demazure R i (P * Q) =
      demazure R i P * Q + rename (swap i.castSucc i.succ) P * demazure R i Q := by
  refine (eq_demazure_of_sub_mul_eq R i _ _ ?_).symm
  rw [map_mul]
  linear_combination Q * sub_mul_demazure R i P +
    rename (swap i.castSucc i.succ) P * sub_mul_demazure R i Q

/-- The image of `∂ᵢ` consists of polynomials that are symmetric in `Xᵢ` and `Xᵢ₊₁`. -/
theorem rename_demazure (i : Fin n) (P : MvPolynomial (Fin (n + 1)) R) :
    rename (swap i.castSucc i.succ) (demazure R i P) = demazure R i P := by
  refine eq_demazure_of_sub_mul_eq R i _ _ ?_
  have h := congrArg (rename (swap i.castSucc i.succ)) (sub_mul_demazure R i P)
  have hss : (swap i.castSucc i.succ : Fin (n + 1) → Fin (n + 1)) ∘ swap i.castSucc i.succ = id :=
    funext fun x => swap_apply_self i.castSucc i.succ x
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, swap_apply_right, swap_apply_left,
    rename_rename, hss, rename_id, AlgHom.id_apply] at h
  linear_combination -h

/-- The kernel of `∂ᵢ` consists of the polynomials that are symmetric in `Xᵢ` and `Xᵢ₊₁`. -/
theorem demazure_eq_zero_iff (i : Fin n) (P : MvPolynomial (Fin (n + 1)) R) :
    demazure R i P = 0 ↔ rename (swap i.castSucc i.succ) P = P := by
  constructor
  · intro h
    have hs := sub_mul_demazure R i P
    rw [h, mul_zero] at hs
    exact (sub_eq_zero.mp hs.symm).symm
  · intro h
    exact (eq_demazure_of_sub_mul_eq R i P 0 (by rw [h, sub_self, mul_zero])).symm

/-- `∂ᵢ ∘ ∂ᵢ = 0`. -/
theorem demazure_demazure (i : Fin n) (P : MvPolynomial (Fin (n + 1)) R) :
    demazure R i (demazure R i P) = 0 :=
  (demazure_eq_zero_iff R i _).mpr (rename_demazure R i P)

/-- `∂ᵢ` is linear over the polynomials that are symmetric in `Xᵢ` and `Xᵢ₊₁`. -/
theorem demazure_mul_of_rename_eq (i : Fin n) (P Q : MvPolynomial (Fin (n + 1)) R)
    (hP : rename (swap i.castSucc i.succ) P = P) :
    demazure R i (P * Q) = P * demazure R i Q := by
  rw [demazure_mul, (demazure_eq_zero_iff R i P).mpr hP, hP, zero_mul, zero_add]

/-- The braid relation `∂ᵢ ∂ᵢ₊₁ ∂ᵢ = ∂ᵢ₊₁ ∂ᵢ ∂ᵢ₊₁`. -/
theorem demazure_braid (i j : Fin n) (hij : (j : ℕ) = i + 1) :
    demazure R i * demazure R j * demazure R i = demazure R j * demazure R i * demazure R j := by
  refine LinearMap.ext fun P => ?_
  have h := congrArg (fun f : Module.End R (MvPolynomial (Fin (n + 1)) R) => f P)
    (Schubert.divDiff_braid R n i j hij)
  simp only [divDiff, Module.End.mul_apply, LinearMap.neg_apply, map_neg, neg_neg, neg_inj] at h
  simpa only [Module.End.mul_apply] using h

/-- Operators with indices that are not neighbours commute. -/
theorem demazure_comm (i j : Fin n) (hij : (i : ℕ) + 1 < j) :
    demazure R i * demazure R j = demazure R j * demazure R i := by
  refine LinearMap.ext fun P => ?_
  have h := congrArg (fun f : Module.End R (MvPolynomial (Fin (n + 1)) R) => f P)
    (Schubert.divDiff_comm R n i j hij)
  simp only [divDiff, Module.End.mul_apply, LinearMap.neg_apply, map_neg, neg_neg] at h
  simpa only [Module.End.mul_apply] using h

/-- `∂ᵢ` lowers the total degree by at least one. -/
theorem totalDegree_demazure_add_one_le (i : Fin n) (P : MvPolynomial (Fin (n + 1)) R)
    (h : demazure R i P ≠ 0) : (demazure R i P).totalDegree + 1 ≤ P.totalDegree := by
  have hne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have hd : (X i.succ - X i.castSucc : MvPolynomial (Fin (n + 1)) R) ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne hne)
  have h1 : 1 ≤ (X i.succ - X i.castSucc : MvPolynomial (Fin (n + 1)) R).totalDegree := by
    have hc : coeff (Finsupp.single i.succ 1) (X i.succ - X i.castSucc :
        MvPolynomial (Fin (n + 1)) R) ≠ 0 := by
      classical
      have hs : ¬Finsupp.single i.castSucc 1 = Finsupp.single i.succ 1 := fun h' =>
        hne.symm (Finsupp.single_left_injective (one_ne_zero (α := ℕ)) h')
      rw [coeff_sub, coeff_X, X, coeff_monomial, if_neg hs, sub_zero]
      rw [if_pos rfl]
      exact one_ne_zero (α := R)
    have := le_totalDegree (mem_support_iff.mpr hc)
    simpa using this
  have h2 := totalDegree_mul_of_isDomain hd h
  rw [sub_mul_demazure] at h2
  have h3 : (P - rename (swap i.castSucc i.succ) P).totalDegree ≤ P.totalDegree :=
    (totalDegree_sub _ _).trans (max_le le_rfl (totalDegree_rename_le _ _))
  omega

/-- Lauda's divided difference `(P - sᵢ P) / (Xᵢ - Xᵢ₊₁)` is the negative of `∂ᵢ`. -/
theorem divDiff_eq_neg_demazure (i : Fin n) : divDiff R i = -demazure R i :=
  rfl

/-- Base change: the operator over `R` extends the operator over the integers. -/
theorem map_demazure_int (i : Fin n) (P : MvPolynomial (Fin (n + 1)) ℤ) :
    map (Int.castRingHom R) (demazure ℤ i P) = demazure R i (map (Int.castRingHom R) P) := by
  refine eq_demazure_of_sub_mul_eq R i _ _ ?_
  have h := congrArg (map (Int.castRingHom R)) (sub_mul_demazure ℤ i P)
  rw [map_mul, map_sub, map_sub, map_X, map_X, map_rename] at h
  exact h

end Domain

/-- Two variables over the integers: `∂₀ X₁ = 1`. -/
theorem demazure_int_X_one : demazure ℤ (0 : Fin 1) (X 1) = 1 :=
  demazure_X_succ ℤ (0 : Fin 1)

/-- Two variables over the integers: `∂₀ X₀ = -1`. -/
theorem demazure_int_X_zero : demazure ℤ (0 : Fin 1) (X 0) = -1 :=
  demazure_X_castSucc ℤ (0 : Fin 1)

/-- Two variables over the integers: `∂₀ 1 = 0`. -/
theorem demazure_int_one : demazure ℤ (0 : Fin 1) 1 = 0 :=
  demazure_C ℤ (0 : Fin 1) 1

/-- Two variables over the integers: `∂₀ (X₁²) = X₀ + X₁`. -/
theorem demazure_int_X_one_sq : demazure ℤ (0 : Fin 1) (X 1 ^ 2) = X 0 + X 1 :=
  (eq_demazure_of_sub_mul_eq ℤ (0 : Fin 1) _ _ (by
    rw [map_pow, rename_X]
    show (X 1 - X 0) * (X 0 + X 1) = X 1 ^ 2 - X 0 ^ 2
    ring)).symm

/-- Two variables over the integers: `∂₀ (X₀² X₁) = -(X₀ X₁)`. -/
theorem demazure_int_X_zero_sq_mul_X_one :
    demazure ℤ (0 : Fin 1) (X 0 ^ 2 * X 1) = -(X 0 * X 1) :=
  (eq_demazure_of_sub_mul_eq ℤ (0 : Fin 1) _ _ (by
    rw [map_mul, map_pow, rename_X, rename_X]
    show (X 1 - X 0) * -(X 0 * X 1) = X 0 ^ 2 * X 1 - X 1 ^ 2 * X 0
    ring)).symm

/-- Three variables over the integers: `∂₁ (X₀ X₂²) = X₀ (X₁ + X₂)`, the variable `X₀` passing
through `∂₁`. -/
theorem demazure_int_X_zero_mul_X_two_sq :
    demazure ℤ (1 : Fin 2) (X 0 * X 2 ^ 2) = X 0 * (X 1 + X 2) :=
  (eq_demazure_of_sub_mul_eq ℤ (1 : Fin 2) _ _ (by
    rw [map_mul, map_pow, rename_X, rename_X]
    show (X 2 - X 1) * (X 0 * (X 1 + X 2)) = X 0 * X 2 ^ 2 - X 0 * X 1 ^ 2
    ring)).symm

/-- `∂₀` is not a derivation: `∂₀ (X₁ * X₁)` is not `2 X₁ ∂₀ X₁`. -/
theorem demazure_int_ne_derivation :
    demazure ℤ (0 : Fin 1) (X 1 * X 1) ≠ 2 * X 1 * demazure ℤ (0 : Fin 1) (X 1) := by
  rw [← pow_two, demazure_int_X_one_sq, demazure_int_X_one, mul_one]
  intro h
  have h' := congrArg (eval (fun k : Fin 2 => if k = 0 then (1 : ℤ) else 0)) h
  simp at h'

end DemazureSanity

end MvPolynomial

namespace NilCoxeterAlgebra

namespace RelationSanity

section Semiring

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- Every generator squares to zero. -/
theorem T_mul_self (i : Fin n) : T R i * T R i = 0 := by
  rw [T, ← map_mul, RingQuot.mkAlgHom_rel R (Rel.sq i), map_zero]

/-- Generators whose indices differ by more than one commute, whichever index is larger. -/
theorem T_mul_T_of_far (i j : Fin n) (h : 1 < |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)|) :
    T R i * T R j = T R j * T R i :=
  T_mul_T_comm_of_one_lt_abs_sub R i j h

/-- Neighbouring generators satisfy the braid relation. -/
theorem T_braid (i j : Fin n) (h : (j : ℕ) = i + 1) :
    T R i * T R j * T R i = T R j * T R i * T R j := by
  rw [T, T, ← map_mul, ← map_mul, ← map_mul, ← map_mul, RingQuot.mkAlgHom_rel R (Rel.braid i j h)]

/-- The generators generate the algebra. -/
theorem adjoin_range_T :
    Algebra.adjoin R (Set.range (T R : Fin n → NilCoxeterAlgebra R n)) = ⊤ := by
  have h : Set.range (T R : Fin n → NilCoxeterAlgebra R n) =
      RingQuot.mkAlgHom R (Rel R n) '' Set.range (FreeAlgebra.ι R) := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top,
    AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective R _

/-- The universal property of the presentation: a family `u` in an `R`-algebra with `uᵢ² = 0`,
the braid relation for neighbours and commutation for indices that differ by more than one
extends to exactly one algebra map on `NilCoxeterAlgebra R n`. -/
theorem existsUnique_algHom {A : Type*} [Semiring A] [Algebra R A] (u : Fin n → A)
    (hsq : ∀ i, u i * u i = 0)
    (hbraid : ∀ i j : Fin n, (j : ℕ) = i + 1 → u i * u j * u i = u j * u i * u j)
    (hfar : ∀ i j : Fin n, 1 < |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| → u i * u j = u j * u i) :
    ∃! f : NilCoxeterAlgebra R n →ₐ[R] A, ∀ i, f (T R i) = u i := by
  have hrel : ∀ x y, Rel R n x y → FreeAlgebra.lift R u x = FreeAlgebra.lift R u y :=
    (lift_respects_rel_iff R u).mpr ⟨fun i => by rw [pow_two, hsq i], hbraid, hfar⟩
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R u, fun {x y} => hrel x y⟩, fun i => ?_,
    fun g hg => ?_⟩
  · rw [T, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun i => ?_))
    rw [Function.comp_apply, Function.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    exact hg i

/-- One generator: the nilCoxeter algebra is the algebra of dual numbers `R[ε]`, with `T₀`
going to `ε`. -/
theorem exists_algEquiv_dualNumber :
    ∃ e : NilCoxeterAlgebra R 1 ≃ₐ[R] DualNumber R, e (T R 0) = DualNumber.eps := by
  have hrel : ∀ x y, Rel R 1 x y →
      FreeAlgebra.lift R (fun _ : Fin 1 => (DualNumber.eps : DualNumber R)) x =
        FreeAlgebra.lift R (fun _ : Fin 1 => (DualNumber.eps : DualNumber R)) y := by
    rintro _ _ (⟨i⟩ | ⟨i, j, h⟩ | ⟨i, j, h⟩)
    · rw [map_mul, map_zero, FreeAlgebra.lift_ι_apply, DualNumber.eps_mul_eps]
    · exact absurd h (by omega)
    · exact absurd h (by omega)
  let f : NilCoxeterAlgebra R 1 →ₐ[R] DualNumber R :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun _ : Fin 1 => DualNumber.eps,
      fun {x y} => hrel x y⟩
  let g : DualNumber R →ₐ[R] NilCoxeterAlgebra R 1 :=
    DualNumber.lift ⟨(Algebra.ofId R _, T R 0), T_mul_self R 0,
      fun a => (Algebra.commutes a (T R 0)).symm⟩
  have hf : f (T R 0) = DualNumber.eps := by
    rw [T, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  have hg : g DualNumber.eps = T R 0 := DualNumber.lift_apply_eps _
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · refine DualNumber.algHom_ext ?_
    rw [AlgHom.comp_apply, hg, hf, AlgHom.id_apply]
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun i => ?_))
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    show g (f (T R 0)) = T R 0
    rw [hf, hg]

end Semiring

/-- The action on polynomials sends `Tᵢ` to the divided difference `(P - sᵢ P) / (Xᵢ - Xᵢ₊₁)`. -/
theorem nilCoxeterAction_T (R : Type*) [CommRing R] [IsDomain R] {n : ℕ} (i : Fin n) :
    nilCoxeterAction R (T R i) = divDiff R i := by
  rw [T, nilCoxeterAction, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Three strands over the integers: `∂₀ (X₀²) = X₀ + X₁` for the divided difference. -/
theorem divDiff_zero_X_zero_sq :
    divDiff ℤ (0 : Fin 2) (X 0 ^ 2) = X 0 + X 1 :=
  Schubert.divDiff_eq ℤ 2 0 _ _ (by
    rw [map_pow, rename_X]
    show (X 0 - X 1) * (X 0 + X 1) = X 0 ^ 2 - X 1 ^ 2
    ring)

/-- Three strands over the integers: `∂₁ (X₀²) = 0` for the divided difference. -/
theorem divDiff_one_X_zero_sq : divDiff ℤ (1 : Fin 2) (X 0 ^ 2) = 0 :=
  Schubert.divDiff_eq ℤ 2 1 _ _ (by
    rw [map_pow, rename_X]
    show (X 1 - X 2) * 0 = X 0 ^ 2 - X 0 ^ 2
    ring)

/-- Three strands over the integers: `∂₁ (X₀ + X₁) = 1` for the divided difference. -/
theorem divDiff_one_X_zero_add_X_one : divDiff ℤ (1 : Fin 2) (X 0 + X 1) = 1 :=
  Schubert.divDiff_eq ℤ 2 1 _ _ (by
    rw [map_add, rename_X, rename_X]
    show (X 1 - X 2) * 1 = X 0 + X 1 - (X 0 + X 2)
    ring)

/-- Neighbouring generators do not commute: `T₀ T₁ ≠ T₁ T₀` for two generators over the
integers, seen on the polynomial `X₀²`. -/
theorem T_zero_mul_T_one_ne : T ℤ (0 : Fin 2) * T ℤ 1 ≠ T ℤ 1 * T ℤ 0 := by
  intro h
  have h' := congrArg (fun a => nilCoxeterAction ℤ a (X 0 ^ 2)) h
  simp only [map_mul, nilCoxeterAction_T, Module.End.mul_apply, divDiff_zero_X_zero_sq,
    divDiff_one_X_zero_sq, divDiff_one_X_zero_add_X_one, map_zero] at h'
  exact zero_ne_one h'

/-- The longest word is not zero: `T₀ T₁ T₀ ≠ 0` for two generators over the integers, seen on
the polynomial `X₀² X₁`, which it sends to `1`. -/
theorem T_zero_mul_T_one_mul_T_zero_ne_zero : T ℤ (0 : Fin 2) * T ℤ 1 * T ℤ 0 ≠ 0 := by
  intro h
  have h1 : divDiff ℤ (0 : Fin 2) (X 0 ^ 2 * X 1) = X 0 * X 1 :=
    Schubert.divDiff_eq ℤ 2 0 _ _ (by
      rw [map_mul, map_pow, rename_X, rename_X]
      show (X 0 - X 1) * (X 0 * X 1) = X 0 ^ 2 * X 1 - X 1 ^ 2 * X 0
      ring)
  have h2 : divDiff ℤ (1 : Fin 2) (X 0 * X 1) = X 0 :=
    Schubert.divDiff_eq ℤ 2 1 _ _ (by
      rw [map_mul, rename_X, rename_X]
      show (X 1 - X 2) * X 0 = X 0 * X 1 - X 0 * X 2
      ring)
  have h3 : divDiff ℤ (0 : Fin 2) (X 0) = 1 :=
    Schubert.divDiff_eq ℤ 2 0 _ _ (by
      rw [rename_X]
      show (X 0 - X 1) * 1 = X 0 - X 1
      ring)
  have h' := congrArg (fun a => nilCoxeterAction ℤ a (X 0 ^ 2 * X 1)) h
  simp only [map_mul, nilCoxeterAction_T, Module.End.mul_apply, h1, h2, h3, map_zero,
    LinearMap.zero_apply] at h'
  exact one_ne_zero h'

/-- The braid relation of the two generators over the integers. -/
theorem T_zero_T_one_braid :
    T ℤ (0 : Fin 2) * T ℤ 1 * T ℤ 0 = T ℤ 1 * T ℤ 0 * T ℤ 1 :=
  T_braid ℤ 0 1 rfl

/-- Three generators over the integers: the outer generators `T₀` and `T₂` commute. -/
theorem T_zero_mul_T_two : T ℤ (0 : Fin 3) * T ℤ 2 = T ℤ 2 * T ℤ 0 :=
  T_mul_T_of_far ℤ 0 2 (by decide)

end RelationSanity

end NilCoxeterAlgebra

end
