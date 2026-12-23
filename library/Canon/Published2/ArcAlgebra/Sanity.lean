/-
Tests for the arc algebras of a commutative Frobenius algebra.
-/
import Canon.Lemmas.Links2.ArcAlgebra.Connected
import Canon.Lemmas.Links2.ArcAlgebra.Khovanov
import Canon.Lemmas.Links2.ArcAlgebra.Trace
import Canon.Published2.ArcAlgebra

/-!
# Tests for the arc algebras

* For one arc the arc algebra is `A` itself, with its trace.
* For Khovanov's Frobenius algebra and the crossingless matchings it is Khovanov's arc algebra `Hⁿ`,
  whose trace is the sum of the coefficients of the labellings of `W(a)a` by `X` alone.
* With its trace every arc algebra is a symmetric algebra, and for Khovanov's Frobenius algebra the
  labellings of the circles by `1` and `X` have the opposed labellings as dual basis.
* The algebra `A²` over Khovanov's Frobenius algebra has rank twelve and is not commutative.
-/

namespace Published2.ArcAlgebra.Sanity

open scoped TensorProduct DualNumber
open PiTensorProduct (tprod)

section General

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A]

/-- **One arc**: the arc algebra is `A`, and its trace is that of `A`. -/
theorem exists_algEquiv : ∃ e : A ≃ₐ[R] ArcAlgebra R A fun _ : Unit => Equiv.refl Unit,
    ∀ x, e x () () = (tprod R fun _ => x) ∧ ArcAlgebra.trace R A _ (e x) = Coalgebra.counit x := by
  let : Unique (Circle (Equiv.refl Unit) (Equiv.refl Unit)) :=
    inferInstanceAs (Unique (Quotient _))
  let l : A ≃ₗ[R] ArcAlgebra R A fun _ : Unit => Equiv.refl Unit :=
    { toFun := fun x _ _ => (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ => A)
        (default : Circle (Equiv.refl Unit) (Equiv.refl Unit))).symm x
      invFun := fun f => PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ => A)
        (default : Circle (Equiv.refl Unit) (Equiv.refl Unit)) (f () ())
      left_inv := fun x => LinearEquiv.apply_symm_apply _ x
      right_inv := fun f => funext fun _ => funext fun _ => LinearEquiv.symm_apply_apply _ (f () ())
      map_add' := fun x y => funext fun _ => funext fun _ => map_add _ x y
      map_smul' := fun r x => funext fun _ => funext fun _ => map_smul _ r x }
  have hl : ∀ x, l x () () = tprod R fun _ => x := fun x =>
    PiTensorProduct.subsingletonEquiv_symm_apply' _ x
  have hmul : ∀ x y, l (x * y) = l x * l y := fun x y => by
    refine funext fun _ => funext fun _ => (hl _).trans (Eq.trans ?_ (Fintype.sum_unique _).symm)
    exact (mulSummand_refl_unit x y).symm.trans (by rw [← hl, ← hl])
  refine ⟨AlgEquiv.ofLinearEquiv l ?_ hmul, fun x => ⟨hl x, ?_⟩⟩
  · simpa using (hmul 1 (l.symm 1)).symm
  · refine (Fintype.sum_unique fun a => FrobeniusAlgebra.counitPow (Coalgebra.counit : A →ₗ[R] R) _
      (l x a a)).trans ?_
    refine (congrArg _ (hl x)).trans ((FrobeniusAlgebra.counitPow_tprod _ _).trans ?_)
    exact Fintype.prod_unique _

variable {P Q ι : Type*} [Finite P] [Fintype ι] [DecidableEq ι] (m : ι → (P ≃ Q))

/-- The arc algebras are **symmetric algebras**. -/
theorem trace_mul_comm_and_nondegenerate :
    (∀ x y : ArcAlgebra R A m, ArcAlgebra.trace R A m (x * y) = ArcAlgebra.trace R A m (y * x)) ∧
      ∀ x : ArcAlgebra R A m, (∀ y, ArcAlgebra.trace R A m (x * y) = 0) → x = 0 :=
  ⟨trace_mul_comm R A m, eq_zero_of_trace_mul_eq_zero R A m⟩

/-- The product of `F_A(W(c)b')` and `F_A(W(b)a)` is **zero** for different members `b'` and `b`. -/
theorem single_mul_single_of_ne {b b' : ι} (h : b' ≠ b) (c a : ι) (y : Summand R A (m c) (m b'))
    (x : Summand R A (m b) (m a)) : single R A m c b' y * single R A m b a x = 0 := by
  refine funext fun c' => funext fun a' => Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : d = b
  · rw [single_of_ne R A m y (.inr fun h' => h (h'.symm.trans hd)), LinearMap.map_zero₂]
  · rw [single_of_ne R A m x (.inl hd), map_zero]

end General

section Khovanov

attribute [local instance] KhovanovB.coalgebra KhovanovB.frobeniusAlgebra_coalgebra

/-- The tensor power of the trace of Khovanov's Frobenius algebra is the coefficient of the labelling
by the generator alone. -/
theorem counitPow_eq_evalAt {C : Type*} [Fintype C] (x : ⨂[ℤ] _ : C, ℤ[ε]) :
    FrobeniusAlgebra.counitPow (Coalgebra.counit : ℤ[ε] →ₗ[ℤ] ℤ) C x =
      LabelTensor.evalAt (fun _ => true) x := by
  refine LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)) x
  exact (FrobeniusAlgebra.counitPow_tprod _ y).trans (LabelTensor.evalAt_tprod (fun _ => true) y).symm

/-- **Khovanov's arc algebra** `Hⁿ` with its trace. -/
theorem exists_ringEquiv (n : ℕ) :
    ∃ e : ArcAlgebra ℤ ℤ[ε] (ofMatching (n := n)) ≃+* KhovanovArc.ArcAlgebra n,
      ∀ x, ArcAlgebra.trace ℤ ℤ[ε] _ x =
        ∑ a, (e x : KhovanovArc.CoordinateVector n) ⟨(a, a), fun _ => true⟩ :=
  ⟨khovanovEquiv n, fun x => Finset.sum_congr rfl fun a _ => counitPow_eq_evalAt (x a a)⟩

/-- The opposed labellings are **dual** for the trace. -/
theorem trace_single_mul_single {P Q ι : Type*} [Finite P] [Fintype ι] [DecidableEq ι]
    (m : ι → (P ≃ Q)) (b a : ι) (ℓ : Circle (m b) (m a) → Bool) (ℓ' : Circle (m a) (m b) → Bool) :
    ArcAlgebra.trace ℤ ℤ[ε] m (single ℤ ℤ[ε] m b a (LabelTensor.pure ℓ) *
      single ℤ ℤ[ε] m a b (LabelTensor.pure ℓ')) =
        if ∀ C, ℓ' (Circle.mirror (m b) (m a) C) = !ℓ C then 1 else 0 := by
  rw [trace_mul_single, single_same]
  have h : ∀ i j : Bool, Coalgebra.counit (R := ℤ) (LabelTensor.vec i * LabelTensor.vec j) =
      if j = !i then 1 else 0 := by
    intro i j
    change KhovanovB.counit ℤ _ = _
    cases i <;> cases j <;> simp [LabelTensor.vec, KhovanovB.counit]
  refine (pairing_tprod ℤ ℤ[ε] _ _ _ _).trans ?_
  simp only [h, Fintype.prod_ite_zero, Finset.prod_const_one]

/-- The algebra `A²` has **rank twelve**. -/
theorem finrank_two : Module.finrank ℤ (ArcAlgebra ℤ ℤ[ε] (id : (Fin 2 ≃ Fin 2) → _)) = 12 := by
  have h1 : ∀ b a : Fin 2 ≃ Fin 2, Module.finrank ℤ ((Circle b a → Bool) → ℤ) =
      if b = a then 4 else 2 := by
    intro b a
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_bool]
    split_ifs with h
    · rw [h, card_circle_eq_natCard]
      simp
    · have h2 : ∀ b a : Fin 2 ≃ Fin 2, b ≠ a → ∀ p q, Equiv.Perm.SameCycle (a.trans b.symm) p q := by
        decide
      rw [Fintype.card_eq_one_iff.2 ⟨Circle.mk _ _ 0, fun C => ?_⟩, pow_one]
      induction C using Quotient.inductionOn with | _ p => exact Quotient.sound (h2 b a h p 0)
  let e : ArcAlgebra ℤ ℤ[ε] (id : (Fin 2 ≃ Fin 2) → _) ≃ₗ[ℤ]
      ∀ b a : Fin 2 ≃ Fin 2, (Circle b a → Bool) → ℤ :=
    LinearEquiv.piCongrRight fun b => LinearEquiv.piCongrRight fun a => tensorPowerEquiv (Circle b a)
  refine e.finrank_eq.trans ((Module.finrank_pi_fintype ℤ).trans ((Finset.sum_congr rfl fun b _ =>
    (Module.finrank_pi_fintype ℤ).trans (Finset.sum_congr rfl fun a _ => h1 b a)).trans ?_))
  decide

/-- A **row** of zeros of the first factor is one of the product. -/
theorem mul_apply_eq_zero : ∀ x y : ArcAlgebra ℤ ℤ[ε] (id : (Fin 2 ≃ Fin 2) → _), ∀ c,
    (∀ b, x c b = 0) → ∀ a, (x * y) c a = 0 :=
  fun x y c h a => Finset.sum_eq_zero fun b _ => by rw [h b, LinearMap.map_zero₂]

/-- The trace of the tensor square of the generator on **two circles** is one. -/
theorem trace_eps : ArcAlgebra.trace ℤ ℤ[ε] (fun _ : Unit => Equiv.refl (Fin 2))
    (fun _ _ => tprod ℤ fun _ => ε) = 1 := by
  refine (Fintype.sum_unique fun _ : Unit =>
    FrobeniusAlgebra.counitPow (Coalgebra.counit : ℤ[ε] →ₗ[ℤ] ℤ)
      (Circle (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2))) (tprod ℤ fun _ => ε)).trans ?_
  have h : Coalgebra.counit (R := ℤ) (ε : ℤ[ε]) = 1 := by
    simpa [KhovanovArc.pieceValue] using counit_pow_mul_pow 0 1
  simp [h, FrobeniusAlgebra.counitPow_tprod]

/-- The algebra `A²` is **not commutative**. -/
theorem exists_mul_ne_mul :
    ∃ x y : ArcAlgebra ℤ ℤ[ε] (id : (Fin 2 ≃ Fin 2) → _), x * y ≠ y * x := by
  refine ⟨single ℤ ℤ[ε] id 1 1 1, single ℤ ℤ[ε] id 1 (Equiv.swap 0 1) (tprod ℤ fun _ => 1), ?_⟩
  rw [single_mul_single, one_mulSummand, single_mul_single_of_ne id (by decide)]
  intro h
  have h1 : (tprod ℤ fun _ : Circle (1 : Fin 2 ≃ Fin 2) (Equiv.swap 0 1) => (1 : ℤ[ε])) = 0 :=
    (single_same ℤ ℤ[ε] id 1 (Equiv.swap 0 1) _).symm.trans
      (congrFun (congrFun h 1) (Equiv.swap 0 1))
  simpa [LabelTensor.coeff] using congrArg (LabelTensor.evalAt fun _ => false) h1

end Khovanov

end Published2.ArcAlgebra.Sanity
