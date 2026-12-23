import Canon.RingTheory.PolynomialLaw.Determinant
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Order
import Mathlib.GroupTheory.Perm.Sign

universe u

open scoped TensorProduct Polynomial

open Polynomial

namespace PolynomialLaw.Sanity

attribute [-simp] PolynomialLaw.toFun'_eq_toFun

section Helpers

variable {A : Type u} [CommSemiring A]

/-- The polynomial law `S ⊗[A] R → S ⊗[A] B`, `s ⊗ r ↦ s ⊗ φ r`, of an algebra map `φ`. -/
noncomputable def algHomLaw {R B : Type*} [Semiring R] [Algebra A R] [Semiring B] [Algebra A B]
    (φ : R →ₐ[A] B) : R →ₚₗ[A] B where
  toFun' S _ _ := fun x ↦ Algebra.TensorProduct.map (AlgHom.id S S) φ x
  isCompat' ψ := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s r => simp [Algebra.TensorProduct.map_tmul]
    | add x y hx hy => simp_all [map_add]

/-- The constant polynomial law `1 : M →ₚₗ[A] A`. -/
noncomputable def constOneLaw (M : Type*) [AddCommMonoid M] [Module A M] : M →ₚₗ[A] A where
  toFun' S _ _ := fun _ ↦ 1
  isCompat' ψ := by
    funext x
    simp [Algebra.TensorProduct.one_def]

@[simp]
theorem algHomLaw_toFun'_apply {R B : Type*} [Semiring R] [Algebra A R] [Semiring B]
    [Algebra A B] (φ : R →ₐ[A] B) (S : Type u) [CommSemiring S] [Algebra A S] (x : S ⊗[A] R) :
    (algHomLaw φ).toFun' S x = Algebra.TensorProduct.map (AlgHom.id S S) φ x := rfl

@[simp]
theorem constOneLaw_toFun'_apply (M : Type*) [AddCommMonoid M] [Module A M] (S : Type u)
    [CommSemiring S] [Algebra A S] (x : S ⊗[A] M) : (constOneLaw M).toFun' S x = 1 := rfl

/-- Evaluation `ℤ ⊗[ℤ] ℤ → ℤ` as a ring map (used to read off integer identities). -/
noncomputable def intTensorEval : ℤ ⊗[ℤ] ℤ →+* ℤ :=
  (Algebra.TensorProduct.lid ℤ ℤ).toRingEquiv.toRingHom

theorem intTensorEval_tmul (a b : ℤ) : intTensorEval (a ⊗ₜ[ℤ] b) = a * b :=
  Algebra.TensorProduct.lid_tmul a b

end Helpers

section PolynomialLaw

variable {A : Type u} [CommSemiring A]

/-- The zero law between `A`-algebras is multiplicative: multiplicativity does not ask `1 ↦ 1`. -/
theorem isMultiplicative_zero {R B : Type*} [Semiring R] [Algebra A R] [Semiring B]
    [Algebra A B] : (0 : R →ₚₗ[A] B).IsMultiplicative := by
  intro S _ _ x y
  simp

/-- The constant law `2 : ℤ →ₚₗ[ℤ] ℤ` is not multiplicative (`2 ≠ 2 * 2`). -/
theorem not_isMultiplicative_two_smul_constOneLaw :
    ¬ ((2 : ℤ) • constOneLaw ℤ : ℤ →ₚₗ[ℤ] ℤ).IsMultiplicative := by
  intro h
  have h1 := h ℤ 1 1
  simp only [smul_def, Pi.smul_apply, constOneLaw_toFun'_apply, Algebra.TensorProduct.one_def,
    TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul] at h1
  have h2 := congrArg intTensorEval h1
  simp only [intTensorEval_tmul] at h2
  norm_num at h2

/-- The base change of an `A`-algebra map is homogeneous of degree `1`. -/
theorem algHomLaw_isHomogeneous_one {R B : Type*} [Semiring R] [Algebra A R] [Semiring B]
    [Algebra A B] (φ : R →ₐ[A] B) : (algHomLaw φ).IsHomogeneous 1 := by
  intro S _ _ s x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t r => simp [TensorProduct.smul_tmul', Algebra.TensorProduct.map_tmul]
  | add x y hx hy => simp_all [smul_add]

/-- The identity law of `ℤ` (as `algHomLaw`) is not homogeneous of degree `2`. -/
theorem not_isHomogeneous_two_algHomLaw_id :
    ¬ (algHomLaw (AlgHom.id ℤ ℤ)).IsHomogeneous 2 := by
  intro h
  have h1 := h ℤ 2 1
  simp only [algHomLaw_toFun'_apply, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul',
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at h1
  have h2 := congrArg intTensorEval h1
  simp only [intTensorEval_tmul] at h2
  norm_num at h2

/-- The constant law `1` is homogeneous of degree `0` and not of degree `1`. -/
theorem constOneLaw_isHomogeneous_zero_not_one :
    (constOneLaw ℤ : ℤ →ₚₗ[ℤ] ℤ).IsHomogeneous 0 ∧
      ¬ (constOneLaw ℤ : ℤ →ₚₗ[ℤ] ℤ).IsHomogeneous 1 := by
  refine ⟨fun S _ _ s m ↦ by simp, fun h ↦ ?_⟩
  have h1 := h ℤ 2 1
  simp only [constOneLaw_toFun'_apply, Algebra.TensorProduct.one_def,
    TensorProduct.smul_tmul'] at h1
  have h2 := congrArg intTensorEval h1
  simp only [intTensorEval_tmul] at h2
  norm_num at h2

end PolynomialLaw

section Determinant

variable {A : Type u} [CommSemiring A]

/-- The constant law `1` on any `A`-algebra is a `0`-dimensional determinant. -/
theorem isDeterminant_constOneLaw_zero {R : Type*} [Semiring R] [Algebra A R] :
    (constOneLaw R : R →ₚₗ[A] A).IsDeterminant 0 where
  isMultiplicative S _ _ x y := by simp
  map_one S _ _ := rfl
  isHomogeneous S _ _ s m := by simp

/-- Over a nonzero ring the zero law is not a determinant of any dimension. -/
theorem not_isDeterminant_zero [Nontrivial A] {R : Type*} [Semiring R] [Algebra A R] (d : ℕ) :
    ¬ (0 : R →ₚₗ[A] A).IsDeterminant d := by
  intro h
  have h1 := congrArg (Algebra.TensorProduct.lid A A) (h.map_one A)
  simp [zero_def] at h1

/-- For an `A`-algebra map `φ : R →ₐ[A] A` (e.g. `det ∘ χ` for a character `χ` of a group),
the base change is a `1`-dimensional determinant. -/
theorem isDeterminant_algHomLaw {R : Type*} [Semiring R] [Algebra A R] (φ : R →ₐ[A] A) :
    (algHomLaw φ).IsDeterminant 1 where
  isMultiplicative S _ _ x y := by simp
  map_one S _ _ := by simp
  isHomogeneous := algHomLaw_isHomogeneous_one φ

end Determinant

section Charpoly

variable {A : Type u} [CommRing A]

/-- The characteristic polynomial of `r` under `algHomLaw φ` is `1 - φ(r) X`. -/
theorem charpoly_algHomLaw {R : Type*} [Ring R] [Algebra A R] (φ : R →ₐ[A] A) (r : R) :
    (algHomLaw φ).charpoly r = 1 - C (φ r) * X := by
  simp [charpoly, Algebra.TensorProduct.one_def, Algebra.TensorProduct.map_tmul,
    TensorProduct.rid_tmul, Polynomial.smul_eq_C_mul]

/-- Test, `d = 1`: for a character `χ : G →* A`, the determinant `det ∘ χ` has characteristic
polynomial `D(1 - X g) = 1 - χ(g) X`, the usual one of the 1-dimensional representation `χ`. -/
theorem charpoly_algHomLaw_lift_of {G : Type*} [Group G] (χ : G →* A) (g : G) :
    (algHomLaw (MonoidAlgebra.lift A A G χ)).charpoly (MonoidAlgebra.of A G g) =
      1 - C (χ g) * X := by
  rw [charpoly_algHomLaw, MonoidAlgebra.lift_of]

/-- The determinant of the trivial character is continuous, for any topologies. -/
theorem isContinuousCharpoly_trivial [TopologicalSpace A] {G : Type*} [Group G]
    [TopologicalSpace G] : (algHomLaw (MonoidAlgebra.lift A A G 1)).IsContinuousCharpoly := by
  intro i
  simp only [charpoly_algHomLaw_lift_of, MonoidHom.one_apply]
  exact continuous_const

/-- The determinant of the inclusion `ℤˣ → ℤ` is not continuous when `ℤˣ` is indiscrete and `ℤ`
is discrete: its `X`-coefficient `g ↦ -g` is not constant. -/
theorem not_isContinuousCharpoly_units_int :
    letI : TopologicalSpace ℤ := ⊥
    letI : TopologicalSpace ℤˣ := ⊤
    ¬ (algHomLaw (MonoidAlgebra.lift ℤ ℤ ℤˣ (Units.coeHom ℤ))).IsContinuousCharpoly := by
  let tZ : TopologicalSpace ℤ := ⊥
  let : TopologicalSpace ℤˣ := ⊤
  have : DiscreteTopology ℤ := ⟨rfl⟩
  intro h
  have hc := h 1
  simp only [charpoly_algHomLaw_lift_of, Units.coeHom_apply] at hc
  rcases (TopologicalSpace.isOpen_top_iff _).mp
      ((isOpen_discrete ({-1} : Set ℤ)).preimage hc) with h0 | h0
  · have := Set.ext_iff.mp h0 1
    simp [Polynomial.coeff_one] at this
  · have := Set.ext_iff.mp h0 (-1)
    simp [Polynomial.coeff_one] at this

end Charpoly

section Plumbing

variable {A : Type u} [CommSemiring A]

/-- `rTensor` of an algebra map, read as `Algebra.TensorProduct.map`. -/
theorem rTensor_toLinearMap_eq_tensorProductMap {S S' B : Type*} [CommSemiring S] [Algebra A S]
    [CommSemiring S'] [Algebra A S'] [Semiring B] [Algebra A B] (f : S →ₐ[A] S')
    (x : S ⊗[A] B) :
    f.toLinearMap.rTensor B x = Algebra.TensorProduct.map f (AlgHom.id A B) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s b => simp [Algebra.TensorProduct.map_tmul]
  | add x y hx hy => simp_all [map_add]

/-- `TensorProduct.rid A B` is multiplicative. -/
theorem tensorProductRid_mul {B : Type*} [CommSemiring B] [Algebra A B] (a b : B ⊗[A] A) :
    TensorProduct.rid A B (a * b) = TensorProduct.rid A B a * TensorProduct.rid A B b := by
  have h : ∀ z : B ⊗[A] A, TensorProduct.rid A B z = Algebra.TensorProduct.rid A A B z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s b => simp
    | add x y hx hy => simp_all [map_add]
  rw [h, h, h, map_mul]

end Plumbing

section DetS3

variable {A : Type u} [CommSemiring A]

/-- The law `x ↦ φ_S(x) * ψ_S(x)`: the determinant of the diagonal representation
`φ ⊕ ψ : R → M₂(A)` of two `A`-algebra maps `φ ψ : R →ₐ[A] A`. -/
noncomputable def algHomPairDetLaw {R : Type*} [Semiring R] [Algebra A R] (φ ψ : R →ₐ[A] A) :
    R →ₚₗ[A] A where
  toFun' S _ _ := fun x ↦ (algHomLaw φ).toFun' S x * (algHomLaw ψ).toFun' S x
  isCompat' f := by
    funext x
    simp only [Function.comp_apply, rTensor_toLinearMap_eq_tensorProductMap, map_mul]
    rw [← rTensor_toLinearMap_eq_tensorProductMap, ← rTensor_toLinearMap_eq_tensorProductMap,
      isCompat_apply', isCompat_apply']
    simp only [rTensor_toLinearMap_eq_tensorProductMap]

theorem algHomPairDetLaw_toFun'_apply {R : Type*} [Semiring R] [Algebra A R]
    (φ ψ : R →ₐ[A] A) (S : Type u) [CommSemiring S] [Algebra A S] (x : S ⊗[A] R) :
    (algHomPairDetLaw φ ψ).toFun' S x = (algHomLaw φ).toFun' S x * (algHomLaw ψ).toFun' S x :=
  rfl

/-- `det ∘ (φ ⊕ ψ)` is a `2`-dimensional determinant. -/
theorem isDeterminant_algHomPairDetLaw {R : Type*} [Semiring R] [Algebra A R]
    (φ ψ : R →ₐ[A] A) : (algHomPairDetLaw φ ψ).IsDeterminant 2 where
  isMultiplicative S _ _ x y := by
    simp only [algHomPairDetLaw_toFun'_apply, algHomLaw_toFun'_apply, map_mul]
    exact mul_mul_mul_comm _ _ _ _
  map_one S _ _ := by simp [algHomPairDetLaw_toFun'_apply]
  isHomogeneous S _ _ s x := by
    rw [algHomPairDetLaw_toFun'_apply, algHomPairDetLaw_toFun'_apply,
      algHomLaw_isHomogeneous_one φ, algHomLaw_isHomogeneous_one ψ, pow_one,
      smul_mul_smul_comm, pow_two]

/-- The trivial character `ℤ[S₃] → ℤ`. -/
noncomputable def trivCharPermThree : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) →ₐ[ℤ] ℤ :=
  MonoidAlgebra.lift ℤ ℤ (Equiv.Perm (Fin 3)) 1

/-- The sign character `ℤ[S₃] → ℤ`. -/
noncomputable def signCharPermThree : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) →ₐ[ℤ] ℤ :=
  MonoidAlgebra.lift ℤ ℤ (Equiv.Perm (Fin 3)) ((Units.coeHom ℤ).comp Equiv.Perm.sign)

/-- `det ∘ ρ : ℤ[S₃] →ₚₗ[ℤ] ℤ` for the 2-dimensional representation `ρ = 1 ⊕ sgn` of `S₃`. -/
noncomputable def detTrivSignPermThreeLaw : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) →ₚₗ[ℤ] ℤ :=
  algHomPairDetLaw trivCharPermThree signCharPermThree

/-- The determinant `det ∘ (1 ⊕ sgn)` of the symmetric group `S₃` with values in `ℤ`: a
`2`-dimensional determinant in the sense of Chenevier, the determinant of the 2-dimensional
representation `1 ⊕ sgn : S₃ → GL₂(ℤ)` (the example `D = det ∘ ρ` of the definition, at `d = 2`). It is not
the constant law `1` nor the zero law: a transposition has characteristic polynomial `1 - X²`
(`charpoly_detTrivSignPermThreeLaw_swap`).

See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, Definition V.1.8.
Catalogue: nt-def-determinant-in-the-sense-of-chenevier-lafforgue. -/
theorem detS3_prepWitness : detTrivSignPermThreeLaw.IsDeterminant 2 :=
  isDeterminant_algHomPairDetLaw trivCharPermThree signCharPermThree

/-- The characteristic polynomial of `g` under `det ∘ (1 ⊕ sgn)` is `(1 - X)(1 - sgn(g) X)`. -/
theorem charpoly_detTrivSignPermThreeLaw (g : Equiv.Perm (Fin 3)) :
    (detTrivSignPermThreeLaw : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) →ₚₗ[ℤ] ℤ).charpoly
        (MonoidAlgebra.of ℤ _ g) =
      (1 - X) * (1 - C ((Equiv.Perm.sign g : ℤˣ) : ℤ) * X) := by
  have h (φ : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) →ₐ[ℤ] ℤ) :
      TensorProduct.rid ℤ ℤ[X] ((algHomLaw φ).toFun' ℤ[X]
        (1 - (X : ℤ[X]) ⊗ₜ[ℤ] MonoidAlgebra.of ℤ _ g)) =
        (algHomLaw φ).charpoly (MonoidAlgebra.of ℤ _ g) := rfl
  rw [charpoly, detTrivSignPermThreeLaw, algHomPairDetLaw_toFun'_apply, tensorProductRid_mul,
    h, h, charpoly_algHomLaw, charpoly_algHomLaw]
  simp [trivCharPermThree, signCharPermThree]

/-- The determinant `det ∘ (1 ⊕ sgn)` is genuinely 2-dimensional: a transposition has
characteristic polynomial `1 - X²`, of degree `2`.
Catalogue: nt-def-determinant-in-the-sense-of-chenevier-lafforgue. -/
theorem charpoly_detTrivSignPermThreeLaw_swap :
    (detTrivSignPermThreeLaw : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) →ₚₗ[ℤ] ℤ).charpoly
        (MonoidAlgebra.of ℤ _ (Equiv.swap 0 1)) = 1 - X ^ 2 := by
  rw [charpoly_detTrivSignPermThreeLaw, Equiv.Perm.sign_swap (by decide)]
  simp only [Units.val_neg, Units.val_one, map_neg, map_one]
  ring

end DetS3

end PolynomialLaw.Sanity
