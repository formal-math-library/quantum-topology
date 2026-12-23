/-
Tests for the primitive elements of a bialgebra.
-/
import Canon.RingTheory.Bialgebra.Basic
import Canon.RingTheory.Bialgebra.PrimitiveElement
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Tests for primitive elements

* Examples: the generators `ι m` of the symmetric algebra `Sym(M)` are primitive.
* Non-examples: the unit of the ground ring, any group-like element, and the square of a
  generator of `Sym(ℚ)` are not primitive; the bialgebra `A` itself has no primitive element
  besides `0`.
* Properties: the counit vanishes on primitive elements, and the commutator `x y - y x` of two
  primitive elements is primitive.
* Link: the primitive elements are the skew-primitive elements for the pair of group-like
  elements `(1, 1)`; the predicate and the submodule agree with `IsPrimitiveElem` and
  `Bialgebra.primitives` of the library's file on bialgebras.
-/

namespace Bialgebra.PrimitiveElementSanity

open scoped TensorProduct

variable (A : Type*) [CommRing A]

/-! ### The submodule and the predicate -/

/-- The submodule `Prim(H)` consists of the primitive elements. -/
theorem mem_primitiveSubmodule_iff {H : Type*} [Ring H] [Bialgebra A H] (x : H) :
    x ∈ primitiveSubmodule A H ↔ IsPrimitiveElem A x :=
  Iff.rfl

/-- Primitive elements are the skew-primitive elements for the group-like elements `1`, `1`. -/
theorem isPrimitiveElem_iff_isSkewPrimitiveElem {H : Type*} [Ring H] [Bialgebra A H] (x : H) :
    IsPrimitiveElem A x ↔ IsSkewPrimitiveElem A (1 : GroupLike A H) 1 x := by
  unfold IsPrimitiveElem IsSkewPrimitiveElem
  rw [GroupLike.val_one, add_comm]

/-- The submodule `Prim(H)` is the submodule of `(1, 1)`-skew-primitive elements. -/
theorem primitiveSubmodule_eq_skewPrimitive (H : Type*) [Ring H] [Bialgebra A H] :
    primitiveSubmodule A H = Coalgebra.skewPrimitive A (1 : GroupLike A H) 1 :=
  Submodule.ext fun x => isPrimitiveElem_iff_isSkewPrimitiveElem A x

/-- Link with the predicate of the same name outside the namespace, from the library's file on
bialgebras: the two say the same. -/
theorem isPrimitiveElem_iff_root {H : Type*} [Ring H] [Bialgebra A H] (x : H) :
    IsPrimitiveElem A x ↔ _root_.IsPrimitiveElem A x :=
  Iff.rfl

/-- Link with the submodule of primitive elements of the library's file on bialgebras, given
there as the locus where the comultiplication agrees with `x ↦ x ⊗ 1 + 1 ⊗ x`: the two
submodules are equal. -/
theorem primitiveSubmodule_eq_primitives (H : Type*) [Ring H] [Bialgebra A H] :
    primitiveSubmodule A H = primitives A H := by
  ext x
  simp only [mem_primitiveSubmodule_iff, IsPrimitiveElem, primitives, LinearMap.mem_eqLocus,
    LinearMap.add_apply, LinearMap.flip_apply, TensorProduct.mk_apply]

/-! ### Examples -/

/-- The generators of the symmetric algebra are primitive. -/
theorem isPrimitiveElem_ι (M : Type*) [AddCommGroup M] [Module A M] (m : M) :
    IsPrimitiveElem A (SymmetricAlgebra.ι A M m) :=
  SymmetricAlgebra.comul_ι A M m

/-- The generators of the symmetric algebra lie in `Prim(Sym(M))`. -/
theorem ι_mem_primitiveSubmodule (M : Type*) [AddCommGroup M] [Module A M] (m : M) :
    SymmetricAlgebra.ι A M m ∈ primitiveSubmodule A (SymmetricAlgebra A M) :=
  isPrimitiveElem_ι A M m

/-- The generator of `Sym(ℚ)` is a primitive element other than `0`. -/
theorem ι_one_ne_zero : SymmetricAlgebra.ι ℚ ℚ 1 ≠ 0 := by
  intro h
  have h1 := congrArg (SymmetricAlgebra.lift (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) h
  rw [SymmetricAlgebra.lift_ι_apply, map_zero] at h1
  exact one_ne_zero h1

/-! ### Properties -/

/-- The counit vanishes on every primitive element. -/
theorem counit_eq_zero_of_isPrimitiveElem {H : Type*} [Ring H] [Bialgebra A H] {x : H}
    (hx : IsPrimitiveElem A x) : Coalgebra.counit (R := A) x = 0 := by
  have h1 := Coalgebra.rTensor_counit_comul (R := A) x
  rw [hx, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Bialgebra.counit_one] at h1
  have h2 : Coalgebra.counit (R := A) x ⊗ₜ[A] (1 : H) = 0 := by
    simpa using h1
  have h3 := congrArg (fun t => Coalgebra.counit (R := A) (TensorProduct.lid A H t)) h2
  simpa using h3

/-- The commutator `x y - y x` of two primitive elements is primitive. -/
theorem isPrimitiveElem_commutator {H : Type*} [Ring H] [Bialgebra A H] {x y : H}
    (hx : IsPrimitiveElem A x) (hy : IsPrimitiveElem A y) :
    IsPrimitiveElem A (x * y - y * x) := by
  unfold IsPrimitiveElem at hx hy ⊢
  rw [map_sub, Bialgebra.comul_mul, Bialgebra.comul_mul, hx, hy]
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-! ### Non-examples -/

/-- A group-like element of a bialgebra over a nontrivial ring is not primitive. -/
theorem not_isPrimitiveElem_of_isGroupLikeElem [Nontrivial A] {H : Type*} [Ring H]
    [Bialgebra A H] {x : H} (hx : IsGroupLikeElem A x) : ¬ IsPrimitiveElem A x := by
  intro h
  have h1 := counit_eq_zero_of_isPrimitiveElem A h
  rw [hx.counit_eq_one] at h1
  exact one_ne_zero h1

/-- The unit of a nontrivial ring `A`, seen as a bialgebra over itself, is not primitive. -/
theorem not_isPrimitiveElem_one [Nontrivial A] : ¬ IsPrimitiveElem A (1 : A) := by
  intro h
  have h1 := counit_eq_zero_of_isPrimitiveElem A h
  rw [Bialgebra.counit_one] at h1
  exact one_ne_zero h1

/-- The bialgebra `A` has no primitive element besides `0`. -/
theorem primitiveSubmodule_self : primitiveSubmodule A A = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h1 := counit_eq_zero_of_isPrimitiveElem A hx
  rw [Submodule.mem_bot]
  simpa using h1

/-- The square of the generator of `Sym(ℚ)` is not primitive: its comultiplication has the
cross term `2 x ⊗ x`. -/
theorem sq_ι_notMem_primitiveSubmodule :
    SymmetricAlgebra.ι ℚ ℚ 1 * SymmetricAlgebra.ι ℚ ℚ 1 ∉
      primitiveSubmodule ℚ (SymmetricAlgebra ℚ ℚ) := by
  intro h
  have h1 : Coalgebra.comul (R := ℚ) (SymmetricAlgebra.ι ℚ ℚ 1 * SymmetricAlgebra.ι ℚ ℚ 1) =
      (SymmetricAlgebra.ι ℚ ℚ 1 * SymmetricAlgebra.ι ℚ ℚ 1) ⊗ₜ[ℚ] 1 +
        1 ⊗ₜ[ℚ] (SymmetricAlgebra.ι ℚ ℚ 1 * SymmetricAlgebra.ι ℚ ℚ 1) := h
  rw [Bialgebra.comul_mul, SymmetricAlgebra.comul_ι] at h1
  have h2 := congrArg ((Algebra.TensorProduct.lmul' ℚ).comp
    (Algebra.TensorProduct.map (SymmetricAlgebra.lift (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
      (SymmetricAlgebra.lift (LinearMap.id : ℚ →ₗ[ℚ] ℚ)))) h1
  simp only [map_mul, map_add, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, SymmetricAlgebra.lift_ι_apply, LinearMap.id_apply,
    map_one] at h2
  norm_num at h2

end Bialgebra.PrimitiveElementSanity
