import Canon.CategoryTheory.Bicategory.FullyDualizable
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Bimodules and the first terms of the standard complex of an algebra

The diagonal bimodule of an algebra, the commutators of a bimodule, and the standard complex in
degrees at most two, with the map `α` from the algebra to its first homology.  The groups
`HH_{p,q}(A; M)` and `HH^{p,q}(A; M)` are `Algebra.GradedHochschildHomology` and
`Algebra.GradedHochschildCohomology`.
-/

universe u v

open TensorProduct CategoryTheory

namespace Algebra

section Bimodule

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]

/-- The algebra `A` as a bimodule over itself, i.e. as a module over
`Aᵉ = A ⊗[R] Aᵐᵒᵖ` with `(a ⊗ bᵒᵖ) • x = a x b`; `HH_*(A) = HH_*(A; A)`. Ungraded: the action
carries no Koszul sign `(-1)^{|b||x|}`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, §IX.1.
See more: Ginzburg, Lectures on noncommutative geometry, arXiv:math/0506603, §5.1; Kaygun,
Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology, arXiv:1103.4377.
Catalogue: ht-def-hochschild-homology. -/
noncomputable def selfBimodule : ModuleCat.{u} (EnvelopingAlgebra R A) :=
  letI : Module (EnvelopingAlgebra R A) A := TensorProduct.Algebra.module
  ModuleCat.of _ A

/-- The commutator submodule `[A, N]`, spanned by `a n - n a`, of an `A`-bimodule `N`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, §IX.1.
See more: Ginzburg, Lectures on noncommutative geometry, arXiv:math/0506603, §5.1; Kaygun,
Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology, arXiv:1103.4377.
Catalogue: ht-def-hochschild-homology. -/
noncomputable def hochschildCommutators (N : ModuleCat.{u} (EnvelopingAlgebra R A)) :
    Submodule R ((ModuleCat.restrictScalars (algebraMap R (EnvelopingAlgebra R A))).obj N) :=
  Submodule.span R {x | ∃ (a : A) (n : N),
    x = ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • n - ((1 : A) ⊗ₜ[R] MulOpposite.op a) • n : N)}

end Bimodule

section Standard

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A]

/-- The Hochschild boundary `b : A ⊗ A → A`, `x ⊗ a ↦ x a - a x`, of the standard complex in
degree 1.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, §IX.1.
See more: Ginzburg, Lectures on noncommutative geometry, arXiv:math/0506603, §5.1, differential before
(5.1.1); Kaygun, Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology,
arXiv:1103.4377.
Catalogue: ht-con-map-from-an-algebra-to-its-own-hochschild-homology-via-1-cyc. -/
noncomputable def hochschildBoundaryOne : A ⊗[R] A →ₗ[R] A :=
  LinearMap.mul' R A - LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap

/-- The Hochschild boundary `b : A ⊗ A ⊗ A → A ⊗ A`,
`x ⊗ a ⊗ c ↦ x a ⊗ c - x ⊗ a c + c x ⊗ a`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, §IX.1.
See more: Ginzburg, Lectures on noncommutative geometry, arXiv:math/0506603, §5.1, differential before
(5.1.1); Kaygun, Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology,
arXiv:1103.4377.
Catalogue: ht-con-map-from-an-algebra-to-its-own-hochschild-homology-via-1-cyc. -/
noncomputable def hochschildBoundaryTwo : (A ⊗[R] A) ⊗[R] A →ₗ[R] A ⊗[R] A :=
  TensorProduct.map (LinearMap.mul' R A) LinearMap.id
    - TensorProduct.map LinearMap.id (LinearMap.mul' R A) ∘ₗ
        (TensorProduct.assoc R A A A).toLinearMap
    + TensorProduct.map (LinearMap.mul' R A) LinearMap.id ∘ₗ
        (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
          (TensorProduct.comm R (A ⊗[R] A) A).toLinearMap

/-- Degree-one Hochschild homology of `A` computed by the standard complex: 1-cycles `ker b`
modulo the boundaries of `A ⊗ A ⊗ A`. Ungraded case only (the regime of Theorem 1.7): no internal
degree and no Koszul signs. Flatness of `A` over `R` is not assumed; the identification with
`Tor` over the enveloping algebra is not claimed.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, §IX.1.
See more: Ginzburg, Lectures on noncommutative geometry, arXiv:math/0506603, §5.1, differential before
(5.1.1); Kaygun, Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology,
arXiv:1103.4377.
Catalogue: ht-con-map-from-an-algebra-to-its-own-hochschild-homology-via-1-cyc. -/
def standardHochschildH1 : Type v :=
  LinearMap.ker (hochschildBoundaryOne R A) ⧸
    (LinearMap.range (hochschildBoundaryTwo R A)).comap
      (LinearMap.ker (hochschildBoundaryOne R A)).subtype

/-- The additive group of the standard-complex `HH₁(A)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, §IX.1.
See more: Ginzburg, Lectures on noncommutative geometry, arXiv:math/0506603, §5.1, differential before
(5.1.1); Kaygun, Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology,
arXiv:1103.4377.
Catalogue: ht-con-map-from-an-algebra-to-its-own-hochschild-homology-via-1-cyc. -/
noncomputable instance standardHochschildH1.instAddCommGroup :
    AddCommGroup (standardHochschildH1 R A) :=
  inferInstanceAs (AddCommGroup (_ ⧸ (LinearMap.range (hochschildBoundaryTwo R A)).comap
    (LinearMap.ker (hochschildBoundaryOne R A)).subtype))

/-- The `R`-module structure of the standard-complex `HH₁(A)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, §IX.1.
See more: Ginzburg, Lectures on noncommutative geometry, arXiv:math/0506603, §5.1, differential before
(5.1.1); Kaygun, Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology,
arXiv:1103.4377.
Catalogue: ht-con-map-from-an-algebra-to-its-own-hochschild-homology-via-1-cyc. -/
noncomputable instance standardHochschildH1.instModule : Module R (standardHochschildH1 R A) :=
  inferInstanceAs (Module R (_ ⧸ (LinearMap.range (hochschildBoundaryTwo R A)).comap
    (LinearMap.ker (hochschildBoundaryOne R A)).subtype))

/-- The map `α : A → HH₁(A)` sending `a` to the class of the 1-cycle `1 ⊗ a`, in the ungraded case
of Theorem 1.7 only; its target is the standard-complex `HH₁`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, §IX.1.
See more: Ginzburg, Lectures on noncommutative geometry, arXiv:math/0506603, §5.1, differential before
(5.1.1); Kaygun, Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology,
arXiv:1103.4377.
Catalogue: ht-con-map-from-an-algebra-to-its-own-hochschild-homology-via-1-cyc. -/
noncomputable def hochschildAlpha : A →ₗ[R] standardHochschildH1 R A :=
  Submodule.mkQ _ ∘ₗ LinearMap.codRestrict (LinearMap.ker (hochschildBoundaryOne R A))
    (TensorProduct.mk R A A 1) fun a => by
      simp only [hochschildBoundaryOne, mk_apply, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.mul'_apply, one_mul, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, comm_tmul, mul_one, sub_self]

end Standard

section Commutative

variable (R : Type u) [CommRing R] (A : Type v) [CommRing A] [Algebra R A]

/-- For commutative `A`, the standard-complex `HH₁(A)` is an `A`-module, with `A` acting on the
left tensor factor of the chains, `c • [x ⊗ a] = [c x ⊗ a]` (the boundaries are `A`-linear).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, §IX.1.
See more: Ginzburg, Lectures on noncommutative geometry, arXiv:math/0506603, §5.1, differential before
(5.1.1); Kaygun, Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology,
arXiv:1103.4377.
Catalogue: ht-con-map-from-an-algebra-to-its-own-hochschild-homology-via-1-cyc. -/
noncomputable instance standardHochschildH1.instModuleLeft :
    Module A (standardHochschildH1 R A) := by
  have h₁ : ∀ (c : A) (x : A ⊗[R] A),
      hochschildBoundaryOne R A (c • x) = c * hochschildBoundaryOne R A x := fun c x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero, mul_zero]
    | tmul x a =>
      simp only [hochschildBoundaryOne, smul_tmul', smul_eq_mul, LinearMap.sub_apply,
        LinearMap.mul'_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        comm_tmul]
      ring
    | add x y hx hy => simp only [smul_add, map_add, hx, hy, mul_add]
  have h₂ : ∀ (c : A) (x : (A ⊗[R] A) ⊗[R] A),
      hochschildBoundaryTwo R A (c • x) = c • hochschildBoundaryTwo R A x := fun c x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul x a =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero, zero_tmul]
      | tmul x b =>
        simp only [hochschildBoundaryTwo, LinearEquiv.comp_coe, smul_tmul', smul_eq_mul,
          LinearMap.add_apply, LinearMap.sub_apply, map_tmul, LinearMap.mul'_apply, mul_assoc,
          LinearMap.id_coe, id_eq, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          assoc_tmul, LinearEquiv.trans_apply, comm_tmul, assoc_symm_tmul, mul_left_comm,
          smul_add, smul_sub]
      | add x y hx hy => simp only [smul_add, map_add, add_tmul, hx, hy]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  exact Module.compHom (S := A) (R := Module.End R (standardHochschildH1 R A))
    (standardHochschildH1 R A)
    { toFun := fun c => Submodule.mapQ
        ((LinearMap.range (hochschildBoundaryTwo R A)).comap
          (LinearMap.ker (hochschildBoundaryOne R A)).subtype)
        ((LinearMap.range (hochschildBoundaryTwo R A)).comap
          (LinearMap.ker (hochschildBoundaryOne R A)).subtype)
        ((DistribSMul.toLinearMap R (A ⊗[R] A) c).restrict
          (p := LinearMap.ker (hochschildBoundaryOne R A))
          (q := LinearMap.ker (hochschildBoundaryOne R A)) fun x hx => by
          simp only [LinearMap.mem_ker, DistribSMul.toLinearMap_apply, h₁,
            LinearMap.mem_ker.1 hx, mul_zero]) fun k hk => by
          obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hk)
          exact Submodule.mem_comap.2 (Submodule.mem_comap.2 (LinearMap.mem_range.2
            ⟨c • y, (h₂ c y).trans (congrArg (c • ·) hy)⟩))
      map_one' := LinearMap.ext fun x => Quotient.inductionOn' x fun k => by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        exact congrArg _ (Subtype.ext (one_smul A (k : A ⊗[R] A)))
      map_mul' := fun c d => LinearMap.ext fun x => Quotient.inductionOn' x fun k => by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        exact congrArg _ (Subtype.ext (mul_smul c d (k : A ⊗[R] A)))
      map_zero' := LinearMap.ext fun x => Quotient.inductionOn' x fun k => by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        exact congrArg _ (Subtype.ext (zero_smul A (k : A ⊗[R] A)))
      map_add' := fun c d => LinearMap.ext fun x => Quotient.inductionOn' x fun k => by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        exact congrArg _ (Subtype.ext (add_smul c d (k : A ⊗[R] A))) }

/-- For commutative `A`, the `A`-action on the standard-complex `HH₁(A)` extends the `R`-action.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, §IX.1.
See more: Ginzburg, Lectures on noncommutative geometry, arXiv:math/0506603, §5.1, differential before
(5.1.1); Kaygun, Jacobi-Zariski exact sequence for Hochschild homology and cyclic (co)homology,
arXiv:1103.4377.
Catalogue: ht-con-map-from-an-algebra-to-its-own-hochschild-homology-via-1-cyc. -/
instance standardHochschildH1.instIsScalarTower :
    IsScalarTower R A (standardHochschildH1 R A) :=
  ⟨fun r c x => by
    refine Quotient.inductionOn' x fun k => ?_
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    refine congrArg (Submodule.Quotient.mk (M := LinearMap.ker (hochschildBoundaryOne R A))
      (p := (LinearMap.range (hochschildBoundaryTwo R A)).comap
        (LinearMap.ker (hochschildBoundaryOne R A)).subtype)) (Subtype.ext ?_)
    exact smul_assoc r c (k : A ⊗[R] A)⟩

end Commutative

end Algebra
