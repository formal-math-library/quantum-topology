import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Opposite
import Mathlib.RingTheory.TensorProduct.Maps

universe u v w

open CategoryTheory TensorProduct Opposite

namespace ModuleCat

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

variable (M : ModuleCat.{w} (A ⊗[R] Aᵐᵒᵖ))

/-- The right `A`-module (`Aᵐᵒᵖ`-module) underlying an `A`-bimodule: `op b • m = (1 ⊗ op b) • m`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction, §6.4,
unnumbered (p. 25, prose).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
abbrev bimoduleRight : Module Aᵐᵒᵖ M :=
  Module.compHom M (Algebra.TensorProduct.includeRight : Aᵐᵒᵖ →ₐ[R] A ⊗[R] Aᵐᵒᵖ).toRingHom

attribute [local instance] bimoduleRight

/-- The left action `m ↦ b · m = (b ⊗ 1) • m` on a bimodule, an endomorphism of its right module.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction, §6.4,
unnumbered (p. 25, prose).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
def bimoduleLeftMul (b : A) : M →ₗ[Aᵐᵒᵖ] M where
  toFun m := (b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m
  map_add' := smul_add _
  map_smul' c m := by
    change (b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • ((1 : A) ⊗ₜ[R] c) • m =
      ((1 : A) ⊗ₜ[R] c) • (b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m
    simp only [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The *dual* `D(M) = Hom_A(M, A)` of an `A`-bimodule `M`: the right `A`-linear maps `M → A`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction, §6.4,
unnumbered (p. 25, prose).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
def BimoduleDual : Type (max v w) := M →ₗ[Aᵐᵒᵖ] A

/-- The additive group `D(M)`, pointwise. See more: Bezrukavnikov–Finkelberg,
*Equivariant Satake category*, 6.4 (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
instance : AddCommGroup (BimoduleDual M) := inferInstanceAs (AddCommGroup (M →ₗ[Aᵐᵒᵖ] A))

/-- Elements of `D(M)` are functions `M → A`. See more: Bezrukavnikov–Finkelberg,
*Equivariant Satake category*, 6.4 (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
instance : FunLike (BimoduleDual M) M A := inferInstanceAs (FunLike (M →ₗ[Aᵐᵒᵖ] A) M A)

/-- Elements of `D(M)` are right `A`-linear. See more: Bezrukavnikov–Finkelberg,
*Equivariant Satake category*, 6.4 (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
instance : LinearMapClass (BimoduleDual M) Aᵐᵒᵖ M A :=
  inferInstanceAs (LinearMapClass (M →ₗ[Aᵐᵒᵖ] A) Aᵐᵒᵖ M A)

/-- Elements of `D(M)` are additive. See more: Bezrukavnikov–Finkelberg,
*Equivariant Satake category*, 6.4 (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
instance : AddMonoidHomClass (BimoduleDual M) M A :=
  inferInstanceAs (AddMonoidHomClass (M →ₗ[Aᵐᵒᵖ] A) M A)

/-- The `R`-module `D(M)`, `(r • φ)(m) = r • φ(m)`. See more: Bezrukavnikov–Finkelberg,
*Equivariant Satake category*, 6.4 (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
instance : Module R (BimoduleDual M) := inferInstanceAs (Module R (M →ₗ[Aᵐᵒᵖ] A))

/-- The left `A`-action on `D(M)` from the left action on `A`: `(a · φ)(m) = a φ(m)`.
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category*, 6.4, unnumbered (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
instance : Module A (BimoduleDual M) :=
  haveI : SMulCommClass Aᵐᵒᵖ A A := SMulCommClass.symm _ _ _
  inferInstanceAs (Module A (M →ₗ[Aᵐᵒᵖ] A))

/-- The left `A`-action on `D(M)` is `R`-linear. See more: Bezrukavnikov–Finkelberg,
*Equivariant Satake category*, 6.4 (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
instance : IsScalarTower R A (BimoduleDual M) :=
  ⟨fun r a φ => LinearMap.ext fun m => smul_mul_assoc r a (φ m)⟩

/-- The right `A`-action on `D(M)` from the left action on `M`: `(φ · b)(m) = φ(b m)`.
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category*, 6.4, unnumbered (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
instance : Module Aᵐᵒᵖ (BimoduleDual M) where
  smul b φ := (φ : M →ₗ[Aᵐᵒᵖ] A) ∘ₗ bimoduleLeftMul M b.unop
  one_smul φ := LinearMap.ext fun m => by
    change φ (((1 : A) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m) = φ m
    rw [← Algebra.TensorProduct.one_def, one_smul]
  mul_smul b c φ := LinearMap.ext fun m => by
    change φ (((c.unop * b.unop) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m) =
      φ ((c.unop ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • (b.unop ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m)
    rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  smul_zero _ := LinearMap.zero_comp _
  smul_add _ φ ψ := LinearMap.add_comp _ ψ φ
  add_smul b c φ := LinearMap.ext fun m => by
    change φ (((b.unop + c.unop) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m) =
      φ ((b.unop ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m) + φ ((c.unop ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m)
    rw [add_tmul, add_smul, map_add]
  zero_smul φ := LinearMap.ext fun m => by
    change φ (((0 : A) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m) = 0
    rw [zero_tmul]
    exact (congrArg φ (zero_smul (A ⊗[R] Aᵐᵒᵖ) m)).trans (map_zero φ)

set_option backward.isDefEq.respectTransparency false in
/-- The right `A`-action on `D(M)` is `R`-linear. See more: Bezrukavnikov–Finkelberg, Equivariant
Satake category and Kostant–Whittaker reduction, §6.4 (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
instance : IsScalarTower R Aᵐᵒᵖ (BimoduleDual M) :=
  ⟨fun r b φ => LinearMap.ext fun m => by
    have h : ((r • b.unop) ⊗ₜ[R] (1 : Aᵐᵒᵖ) : A ⊗[R] Aᵐᵒᵖ) =
        ((1 : A) ⊗ₜ[R] MulOpposite.op (algebraMap R A r)) * (b.unop ⊗ₜ[R] (1 : Aᵐᵒᵖ)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.smul_tmul,
        Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one]
    change φ (((r • b.unop) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m) = r • φ ((b.unop ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m)
    rw [h, mul_smul]
    refine (map_smul φ (MulOpposite.op (algebraMap R A r)) _).trans ?_
    rw [op_smul_eq_mul, ← Algebra.commutes, ← Algebra.smul_def]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two actions on `D(M)` commute. See more: Bezrukavnikov–Finkelberg, Equivariant Satake category
and Kostant–Whittaker reduction, §6.4 (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
instance : SMulCommClass A Aᵐᵒᵖ (BimoduleDual M) := ⟨fun _ _ _ => LinearMap.ext fun _ => rfl⟩

/-- The bimodule `D(M)`: `(a ⊗ op b) · φ = a · φ · b`, i.e. `m ↦ a φ(b m)`. See more:
Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction, §6.4,
unnumbered (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
instance : Module (A ⊗[R] Aᵐᵒᵖ) (BimoduleDual M) :=
  Module.compHom _ (Algebra.TensorProduct.lift
    (Algebra.lsmul R R (BimoduleDual M) : A →ₐ[R] Module.End R (BimoduleDual M))
    (Algebra.lsmul R R (BimoduleDual M) : Aᵐᵒᵖ →ₐ[R] Module.End R (BimoduleDual M))
    fun a b => LinearMap.ext fun φ => smul_comm a b φ).toRingHom

/-- `φ(m · b) = φ(m) b` for `φ ∈ D(M)`, with `m · b = (1 ⊗ op b) • m`. See more:
Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction, §6.4,
unnumbered (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
@[simp] theorem BimoduleDual.map_tmul_smul (φ : BimoduleDual M) (b : Aᵐᵒᵖ) (m : M) :
    φ (((1 : A) ⊗ₜ[R] b) • m) = φ m * b.unop := map_smul φ b m

set_option backward.isDefEq.respectTransparency false in
variable (A) in
/-- The *duality functor* `D : M ↦ Hom_A(M, A)` on `A`-bimodules, contravariant, acting on morphisms
by precomposition (for `A = Uℏ`, on `HCℏ^{fr}`). See more: Bezrukavnikov–Finkelberg, Equivariant
Satake category and Kostant–Whittaker reduction, §6.4 (p. 25).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
def bimoduleDual : (ModuleCat.{w} (A ⊗[R] Aᵐᵒᵖ))ᵒᵖ ⥤ ModuleCat.{max v w} (A ⊗[R] Aᵐᵒᵖ) where
  obj M := ModuleCat.of _ (BimoduleDual M.unop)
  map {M N} f := ModuleCat.ofHom
    { toFun := fun φ => (φ : M.unop →ₗ[Aᵐᵒᵖ] A) ∘ₗ
        { toFun := f.unop.hom, map_add' := f.unop.hom.map_add
          map_smul' := fun c m => f.unop.hom.map_smul (Algebra.TensorProduct.includeRight c) m }
      map_add' := fun φ ψ => LinearMap.add_comp _ ψ φ
      map_smul' := fun t φ => by
        induction t using TensorProduct.induction_on with
        | zero => simp only [RingHom.id_apply]; exact LinearMap.zero_comp _
        | tmul a b => exact LinearMap.ext (fun m => congrArg (fun x => a * φ x)
            (f.unop.hom.map_smul (b.unop ⊗ₜ[R] (1 : Aᵐᵒᵖ)) m).symm)
        | add s t hs ht =>
          simp only [RingHom.id_apply] at hs ht ⊢
          rw [add_smul, add_smul, ← hs, ← ht]
          exact LinearMap.add_comp _ _ _ }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)

end ModuleCat
