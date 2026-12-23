import Canon.RingTheory.Coalgebra.Semisimple
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Algebra.Module.Basic

noncomputable section

open Coalgebra TensorProduct WithConv DirectSum

namespace RightComodule

section Tensor

variable {R A M N : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The tensor product `E₁ ⊗_A E₂` of right comodules over a bialgebra `A`: the module
`E₁ ⊗ E₂` with coaction `E₁ ⊗ E₂ → E₁ ⊗ A ⊗ E₂ ⊗ A → E₁ ⊗ E₂ ⊗ A ⊗ A → E₁ ⊗ E₂ ⊗ A`
(`Δ₁ ⊗ Δ₂`, then the middle swap, then `1 ⊗ 1 ⊗ m`), i.e. `m ⊗ n ↦ m₀ ⊗ n₀ ⊗ m₁ n₁`.
See more: freed-quinn-finite-gauge-group, §5, p. 34, formula (5.23).
Catalogue: qt-con-tensor-product-of-a-comodules. -/
def tensor (P : RightComodule R A M) (Q : RightComodule R A N) :
    RightComodule R A (M ⊗[R] N) where
  coact := (LinearMap.mul' R A).lTensor (M ⊗[R] N) ∘ₗ
    (tensorTensorTensorComm R M A N A).toLinearMap ∘ₗ TensorProduct.map P.coact Q.coact
  coassoc := by
    set W := (LinearMap.mul' R (A ⊗[R] A)).lTensor (M ⊗[R] N) ∘ₗ
      (tensorTensorTensorComm R M (A ⊗[R] A) N (A ⊗[R] A)).toLinearMap with hWdef
    have hW : ∀ (m : M) (n : N) (X Y : A ⊗[R] A),
        W ((m ⊗ₜ X) ⊗ₜ (n ⊗ₜ Y)) = (m ⊗ₜ n) ⊗ₜ (X * Y) := by
      intro m n X Y
      induction X using TensorProduct.induction_on with
      | zero => simp only [hWdef, tmul_zero, zero_tmul, map_zero, zero_mul]
      | add X₁ X₂ h₁ h₂ => simp only [tmul_add, add_tmul, map_add, h₁, h₂, add_mul]
      | tmul a b =>
        induction Y using TensorProduct.induction_on with
        | zero => simp only [hWdef, tmul_zero, map_zero, mul_zero]
        | add Y₁ Y₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂, mul_add]
        | tmul c d => simp only [hWdef, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul]
    have hA : ∀ (u : M ⊗[R] A) (v : N ⊗[R] A) (a b : A),
        TensorProduct.assoc R (M ⊗[R] N) A A (((LinearMap.mul' R A).lTensor (M ⊗[R] N)
          (tensorTensorTensorComm R M A N A (u ⊗ₜ v))) ⊗ₜ (a * b)) =
        W (TensorProduct.assoc R M A A (u ⊗ₜ a) ⊗ₜ TensorProduct.assoc R N A A (v ⊗ₜ b)) := by
      intro u v a b
      induction u using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add u₁ u₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
      | tmul m c =>
        induction v using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, zero_tmul, TensorProduct.assoc_tmul]
        | add v₁ v₂ h₁ h₂ => simp only [tmul_add, add_tmul, map_add, h₁, h₂]
        | tmul n d => simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, TensorProduct.assoc_tmul, hW, Algebra.TensorProduct.tmul_mul_tmul]
    have hB : ∀ (x : M ⊗[R] A) (y : N ⊗[R] A),
        (comul (R := R) (A := A)).lTensor (M ⊗[R] N) ((LinearMap.mul' R A).lTensor (M ⊗[R] N)
          (tensorTensorTensorComm R M A N A (x ⊗ₜ y))) =
        W ((comul (R := R) (A := A)).lTensor M x ⊗ₜ (comul (R := R) (A := A)).lTensor N y) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
      | tmul m a =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, LinearMap.lTensor_tmul]
        | add y₁ y₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
        | tmul n b => simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, Bialgebra.comul_mul, hW]
    have hC : ∀ (x : M ⊗[R] A) (y : N ⊗[R] A),
        TensorProduct.assoc R (M ⊗[R] N) A A (LinearMap.rTensor A
          ((LinearMap.mul' R A).lTensor (M ⊗[R] N) ∘ₗ
            (tensorTensorTensorComm R M A N A).toLinearMap ∘ₗ TensorProduct.map P.coact Q.coact)
          ((LinearMap.mul' R A).lTensor (M ⊗[R] N) (tensorTensorTensorComm R M A N A (x ⊗ₜ y)))) =
        W (TensorProduct.assoc R M A A (P.coact.rTensor A x) ⊗ₜ
          TensorProduct.assoc R N A A (Q.coact.rTensor A y)) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
      | tmul m a =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, LinearMap.rTensor_tmul]
        | add y₁ y₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
        | tmul n b => simpa only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, LinearMap.rTensor_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, TensorProduct.map_tmul] using hA (P.coact m) (Q.coact n) a b
    apply TensorProduct.ext'
    intro m n
    have hP := LinearMap.congr_fun P.coassoc m
    have hQ := LinearMap.congr_fun Q.coassoc n
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hP hQ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul]
    rw [hC, hP, hQ, hB]
  coact_counit := by
    have key : ∀ (x : M ⊗[R] A) (y : N ⊗[R] A),
        TensorProduct.rid R (M ⊗[R] N) ((counit (R := R) (A := A)).lTensor (M ⊗[R] N)
          ((LinearMap.mul' R A).lTensor (M ⊗[R] N)
            (tensorTensorTensorComm R M A N A (x ⊗ₜ y)))) =
        TensorProduct.rid R M ((counit (R := R) (A := A)).lTensor M x) ⊗ₜ
          TensorProduct.rid R N ((counit (R := R) (A := A)).lTensor N y) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
      | tmul m a =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
        | add y₁ y₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
        | tmul n b => simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, Bialgebra.counit_mul, TensorProduct.rid_tmul, smul_tmul', tmul_smul,
          smul_smul, mul_comm]
    apply TensorProduct.ext'
    intro m n
    have hP := LinearMap.congr_fun P.coact_counit m
    have hQ := LinearMap.congr_fun Q.coact_counit n
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe] at hP hQ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      LinearMap.id_apply]
    rw [key, hP, hQ]

end Tensor

section Hom

variable {R C L M N : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid L] [Module R L] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The `R`-module of comodule morphisms from `P` to `Q`: linear maps `f : M → N` with
`π_Q ∘ f = (f ⊗ id) ∘ π_P`.
See more: freed-quinn-finite-gauge-group, §5, p. 34, formula (5.24).
Catalogue: qt-def-fusion-coefficients-for-a-comodule-tensor-products. -/
def homSubmodule (P : RightComodule R C M) (Q : RightComodule R C N) :
    Submodule R (M →ₗ[R] N) where
  carrier := {f | Q.coact ∘ₗ f = f.rTensor C ∘ₗ P.coact}
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at *
    rw [LinearMap.comp_add, hf, hg, LinearMap.rTensor_add, LinearMap.add_comp]
  zero_mem' := by simp only [Set.mem_ofPred_eq, LinearMap.comp_zero,
    LinearMap.rTensor_zero, LinearMap.zero_comp]
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq] at *
    rw [LinearMap.comp_smul, hf, LinearMap.rTensor_smul, LinearMap.smul_comp]

end Hom

section Fusion

variable {k A U M N : Type*} [Field k] [Semiring A] [Bialgebra k A]
  [AddCommGroup U] [Module k U] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- The multiplicity of the (simple) comodule `S` in the comodule `P`:
`dim Hom(S, P) / dim End(S)`, which for `P` semisimple and finite-dimensional is the number of
summands isomorphic to `S` in a decomposition of `P` (over `ℂ`, `End(S) = ℂ` and it is
`dim Hom(S, P)`).
See more: freed-quinn-finite-gauge-group, §5, p. 34, formula (5.24).
Catalogue: qt-def-fusion-coefficients-for-a-comodule-tensor-products. -/
def multiplicity (S : RightComodule k A U) (P : RightComodule k A M) : ℕ :=
  Module.finrank k (homSubmodule S P) / Module.finrank k (homSubmodule S S)

/-- The fusion coefficient `Ñ^λ_{μν}`: the multiplicity of `E_λ` in `E_μ ⊗_A E_ν`, so that
`E_μ ⊗_A E_ν ≅ ⊕_λ Ñ^λ_{μν} E_λ` when `A` is cosemisimple.
See more: freed-quinn-finite-gauge-group, §5, p. 34, formula (5.24).
Catalogue: qt-def-fusion-coefficients-for-a-comodule-tensor-products. -/
def fusionCoeff (E : RightComodule k A U) (P : RightComodule k A M) (Q : RightComodule k A N) :
    ℕ :=
  E.multiplicity (P.tensor Q)

end Fusion

end RightComodule

namespace CategoryTheory.Functor

variable {R : Type*} [CommRing R] {C : Type*} [Category C] (F : C ⥤ ModuleCat R)

/-- Instance plumbing: `⨁_X F(X)* ⊗ F(X)` is an additive group (`DirectSum`'s group structure,
which instance search does not reach through `TensorProduct.addCommMonoid`).
See more: egno-tensor-categories, §1.10, unnumbered (equation 1.9).
Catalogue: qt-con-coend-of-a-functor. -/
instance instAddCommGroupFiberCoendSum :
    AddCommGroup (⨁ X : C, Module.Dual R (F.obj X) ⊗[R] F.obj X) :=
  @DirectSum.instAddCommGroup C (fun X => Module.Dual R (F.obj X) ⊗[R] F.obj X)
    (fun _ => TensorProduct.addCommGroup)

open Classical in
/-- The subspace `E ⊆ ⨁_X F(X)* ⊗ F(X)` spanned by `F(f)* y* ⊗ x - y* ⊗ F(f) x` for
`f : X ⟶ Y`, `x ∈ F(X)`, `y* ∈ F(Y)*`.
See more: egno-tensor-categories, §1.10, unnumbered (equation 1.9).
Catalogue: qt-con-coend-of-a-functor. -/
def fiberCoendRel :
    Submodule R (⨁ X : C, Module.Dual R (F.obj X) ⊗[R] F.obj X) :=
  Submodule.span R {r | ∃ (X Y : C) (f : X ⟶ Y) (x : F.obj X) (y : Module.Dual R (F.obj Y)),
    lof R C (fun Z => Module.Dual R (F.obj Z) ⊗[R] F.obj Z) X
        ((y ∘ₗ (F.map f).hom) ⊗ₜ x) -
      lof R C (fun Z => Module.Dual R (F.obj Z) ⊗[R] F.obj Z) Y
        (y ⊗ₜ (F.map f).hom x) = r}

/-- `Coend(F) = (⨁_X F(X)* ⊗ F(X)) / E` for a functor `F` from `C` to `R`-modules.
See more: egno-tensor-categories, §1.10, unnumbered (equation 1.9).
Catalogue: qt-con-coend-of-a-functor. -/
abbrev fiberCoend : Type _ :=
  (⨁ X : C, Module.Dual R (F.obj X) ⊗[R] F.obj X) ⧸ F.fiberCoendRel

open Classical in
/-- The class `[y* ⊗ x] ∈ Coend(F)` of `y* ⊗ x ∈ F(X)* ⊗ F(X)`: the `X`-summand of the quotient map.
See more: egno-tensor-categories, §1.10, unnumbered (equation 1.9).
Catalogue: qt-con-coend-of-a-functor. -/
def fiberCoendMk (X : C) : Module.Dual R (F.obj X) ⊗[R] F.obj X →ₗ[R] F.fiberCoend :=
  F.fiberCoendRel.mkQ ∘ₗ lof R C (fun Z => Module.Dual R (F.obj Z) ⊗[R] F.obj Z) X

open Classical in
/-- The counit of `Coend(F)`: `ε[y* ⊗ x] = y*(x)`, the evaluation pairing, which vanishes on `E`.
See more: egno-tensor-categories, §1.10, unnumbered (equation 1.9).
Catalogue: qt-con-coend-of-a-functor. -/
def fiberCoendCounit : F.fiberCoend →ₗ[R] R :=
  F.fiberCoendRel.liftQ (toModule R C R fun X => contractLeft R (F.obj X)) <|
  show F.fiberCoendRel ≤ _ from Submodule.span_le.2 <| by
    rintro _ ⟨X, Y, f, x, y, rfl⟩
    refine LinearMap.sub_mem_ker_iff.2 ?_
    rw [toModule_lof, toModule_lof, contractLeft_apply, contractLeft_apply, LinearMap.comp_apply]

variable [∀ X, Module.Free R (F.obj X)] [∀ X, Module.Finite R (F.obj X)]

/-- The comultiplication on the `X`-summand, for `F(X)` finite free:
`y* ⊗ x ↦ Σ_i [y* ⊗ e_i] ⊗ [e_i* ⊗ x]`, `(e_i)` the chosen basis of `F(X)` and `(e_i*)` its dual
basis (the coevaluation of `F(X)` inserted between `y*` and `x`).
See more: egno-tensor-categories, §1.10, unnumbered (equation 1.9).
Catalogue: qt-con-coend-of-a-functor. -/
def fiberCoendComulAux (X : C) :
    Module.Dual R (F.obj X) ⊗[R] F.obj X →ₗ[R] F.fiberCoend ⊗[R] F.fiberCoend :=
  ∑ i, TensorProduct.map
    (F.fiberCoendMk X ∘ₗ (TensorProduct.mk R _ _).flip (Module.Free.chooseBasis R (F.obj X) i))
    (F.fiberCoendMk X ∘ₗ TensorProduct.mk R _ _ ((Module.Free.chooseBasis R (F.obj X)).coord i))

open Classical in
/-- The comultiplication of `Coend(F)` for `F` into finite free modules:
`Δ[y* ⊗ x] = Σ_i [y* ⊗ e_i] ⊗ [e_i* ⊗ x]` (`fiberCoendComulAux` on each summand); it does not
depend on the basis. It descends through `E` by naturality of the coevaluation.
See more: egno-tensor-categories, §1.10, unnumbered (equation 1.9).
Catalogue: qt-con-coend-of-a-functor. -/
def fiberCoendComul : F.fiberCoend →ₗ[R] F.fiberCoend ⊗[R] F.fiberCoend :=
  F.fiberCoendRel.liftQ (toModule R C _ F.fiberCoendComulAux) <|
  show F.fiberCoendRel ≤ _ from Submodule.span_le.2 <| by
    rintro _ ⟨X, Y, f, x, y, rfl⟩
    refine LinearMap.sub_mem_ker_iff.2 ?_
    have hrel : ∀ {X Y : C} (f : X ⟶ Y) (x : F.obj X) (y : Module.Dual R (F.obj Y)),
        F.fiberCoendMk X ((y ∘ₗ (F.map f).hom) ⊗ₜ x) =
          F.fiberCoendMk Y (y ⊗ₜ (F.map f).hom x) := fun f x y =>
      (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨_, _, f, x, y, rfl⟩)
    have htmul : ∀ (X : C) (y : Module.Dual R (F.obj X)) (x : F.obj X),
        F.fiberCoendComulAux X (y ⊗ₜ x) =
          ∑ i, F.fiberCoendMk X (y ⊗ₜ Module.Free.chooseBasis R (F.obj X) i) ⊗ₜ
            F.fiberCoendMk X ((Module.Free.chooseBasis R (F.obj X)).coord i ⊗ₜ x) :=
      fun X y x => by
        simp only [fiberCoendComulAux, LinearMap.sum_apply, TensorProduct.map_tmul,
          LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [toModule_lof, toModule_lof, htmul, htmul]
    set b := Module.Free.chooseBasis R (F.obj X)
    set b' := Module.Free.chooseBasis R (F.obj Y)
    calc _ = ∑ i, ∑ j, b'.coord j ((F.map f).hom (b i)) •
          (F.fiberCoendMk Y (y ⊗ₜ b' j) ⊗ₜ[R] F.fiberCoendMk X (b.coord i ⊗ₜ x)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [hrel, ← b'.sum_repr ((F.map f).hom (b i)), tmul_sum,
            _root_.map_sum, sum_tmul]
          simp only [tmul_smul, _root_.map_smul, ← smul_tmul', Module.Basis.coord_apply]
      _ = ∑ j, ∑ i, b'.coord j ((F.map f).hom (b i)) •
          (F.fiberCoendMk Y (y ⊗ₜ b' j) ⊗ₜ[R] F.fiberCoendMk X (b.coord i ⊗ₜ x)) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hrel, ← b.sum_dual_apply_smul_coord (b'.coord j ∘ₗ (F.map f).hom),
            sum_tmul, _root_.map_sum, tmul_sum]
          simp only [tmul_smul, ← smul_tmul', _root_.map_smul, LinearMap.comp_apply]

open Classical in
/-- `Coend(F)` is a coalgebra (EGNO's coalgebra structure, dual to `End(F)`) for `F` into finite
free modules: comultiplication `fiberCoendComul`, counit `fiberCoendCounit`. Each law is checked
on the classes `[y* ⊗ x]`, where `(Δ ⊗ 1) Δ` and `(1 ⊗ Δ) Δ` both give
`Σ_{i,j} [y* ⊗ e_j] ⊗ [e_j* ⊗ e_i] ⊗ [e_i* ⊗ x]`, and `(ε ⊗ 1) Δ`, `(1 ⊗ ε) Δ` give
`Σ_i y*(e_i) [e_i* ⊗ x]` and `Σ_i e_i*(x) [y* ⊗ e_i]`.
See more: egno-tensor-categories, §1.10, unnumbered (equation 1.9).
Catalogue: qt-con-coend-of-a-functor. -/
instance instCoalgebraFiberCoend : Coalgebra R F.fiberCoend :=
  have hmk : ∀ (X : C) (y : Module.Dual R (F.obj X)) (x : F.obj X),
      F.fiberCoendComul (F.fiberCoendMk X (y ⊗ₜ x)) =
        ∑ i, F.fiberCoendMk X (y ⊗ₜ Module.Free.chooseBasis R (F.obj X) i) ⊗ₜ
          F.fiberCoendMk X ((Module.Free.chooseBasis R (F.obj X)).coord i ⊗ₜ x) := by
    intro X y x
    have h : F.fiberCoendComul (F.fiberCoendMk X (y ⊗ₜ x)) = F.fiberCoendComulAux X (y ⊗ₜ x) :=
      (Submodule.liftQ_apply _ _ _).trans (toModule_lof R _ _)
    rw [h]
    simp only [fiberCoendComulAux, LinearMap.sum_apply, TensorProduct.map_tmul,
      LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  have hε : ∀ (X : C) (y : Module.Dual R (F.obj X)) (x : F.obj X),
      F.fiberCoendCounit (F.fiberCoendMk X (y ⊗ₜ x)) = y x := by
    intro X y x
    exact ((Submodule.liftQ_apply _ _ _).trans (toModule_lof R _ _)).trans
      (contractLeft_apply y x)
  { comul := F.fiberCoendComul
    counit := F.fiberCoendCounit
    coassoc := by
      have hext : ∀ φ ψ : F.fiberCoend →ₗ[R] F.fiberCoend ⊗[R] (F.fiberCoend ⊗[R] F.fiberCoend),
          (∀ (X : C) (y : Module.Dual R (F.obj X)) (x : F.obj X),
            φ (F.fiberCoendMk X (y ⊗ₜ x)) = ψ (F.fiberCoendMk X (y ⊗ₜ x))) → φ = ψ := by
        exact fun φ ψ h => Submodule.linearMap_qext _ (DirectSum.linearMap_ext _ fun X =>
          TensorProduct.ext' fun y x => h X y x)
      refine hext _ _ fun X y x => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hmk, _root_.map_sum,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, sum_tmul, tmul_sum,
        TensorProduct.assoc_tmul]
      exact Finset.sum_comm
    rTensor_counit_comp_comul := by
      have hext : ∀ φ ψ : F.fiberCoend →ₗ[R] R ⊗[R] F.fiberCoend,
          (∀ (X : C) (y : Module.Dual R (F.obj X)) (x : F.obj X),
            φ (F.fiberCoendMk X (y ⊗ₜ x)) = ψ (F.fiberCoendMk X (y ⊗ₜ x))) → φ = ψ := by
        exact fun φ ψ h => Submodule.linearMap_qext _ (DirectSum.linearMap_ext _ fun X =>
          TensorProduct.ext' fun y x => h X y x)
      refine hext _ _ fun X y x => ?_
      simp only [LinearMap.comp_apply, hmk, _root_.map_sum, LinearMap.rTensor_tmul, hε,
        TensorProduct.mk_apply]
      conv_rhs => rw [← (Module.Free.chooseBasis R (F.obj X)).sum_dual_apply_smul_coord y]
      simp only [sum_tmul, _root_.map_sum, ← smul_tmul', _root_.map_smul, tmul_sum, tmul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_tmul', smul_eq_mul, mul_one]
    lTensor_counit_comp_comul := by
      have hext : ∀ φ ψ : F.fiberCoend →ₗ[R] F.fiberCoend ⊗[R] R,
          (∀ (X : C) (y : Module.Dual R (F.obj X)) (x : F.obj X),
            φ (F.fiberCoendMk X (y ⊗ₜ x)) = ψ (F.fiberCoendMk X (y ⊗ₜ x))) → φ = ψ := by
        exact fun φ ψ h => Submodule.linearMap_qext _ (DirectSum.linearMap_ext _ fun X =>
          TensorProduct.ext' fun y x => h X y x)
      refine hext _ _ fun X y x => ?_
      simp only [LinearMap.comp_apply, hmk, _root_.map_sum, LinearMap.lTensor_tmul, hε,
        LinearMap.flip_apply, TensorProduct.mk_apply]
      conv_rhs => rw [← (Module.Free.chooseBasis R (F.obj X)).sum_repr x]
      simp only [tmul_sum, _root_.map_sum, tmul_smul, _root_.map_smul, sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Module.Basis.coord_apply, smul_tmul, smul_eq_mul, mul_one] }

end CategoryTheory.Functor

/-- Jones's `κ`: the topological closure of the linear span of the commutators `x ξ - ξ x`
(`x ∈ N`, `ξ ∈ H`) in a topological `N`–`N` bimodule `H` (right action by `Nᵐᵒᵖ`), e.g. `L²(M_k)`.
See more: Jones, Planar algebras I, §4.1, within the proof of Theorem 4.1.18.
Catalogue: qt-def-the-subspace-of-commutator-closure. -/
def Submodule.commutatorClosure (𝕜 N H : Type*) [Ring 𝕜] [AddCommGroup H] [Module 𝕜 H]
    [TopologicalSpace H] [ContinuousAdd H] [ContinuousConstSMul 𝕜 H] [SMul N H] [SMul Nᵐᵒᵖ H] :
    Submodule 𝕜 H :=
  (Submodule.span 𝕜 {η | ∃ (x : N) (ξ : H), x • ξ - MulOpposite.op x • ξ = η}).topologicalClosure

/-- Drinfeld's `G = {l ∈ A* | l(ab) = l(ba) for all a, b}`, the trace-like (cyclic) functionals,
as a subalgebra of the dual algebra `A*` (convolution product, unit `ε`).
See more: drinfeld-icm-1986, §11, unnumbered.
See more: drinfeld-icm-1986, §11, unnumbered, prose.
Catalogue: qt-def-the-subalgebra-of-trace-like-cyclic-functionals-on-a-hopf-al,
qt-def-the-trace-type-subalgebra-g-a-of-a-hopf-algebra. -/
def Bialgebra.traceFunctionals (R A : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A] :
    Subalgebra R (WithConv (A →ₗ[R] R)) where
  carrier := {l | ∀ a b : A, l (a * b) = l (b * a)}
  mul_mem' := by
    intro l l' hl hl'
    simp only [Set.mem_ofPred_eq] at *
    have key : ∀ X Y : A ⊗[R] A, TensorProduct.map l.ofConv l'.ofConv (X * Y) =
        TensorProduct.map l.ofConv l'.ofConv (Y * X) := by
      intro X Y
      induction X using TensorProduct.induction_on with
      | zero => simp only [zero_mul, map_zero, mul_zero]
      | add X₁ X₂ h₁ h₂ => simp only [mul_add, add_mul, map_add, h₁, h₂]
      | tmul a b =>
        induction Y using TensorProduct.induction_on with
        | zero => simp only [mul_zero, map_zero, zero_mul]
        | add Y₁ Y₂ h₁ h₂ => simp only [mul_add, add_mul, map_add, h₁, h₂]
        | tmul c d =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul]
          rw [hl a c, hl' b d]
    intro a b
    rw [LinearMap.convMul_apply, LinearMap.convMul_apply, Bialgebra.comul_mul,
      Bialgebra.comul_mul, key]
  add_mem' := by
    intro l l' hl hl'
    simp only [Set.mem_ofPred_eq] at *
    intro a b
    simp only [ofConv_add, LinearMap.add_apply, hl a b, hl' a b]
  algebraMap_mem' := by
    intro r
    simp only [Set.mem_ofPred_eq]
    intro a b
    simp only [LinearMap.convAlgebraMap_apply, Algebra.algebraMap_self, counit_mul,
      RingHom.id_apply, smul_eq_mul, mul_comm]
