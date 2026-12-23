/-
The category `O_int` of a quantum group and the completion of the quantum group over it.
-/
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Canon.QuantumGroup.CoOpposite
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.WeightModule
import Canon.QuantumGroup.RootLattice
import Canon.RootSystem.Basic
import Canon.Hopf.Representation
import Canon.Lemmas.QuantumGroup.SmallModules

/-!
# The category `O_int` and the completion `𝒰`

For a Cartan datum `C` of finite type and `q` not a root of unity, `O_int` is the category of the
finite-dimensional representations of type 1 of `U = U_q(𝔤)`; for finite type these are exactly
the integrable modules of category `O`.  Tensor products are formed with the comultiplication
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` of `Uq.bialgebraCop`.

## Main definitions

* `QuantumGroup.OIntRep C q`: the objects of `O_int`.
* `QuantumGroup.OIntRep.unit`, `QuantumGroup.OIntRep.tensor`: the trivial
  representation and the tensor product.
* `QuantumGroup.OIntRep.completion C q`: the completion `𝒰`, the natural endomorphisms of
  the forgetful functor.
* `QuantumGroup.OIntRep.ofUq C q`: the map `U → 𝒰`.
* `QuantumGroup.OIntRep.completionTwo C q`: the completion `𝒰⁽²⁾` of `U ⊗ U`.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (q : kˣ)

/-- An object of the category **`O_int`** of the quantum group `U = U_q(𝔤)` of the root lattice
of a Cartan datum of finite type, `q` not a root of unity: a finite-dimensional representation of
`U` of type 1, that is one on a space `V` that is the sum of its weight spaces for the weights in
`P`, on which `K_i` acts as `q ^ (α_i, λ)`.

The morphisms are the homomorphisms of representations, `Hopf.IsRepHom`.

See more: balagovic-kolb-universal-k-matrix p.14
See more: balagovic-kolb-universal-k-matrix p.45
Convention: `𝔤` is of finite type, as the source assumes for the universal K-matrix (p.45), where by its remark the integrable modules in category `O` are the finite-dimensional type 1 ones; `x : I → ℤ` lists values on simple coroots, identifying `P` with `I → ℤ`, so `K_i` acts by `q ^ (d i * x i)`. -/
structure OIntRep [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)] where
  /-- The underlying vector space. -/
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  /-- The action of the quantum group. -/
  ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V
  /-- The weight spaces span. -/
  iSup_weightSpace :
    ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) = ⊤
  /-- The space is finite-dimensional. -/
  finiteDimensional : FiniteDimensional k V

namespace OIntRep

variable {C q} [hfin : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

instance instAddCommGroup (M : OIntRep C q) : AddCommGroup M.V := M.addCommGroup

instance instModule (M : OIntRep C q) : Module k M.V := M.module

instance instFiniteDimensional (M : OIntRep C q) : FiniteDimensional k M.V :=
  M.finiteDimensional

/-- The weight space of `M` of weight `x`, as a subspace of the underlying space. -/
noncomputable def weightPiece (M : OIntRep C q) (x : I → ℤ) : Submodule k M.V :=
  weightSpace q (RootDatum.rootLattice C) (RepModule M.ρ) (C.weight x)

omit [DecidableEq I] in
/-- Membership in a weight space. -/
theorem mem_weightPiece {M : OIntRep C q} {x : I → ℤ} {v : M.V} :
    v ∈ M.weightPiece x ↔ ∀ μ, M.ρ (Uq.K k q (RootDatum.rootLattice C) μ) v =
      ((q ^ C.weight x μ : kˣ) : k) • v :=
  Iff.rfl

/-- The tensor product of two representations through the comultiplication
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i` of `Uq.bialgebraCop`. -/
noncomputable def tensorRho {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V)
    (σ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k W) :
    Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k (V ⊗[k] W) :=
  @Hopf.tensorRep k (Uq k q (RootDatum.rootLattice C)) V W _ _
    (Uq.bialgebraCop k q (RootDatum.rootLattice C)) _ _ _ _ ρ σ

omit [Fintype I] [DecidableEq I] hfin hq in
/-- The value of the tensor product of two representations at a tensor `∑ a ⊗ b` of `U ⊗ U`
equal to the comultiplication of `u`. -/
theorem tensorRho_apply {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V)
    (σ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k W)
    (u : Uq k q (RootDatum.rootLattice C)) :
    tensorRho ρ σ u = Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V) (N := W)
      (Algebra.TensorProduct.map ρ σ (Uq.comulOp k q (RootDatum.rootLattice C) u)) :=
  rfl

omit [DecidableEq I] in
/-- A tensor of vectors of weights `x` and `y` has weight `x + y`. -/
theorem tmul_mem_weightSpace {M N : OIntRep C q} {x y : I → ℤ} {v : M.V} {w : N.V}
    (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y) :
    v ⊗ₜ[k] w ∈ weightSpace q (RootDatum.rootLattice C) (RepModule (tensorRho M.ρ N.ρ))
      (C.weight (x + y)) := by
  intro μ
  have hxy : C.weight (x + y) μ = C.weight x μ + C.weight y μ := by
    rw [← AddMonoidHom.add_apply]
    refine DFunLike.congr_fun (Finsupp.addHom_ext fun i n => ?_) μ
    simp [CartanDatum.weight, mul_add]
  change tensorRho M.ρ N.ρ (Uq.K k q (RootDatum.rootLattice C) μ) (v ⊗ₜ[k] w) = _
  rw [tensorRho_apply, Uq.comulOp_K, Algebra.TensorProduct.map_tmul]
  change M.ρ _ v ⊗ₜ[k] N.ρ _ w = _
  rw [mem_weightPiece.1 hv μ, mem_weightPiece.1 hw μ, TensorProduct.smul_tmul_smul, hxy, zpow_add,
    Units.val_mul]
  rfl

omit [Fintype I] [DecidableEq I] hfin hq in
/-- The trivial representation is of weight zero. -/
theorem iSup_weightSpace_trivialRep :
    ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C)
      (RepModule (Hopf.trivialRep k (Uq k q (RootDatum.rootLattice C)))) (C.weight x) = ⊤ := by
  refine eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem 0 fun μ => ?_
  have h : Coalgebra.counit (R := k) (Uq.K k q (RootDatum.rootLattice C) μ) = (1 : k) :=
    Uq.counit_K μ
  change Coalgebra.counit (R := k) (Uq.K k q (RootDatum.rootLattice C) μ) * (show k from v) = _
  rw [h, one_mul]
  have h0 : C.weight 0 μ = 0 := by
    have : C.weight 0 = 0 := Finsupp.addHom_ext fun i n => by simp [CartanDatum.weight]
    rw [this]; rfl
  rw [h0, zpow_zero, Units.val_one, one_smul]

omit [DecidableEq I] in
/-- The weight spaces of a tensor product span. -/
theorem iSup_weightSpace_tensorRho (M N : OIntRep C q) :
    ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) (RepModule (tensorRho M.ρ N.ρ))
      (C.weight x) = ⊤ := by
  rw [eq_top_iff]
  rintro t -
  change M.V ⊗[k] N.V at t
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul v w =>
    have hv : v ∈ ⨆ x, M.weightPiece x := by
      rw [show ⨆ x, M.weightPiece x = ⊤ from M.iSup_weightSpace]; exact Submodule.mem_top
    have hw : w ∈ ⨆ y, N.weightPiece y := by
      rw [show ⨆ y, N.weightPiece y = ⊤ from N.iSup_weightSpace]; exact Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact add_mem ha hb
    | mem x v hv =>
      induction hw using Submodule.iSup_induction' with
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact add_mem ha hb
      | mem y w hw => exact Submodule.mem_iSup_of_mem (x + y) (tmul_mem_weightSpace hv hw)

/-- The trivial representation, an object of `O_int`. -/
noncomputable def unit : OIntRep C q where
  V := k
  ρ := Hopf.trivialRep k (Uq k q (RootDatum.rootLattice C))
  iSup_weightSpace := iSup_weightSpace_trivialRep
  finiteDimensional := inferInstance

/-- The tensor product of two objects of `O_int`, with the action through the comultiplication
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`.

See more: balagovic-kolb-universal-k-matrix p.16 -/
noncomputable def tensor (M N : OIntRep C q) : OIntRep C q where
  V := M.V ⊗[k] N.V
  ρ := tensorRho M.ρ N.ρ
  iSup_weightSpace := iSup_weightSpace_tensorRho M N
  finiteDimensional := inferInstance

section Completion

variable (C q)

/-- The **completion `𝒰`** of the quantum group: the algebra of the natural endomorphisms of
the forgetful functor from `O_int` to vector spaces, that is of the families `(X_M)` of linear
maps `X_M : M → M` with `f X_M = X_N f` for every homomorphism of representations `f : M → N`.

See more: balagovic-kolb-universal-k-matrix p.15
Convention: the objects range over representations on spaces in the universe of the ground field, which up to isomorphism are all of them. -/
noncomputable def completion : Subalgebra k (∀ M : OIntRep C q, Module.End k M.V) where
  carrier := {X | ∀ (M N : OIntRep C q) (f : M.V →ₗ[k] N.V),
    Hopf.IsRepHom M.ρ N.ρ f → f ∘ₗ X M = X N ∘ₗ f}
  mul_mem' {X Y} hX hY M N f hf := by
    simp only [Pi.mul_apply, Module.End.mul_eq_comp]
    rw [← LinearMap.comp_assoc, hX M N f hf, LinearMap.comp_assoc, hY M N f hf,
      LinearMap.comp_assoc]
  add_mem' {X Y} hX hY M N f hf := by
    simp only [Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp, hX M N f hf, hY M N f hf]
  algebraMap_mem' r M N f _ := by
    ext v
    simp [Algebra.algebraMap_eq_smul_one, Pi.smul_apply]

variable {C q} in
omit [DecidableEq I] in
/-- The actions of an element of the quantum group commute with every homomorphism. -/
theorem rho_mem_completion (u : Uq k q (RootDatum.rootLattice C)) :
    (fun M : OIntRep C q => M.ρ u) ∈ completion C q :=
  fun _ _ _ hf => hf u

/-- The map `U → 𝒰` that sends an element of the quantum group to its actions on the objects of
`O_int`.

See more: balagovic-kolb-universal-k-matrix p.15 -/
noncomputable def ofUq : Uq k q (RootDatum.rootLattice C) →ₐ[k] completion C q :=
  (AlgHom.pi fun M : OIntRep C q => M.ρ).codRestrict _ rho_mem_completion

/-- The **completion `𝒰⁽²⁾`** of `U ⊗ U`: the algebra of the natural endomorphisms of the
functor `(M, N) ↦ M ⊗ N` from pairs of objects of `O_int` to vector spaces.

See more: balagovic-kolb-universal-k-matrix p.16 -/
noncomputable def completionTwo :
    Subalgebra k (∀ M N : OIntRep C q, Module.End k (M.V ⊗[k] N.V)) where
  carrier := {X | ∀ (M N M' N' : OIntRep C q) (f : M.V →ₗ[k] M'.V) (g : N.V →ₗ[k] N'.V),
    Hopf.IsRepHom M.ρ M'.ρ f → Hopf.IsRepHom N.ρ N'.ρ g →
      TensorProduct.map f g ∘ₗ X M N = X M' N' ∘ₗ TensorProduct.map f g}
  mul_mem' {X Y} hX hY M N M' N' f g hf hg := by
    simp only [Pi.mul_apply, Module.End.mul_eq_comp]
    rw [← LinearMap.comp_assoc, hX M N M' N' f g hf hg, LinearMap.comp_assoc,
      hY M N M' N' f g hf hg, LinearMap.comp_assoc]
  add_mem' {X Y} hX hY M N M' N' f g hf hg := by
    simp only [Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp, hX M N M' N' f g hf hg,
      hY M N M' N' f g hf hg]
  algebraMap_mem' r M N M' N' f g _ _ := by
    refine TensorProduct.ext' fun v w => ?_
    simp [Algebra.algebraMap_eq_smul_one, Pi.smul_apply]

omit [DecidableEq I] in
/-- A tensor of two homomorphisms of representations is one of the tensor products. -/
theorem isRepHom_map {M N M' N' : OIntRep C q} {f : M.V →ₗ[k] M'.V} {g : N.V →ₗ[k] N'.V}
    (hf : Hopf.IsRepHom M.ρ M'.ρ f) (hg : Hopf.IsRepHom N.ρ N'.ρ g) :
    Hopf.IsRepHom (tensorRho M.ρ N.ρ) (tensorRho M'.ρ N'.ρ) (TensorProduct.map f g) := by
  intro u
  simp only [tensorRho_apply]
  induction Uq.comulOp k q (RootDatum.rootLattice C) u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | tmul a b =>
    refine TensorProduct.ext' fun v w => ?_
    change f (M.ρ a v) ⊗ₜ[k] g (N.ρ b w) = M'.ρ a (f v) ⊗ₜ[k] N'.ρ b (g w)
    rw [show f (M.ρ a v) = M'.ρ a (f v) from LinearMap.congr_fun (hf a) v,
      show g (N.ρ b w) = N'.ρ b (g w) from LinearMap.congr_fun (hg b) w]

variable {C q} in
omit [DecidableEq I] in
/-- A natural endomorphism restricts to a natural endomorphism of the tensor products. -/
theorem tensor_mem_completionTwo
    (X : completion C q) :
    (fun M N : OIntRep C q => (X.1 (M.tensor N) : Module.End k (M.V ⊗[k] N.V))) ∈
      completionTwo C q :=
  fun M N M' N' _ _ hf hg => X.2 (M.tensor N) (M'.tensor N') _ (isRepHom_map C q hf hg)

/-- The **comultiplication** `Δ : 𝒰 → 𝒰⁽²⁾`, the restriction of a natural endomorphism to the
tensor products: `(Δ X)_{M,N} = X_{M ⊗ N}`.

See more: balagovic-kolb-universal-k-matrix p.16
See more: balagovic-kolb-universal-k-matrix p.45
Convention: in the setting of `O_int`, finite type and `q` not a root of unity, which the source assumes where it computes coproducts of universal K-matrices (p.45); p.16 gives the same formula for any symmetrizable `𝔤`. -/
noncomputable def comul :
    completion C q →ₐ[k] completionTwo C q :=
  AlgHom.codRestrict
    { toFun := fun X (M N : OIntRep C q) =>
        (X.1 (M.tensor N) : Module.End k (M.V ⊗[k] N.V))
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
    _ tensor_mem_completionTwo

end Completion

end OIntRep

end QuantumGroup
