/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/LinearAlgebra/TensorProduct/Associator.lean
  Copyright (c) 2018 Kenny Lau. Authors: Kenny Lau, Mario Carneiro
-/
import Canon.RingTheory.Bialgebra.FilteredGraded
import Canon.RingTheory.HopfAlgebra.Comodule.Cotensor
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.TensorProduct.Graded.External

noncomputable section

open TensorProduct Coalgebra DirectSum

section Relative

variable (R A M N : Type*) [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N]

/-- The relations `λ ⊗ id − id ⊗ ξ : M ⊗ A ⊗ N → M ⊗ N` of the relative tensor product: the image
of `(m ⊗ a) ⊗ n ↦ (m · a) ⊗ n − m ⊗ (a · n)` for a right `A`-module `M` and a left `A`-module `N`.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, §20.4.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definition 4.1;
Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Definition 7.1.
Catalogue: ht-def-tensor-product-over-an-algebra. -/
def RelativeTensorProduct.relations : Submodule R (M ⊗[R] N) :=
  LinearMap.range ((TensorProduct.lift ((Algebra.lsmul R R M :
      Aᵐᵒᵖ →ₐ[R] Module.End R M).toLinearMap
      ∘ₗ (MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ).toLinearMap).flip).rTensor N -
    (TensorProduct.lift (Algebra.lsmul R R N : A →ₐ[R] Module.End R N).toLinearMap).lTensor M ∘ₗ
      (TensorProduct.assoc R M A N).toLinearMap)

/-- The tensor product `M ⊗_A N` of a right `A`-module `M` and a left `A`-module `N` over an
`R`-algebra `A`: the cokernel of `λ ⊗ id − id ⊗ ξ : M ⊗ A ⊗ N → M ⊗ N`, an `R`-module.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, §20.4.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definition 4.1;
Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Definition 7.1.
Catalogue: ht-def-tensor-product-over-an-algebra. -/
abbrev RelativeTensorProduct : Type _ :=
  M ⊗[R] N ⧸ RelativeTensorProduct.relations R A M N

end Relative

section Indecomposables

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (ε : A →ₐ[R] R) (N : Type*)
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- The submodule `IA · N` of a left `A`-module `N` over an augmented algebra `ε : A → R`: the
`R`-span of the `a • n` with `a ∈ IA = ker ε`.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, Definition 20.4.2.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definition 4.2; Rognes, Spectral
Sequences, Definition 7.7.4.
Catalogue: ht-def-module-of-indecomposables-of-a-module-over-an-algebra. -/
def Module.decomposables : Submodule R N :=
  LinearMap.ker ε.toLinearMap • (⊤ : Submodule R N)

/-- The module `Q_A N = R ⊗_A N = N / (IA · N)` of `A`-indecomposable elements of a left
`A`-module `N` over an augmented algebra `ε : A → R`.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, Definition 20.4.2.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definition 4.2; Rognes, Spectral
Sequences, Definition 7.7.4.
Catalogue: ht-def-module-of-indecomposables-of-a-module-over-an-algebra. -/
abbrev Module.Indecomposables : Type _ :=
  N ⧸ Module.decomposables ε N

end Indecomposables

section Coextended

variable (R C N : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid N] [Module R N]

/-- The coextended left `C`-comodule `(C ⊗ N, ψ ⊗ id)` on an `R`-module `N`.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, Definition 20.4.3.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definition 4.3; May, A Concise
Course in Algebraic Topology.
Catalogue: ht-def-comodule-over-a-coalgebra. -/
def LeftComodule.coextended : LeftComodule R C (C ⊗[R] N) where
  coact := (TensorProduct.assoc R C C N).toLinearMap ∘ₗ (comul (R := R) (A := C)).rTensor N
  coassoc := by
    refine TensorProduct.ext' fun c n => ?_
    let H : (C ⊗[R] (C ⊗[R] C)) ⊗[R] N →ₗ[R] C ⊗[R] (C ⊗[R] (C ⊗[R] N)) :=
      (TensorProduct.assoc R C C N).toLinearMap.lTensor C ∘ₗ
        (TensorProduct.assoc R C (C ⊗[R] C) N).toLinearMap
    have h₁ (x : C ⊗[R] C) : TensorProduct.assoc R C C (C ⊗[R] N)
        ((comul (R := R) (A := C)).rTensor (C ⊗[R] N) (TensorProduct.assoc R C C N (x ⊗ₜ n))) =
        H (TensorProduct.assoc R C C C (comul.rTensor C x) ⊗ₜ n) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add x y hx hy => simp_all only [add_tmul, map_add]
      | tmul a b =>
        simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul]
        induction comul (R := R) a using TensorProduct.induction_on with
        | zero => simp only [zero_tmul, map_zero]
        | add u v hu hv => simp_all only [add_tmul, map_add]
        | tmul p q =>
          simp only [assoc_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
            LinearMap.lTensor_tmul, H]
    have h₂ (x : C ⊗[R] C) : ((TensorProduct.assoc R C C N).toLinearMap ∘ₗ
        (comul (R := R) (A := C)).rTensor N).lTensor C (TensorProduct.assoc R C C N (x ⊗ₜ n)) =
        H (comul.lTensor C x ⊗ₜ n) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add x y hx hy => simp_all only [add_tmul, map_add]
      | tmul a b =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
        induction comul (R := R) b using TensorProduct.induction_on with
        | zero => simp only [zero_tmul, map_zero, tmul_zero]
        | add u v hu hv => simp_all only [add_tmul, map_add, tmul_add]
        | tmul p q =>
          simp only [assoc_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
            LinearMap.lTensor_tmul, H]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul]
    rw [h₁, h₂, Coalgebra.coassoc_apply]
  counit_coact := by
    refine TensorProduct.ext' fun c n => ?_
    have h (x : C ⊗[R] C) : TensorProduct.lid R (C ⊗[R] N) ((counit (R := R) (A := C)).rTensor
        (C ⊗[R] N) (TensorProduct.assoc R C C N (x ⊗ₜ n))) =
        TensorProduct.lid R C (counit.rTensor C x) ⊗ₜ n := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add x y hx hy => simp_all only [add_tmul, map_add]
      | tmul a b =>
        simp only [assoc_tmul, LinearMap.rTensor_tmul, lid_tmul, TensorProduct.smul_tmul']
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
      LinearMap.id_apply]
    rw [h, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

end Coextended

section Diagonal

variable {R : Type*} [CommRing R] {M N P Q : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  (𝒩 : ℤ → Submodule R N) (ℬ : ℤ → Submodule R P) [Decomposition 𝒩] [Decomposition ℬ]

/-- The switch map `γ : N ⊗ P → P ⊗ N`, `γ(n ⊗ p) = (-1)^{ij} p ⊗ n` for `n ∈ N_i`, `p ∈ P_j`, of
internally `ℤ`-graded `R`-modules (Koszul sign rule); Mathlib's `TensorProduct.gradedComm`
transported along the decompositions.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, Definition 20.4.5.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1 §1; Definition 4.5; Friedman,
Singular intersection homology; Freed, Differential geometry, Remark 4.27.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
def TensorProduct.koszulComm : N ⊗[R] P ≃ₗ[R] P ⊗[R] N :=
  TensorProduct.congr (decomposeLinearEquiv 𝒩) (decomposeLinearEquiv ℬ) ≪≫ₗ
    TensorProduct.gradedComm R (fun i => 𝒩 i) (fun i => ℬ i) ≪≫ₗ
    (TensorProduct.congr (decomposeLinearEquiv ℬ) (decomposeLinearEquiv 𝒩)).symm

/-- The middle switch `id ⊗ γ ⊗ id : M ⊗ N ⊗ (P ⊗ Q) → M ⊗ P ⊗ (N ⊗ Q)` with the Koszul sign of
`γ : N ⊗ P → P ⊗ N`.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, Definition 20.4.5.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1 §1; Definition 4.5; Friedman,
Singular intersection homology; Freed, Differential geometry, Remark 4.27.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
def TensorProduct.koszulTensorTensorTensorComm :
    M ⊗[R] N ⊗[R] (P ⊗[R] Q) ≃ₗ[R] M ⊗[R] P ⊗[R] (N ⊗[R] Q) :=
  (TensorProduct.assoc R (M ⊗[R] N) P Q).symm ≪≫ₗ
    TensorProduct.congr (TensorProduct.assoc R M N P ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl R M) (TensorProduct.koszulComm 𝒩 ℬ) ≪≫ₗ
      (TensorProduct.assoc R M P N).symm) (LinearEquiv.refl R Q) ≪≫ₗ
    TensorProduct.assoc R (M ⊗[R] P) N Q

variable {A : Type*} [Ring A] [Algebra R A] [Coalgebra R A] (𝒜 : ℤ → Submodule R A)
  [Decomposition 𝒜]

/-- The diagonal action of `A` on the tensor product `N ⊗ P` of left `A`-modules, where `A` carries
a coproduct `ψ`: `(ξ ⊗ ξ') ∘ (id ⊗ γ ⊗ id) ∘ (ψ ⊗ id) : A ⊗ N ⊗ P → N ⊗ P`. That is,
`a ⊗ n ⊗ p ↦ Σ (-1)^{|a''| |n|} a' n ⊗ a'' p`.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, Definition 20.4.5.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1 §1; Definition 4.5; Friedman,
Singular intersection homology; Freed, Differential geometry, Remark 4.27.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
def Module.diagonalAction [Module A N] [IsScalarTower R A N] [Module A P] [IsScalarTower R A P] :
    A ⊗[R] (N ⊗[R] P) →ₗ[R] N ⊗[R] P :=
  TensorProduct.map (TensorProduct.lift (Algebra.lsmul R R N : A →ₐ[R] Module.End R N).toLinearMap)
      (TensorProduct.lift (Algebra.lsmul R R P : A →ₐ[R] Module.End R P).toLinearMap) ∘ₗ
    (TensorProduct.koszulTensorTensorTensorComm 𝒜 𝒩).toLinearMap ∘ₗ
    (comul (R := R) (A := A)).rTensor (N ⊗[R] P)

/-- The diagonal coaction on the tensor product `N ⊗ P` of left `A`-comodules, where `A` carries a
product `φ`: `(φ ⊗ id) ∘ (id ⊗ γ ⊗ id) ∘ (ν ⊗ ν') : N ⊗ P → A ⊗ N ⊗ P`. That is,
`n ⊗ p ↦ Σ (-1)^{|n₀| |p₋₁|} n₋₁ p₋₁ ⊗ n₀ ⊗ p₀`.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, Definition 20.4.5.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definition 4.5 (dual part);
Baumann–Riche, Notes on the geometric Satake equivalence, arXiv:1703.07288; Rognes, Spectral
Sequences.
Catalogue: ht-def-internalized-a-comodule-structure-on-a-tensor-product-of-a-c. -/
def LeftComodule.diagonalCoact (U : LeftComodule R A N) (V : LeftComodule R A P) :
    N ⊗[R] P →ₗ[R] A ⊗[R] (N ⊗[R] P) :=
  (LinearMap.mul' R A).rTensor (N ⊗[R] P) ∘ₗ
    (TensorProduct.koszulTensorTensorTensorComm 𝒩 𝒜).toLinearMap ∘ₗ
    TensorProduct.map U.coact V.coact

end Diagonal

section Structures

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] [Coalgebra R A]
  (𝒜 : ℤ → Submodule R A)

/-- An `A`-module algebra: a graded `R`-algebra `B` on which `A` acts from the left, with degrees
adding up, so that the product `B ⊗ B → B` is `A`-linear for the diagonal action and the unit
`R → B` is `A`-linear, `R` being an `A`-module through `ε`. Here `A` is a graded algebra with a
coproduct and a counit; the other laws of a graded bialgebra are not asked of it.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, Definition 20.4.5.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1 §1; Definition 4.5; Friedman,
Singular intersection homology; Freed, Differential geometry, Remark 4.27.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
structure Module.IsModuleAlgebra [GradedAlgebra 𝒜] {B : Type*} [Ring B] [Algebra R B] [Module A B]
    [IsScalarTower R A B] (ℬ : ℤ → Submodule R B) [GradedAlgebra ℬ] : Prop where
  /-- Degrees add under the action. -/
  smul_mem : ∀ {i j : ℤ} {a : A} {x : B}, a ∈ 𝒜 i → x ∈ ℬ j → a • x ∈ ℬ (i + j)
  /-- The product is linear: `a (x y) = Σ (-1)^{|a''| |x|} (a' x) (a'' y)`. -/
  smul_mul : ∀ (a : A) (x y : B),
    a • (x * y) = LinearMap.mul' R B (Module.diagonalAction ℬ 𝒜 (a ⊗ₜ (x ⊗ₜ y)))
  /-- The unit is linear: `a 1 = ε(a) 1`. -/
  smul_one : ∀ a : A, a • (1 : B) = counit (R := R) a • (1 : B)

/-- An `A`-module coalgebra: a graded `R`-coalgebra `B` on which `A` acts from the left, with
degrees adding up, so that the coproduct `B → B ⊗ B` is `A`-linear for the diagonal action and the
counit `B → R` is `A`-linear, `R` being an `A`-module through `ε`. Here `A` is a graded algebra with
a coproduct and a counit; the other laws of a graded bialgebra are not asked of it.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, Definition 20.4.5.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1 §1; Definition 4.5; Friedman,
Singular intersection homology; Freed, Differential geometry, Remark 4.27.
Catalogue: ht-def-internalized-a-module-structure-on-a-tensor-product-of-a-mod. -/
structure Module.IsModuleCoalgebra [GradedAlgebra 𝒜] {B : Type*} [AddCommGroup B] [Module R B]
    [Coalgebra R B] [Module A B] [IsScalarTower R A B] (ℬ : ℤ → Submodule R B)
    [GradedCoalgebra ℬ] : Prop where
  /-- Degrees add under the action. -/
  smul_mem : ∀ {i j : ℤ} {a : A} {x : B}, a ∈ 𝒜 i → x ∈ ℬ j → a • x ∈ ℬ (i + j)
  /-- The coproduct is linear: `Δ(a x) = a · Δx`. -/
  comul_smul : ∀ (a : A) (x : B), comul (R := R) (a • x) =
    Module.diagonalAction ℬ 𝒜 (a ⊗ₜ comul (R := R) x)
  /-- The counit is linear: `ε(a x) = ε(a) ε(x)`. -/
  counit_smul : ∀ (a : A) (x : B),
    counit (R := R) (a • x) = counit (R := R) a * counit (R := R) x

/-- A left `A`-comodule `B` is graded: the coaction carries degree `n` into the sum of the
`A_i ⊗ B_j` with `i + j = n`.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, Definition 20.4.3.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definition 4.3; May, A Concise
Course in Algebraic Topology.
Catalogue: ht-def-comodule-over-a-coalgebra. -/
def LeftComodule.IsGraded {B : Type*} [AddCommGroup B] [Module R B] (ℬ : ℤ → Submodule R B)
    (U : LeftComodule R A B) : Prop :=
  ∀ n, ∀ x ∈ ℬ n, U.coact x ∈
    ⨆ (ij : ℤ × ℤ) (_ : ij.1 + ij.2 = n), Submodule.map₂ (TensorProduct.mk R A B) (𝒜 ij.1) (ℬ ij.2)

/-- An `A`-comodule algebra: a graded `R`-algebra `B` with a graded left `A`-comodule structure `ν`
whose product `B ⊗ B → B` is a map of comodules for the diagonal coaction and whose unit `R → B` is
a map of comodules, `R` being an `A`-comodule through `η`. Here `A` is a graded coalgebra with a
product and a unit; the other laws of a graded bialgebra are not asked of it.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, Definition 20.4.5.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definition 4.5 (dual part);
Baumann–Riche, Notes on the geometric Satake equivalence, arXiv:1703.07288; Rognes, Spectral
Sequences.
Catalogue: ht-def-internalized-a-comodule-structure-on-a-tensor-product-of-a-c. -/
structure LeftComodule.IsComoduleAlgebra [GradedCoalgebra 𝒜] {B : Type*} [Ring B] [Algebra R B]
    (ℬ : ℤ → Submodule R B) [GradedAlgebra ℬ] (U : LeftComodule R A B) : Prop where
  /-- The coaction preserves degrees. -/
  isGraded : U.IsGraded 𝒜 ℬ
  /-- The product is a map of comodules: `ν(x y) = (id ⊗ φ_B)(ν_{B ⊗ B}(x ⊗ y))`. -/
  coact_mul : ∀ x y : B, U.coact (x * y) =
    (LinearMap.mul' R B).lTensor A (LeftComodule.diagonalCoact ℬ 𝒜 U U (x ⊗ₜ y))
  /-- The unit is a map of comodules: `ν(1) = 1 ⊗ 1`. -/
  coact_one : U.coact 1 = (1 : A) ⊗ₜ (1 : B)

/-- An `A`-comodule coalgebra: a graded `R`-coalgebra `B` with a graded left `A`-comodule structure
`ν` whose coproduct `B → B ⊗ B` is a map of comodules for the diagonal coaction and whose counit
`B → R` is a map of comodules, `R` being an `A`-comodule through `η`. Here `A` is a graded coalgebra
with a product and a unit; the other laws of a graded bialgebra are not asked of it.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, Definition 20.4.5.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definition 4.5 (dual part);
Baumann–Riche, Notes on the geometric Satake equivalence, arXiv:1703.07288; Rognes, Spectral
Sequences.
Catalogue: ht-def-internalized-a-comodule-structure-on-a-tensor-product-of-a-c. -/
structure LeftComodule.IsComoduleCoalgebra [GradedCoalgebra 𝒜] {B : Type*} [AddCommGroup B]
    [Module R B] [Coalgebra R B] (ℬ : ℤ → Submodule R B) [GradedCoalgebra ℬ]
    (U : LeftComodule R A B) : Prop where
  /-- The coaction preserves degrees. -/
  isGraded : U.IsGraded 𝒜 ℬ
  /-- The coproduct is a map of comodules: `ν_{B ⊗ B}(Δx) = (id ⊗ Δ)(ν x)`. -/
  diagonalCoact_comul : ∀ x : B, LeftComodule.diagonalCoact ℬ 𝒜 U U (comul (R := R) x) =
    (comul (R := R) (A := B)).lTensor A (U.coact x)
  /-- The counit is a map of comodules: `(id ⊗ ε)(ν x) = 1 ⊗ ε(x)`. -/
  lTensor_counit : ∀ x : B,
    (counit (R := R) (A := B)).lTensor A (U.coact x) = (1 : A) ⊗ₜ counit (R := R) x

end Structures
