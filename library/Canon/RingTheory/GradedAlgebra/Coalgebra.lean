import Canon.RingTheory.Bialgebra.FilteredGraded
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Ideal.Maps

open scoped TensorProduct DirectSum

namespace TensorProduct

section Grade

variable {R ι M N : Type*} [CommSemiring R] [AddMonoid ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The degree-`n` part `(M ⊗ N)_n = ∑_{i+j=n} M_i ⊗ N_j` of the tensor product of internally
graded `R`-modules, as a submodule of `M ⊗[R] N`. It is the span of the `m ⊗ n` with `m ∈ M_i`,
`n ∈ N_j` and `i + j = n`. This is the grading of the tensor product `A ⊗ B` of graded algebras
(`𝒜 ᵍ⊗[R] ℬ` is `A ⊗[R] B` with the signed product), and of `C ⊗ C` in the coproduct of a graded
coalgebra.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.2.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1 §1; Definitions 2.1–2.2;
Grinberg–Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Definition 1.3.15.
Catalogue: ht-con-tensor-product-of-graded-algebras. -/
def grade (ℳ : ι → Submodule R M) (𝒩 : ι → Submodule R N) (n : ι) : Submodule R (M ⊗[R] N) :=
  ⨆ p : {ij : ι × ι // ij.1 + ij.2 = n},
    Submodule.map₂ (TensorProduct.mk R M N) (ℳ p.1.1) (𝒩 p.1.2)

end Grade

section Koszul

variable {R ι C D : Type*} [CommRing R] [CommSemiring ι] [Module ι (Additive ℤˣ)] [DecidableEq ι]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  (𝒞 : ι → Submodule R C) (𝒟 : ι → Submodule R D)
  [DirectSum.Decomposition 𝒞] [DirectSum.Decomposition 𝒟]

/-- The Koszul swap `γ : C ⊗ D ≅ D ⊗ C`, `γ(c ⊗ d) = (-1)^{|c||d|} d ⊗ c` for homogeneous `c`, `d`,
of internally graded modules. It is Mathlib's `TensorProduct.gradedComm` on `(⨁ 𝒞 i) ⊗ (⨁ 𝒟 i)`,
transported along the decompositions. This is the Koszul sign rule (ht-con-koszul-sign-rule) in the
form the graded coproduct needs: `γψ = ψ` defines cocommutativity.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.2.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1 §1; Definition 2.2; Rognes,
Spectral Sequences; Freed, Differential geometry, Remark 4.27.
Catalogue: ht-def-cocommutative-coalgebra-2. -/
def internalGradedComm : C ⊗[R] D ≃ₗ[R] D ⊗[R] C :=
  TensorProduct.congr (DirectSum.decomposeLinearEquiv 𝒞) (DirectSum.decomposeLinearEquiv 𝒟) ≪≫ₗ
    gradedComm R (fun i => 𝒞 i) (fun i => 𝒟 i) ≪≫ₗ
    (TensorProduct.congr (DirectSum.decomposeLinearEquiv 𝒟)
      (DirectSum.decomposeLinearEquiv 𝒞)).symm

end Koszul

end TensorProduct

namespace GradedAlgebra

section Augmentation

variable {R ι A : Type*} [CommSemiring R] [DecidableEq ι] [AddMonoid ι] [Semiring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- An augmentation `ε : A → R` of a graded `R`-algebra. It is a map of graded algebras to `R`
concentrated in degree `0`: an `R`-algebra map that vanishes on `A_n` for every `n ≠ 0`. The
algebra map `A → R` alone is not enough: evaluation at `1` on `R[x]` with `|x| = 1` is an algebra
map but is not graded.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.2.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1 §1; Definitions 2.1–2.2;
Grinberg–Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Definition 1.3.15.
Catalogue: ht-def-augmentation-ideal-4. -/
structure Augmentation extends A →ₐ[R] R where
  /-- `ε` is zero in every nonzero degree (the grading of `R` is concentrated in degree `0`). -/
  map_eq_zero_of_ne' : ∀ {n : ι}, n ≠ 0 → ∀ a ∈ 𝒜 n, toFun a = 0

variable {𝒜} in
/-- The augmentation ideal `IA = ker ε` of an augmented graded algebra. Since `εη = id`,
`A ≅ R ⊕ IA` as `R`-modules.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.2.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1 §1; Definitions 2.1–2.2;
Grinberg–Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Definition 1.3.15.
Catalogue: ht-def-augmentation-ideal-4. -/
def Augmentation.ideal (ε : Augmentation 𝒜) : Ideal A :=
  RingHom.ker ε.toAlgHom

end Augmentation

section Comm

variable {R ι A : Type*} [CommRing R] [CommSemiring ι] [Module ι (Additive ℤˣ)] [DecidableEq ι]
  [Ring A] [Algebra R A] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- A graded algebra is (graded-)commutative if `φ ∘ γ = φ : A ⊗ A → A`. Here `φ` is the product and
`γ` is the Koszul braiding `GradedTensorProduct.comm`, so `ab = (-1)^{|a||b|} ba` for homogeneous
`a` and `b`. The statement is on `A ⊗[R] A`, and `GradedTensorProduct.of` identifies it with
`𝒜 ᵍ⊗[R] 𝒜`.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.2.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definition 2.1.
Catalogue: ht-def-graded-commutative-algebra. -/
class IsGradedComm : Prop where
  /-- `φ γ = φ`. -/
  mul'_comm (x : A ⊗[R] A) : LinearMap.mul' R A ((GradedTensorProduct.of R 𝒜 𝒜).symm
    (GradedTensorProduct.comm 𝒜 𝒜 (GradedTensorProduct.of R 𝒜 𝒜 x))) = LinearMap.mul' R A x

end Comm

end GradedAlgebra

namespace GradedCoalgebra

variable {R ι C D : Type*} [CommRing R] [CommSemiring ι] [Module ι (Additive ℤˣ)] [DecidableEq ι]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  (𝒞 : ι → Submodule R C) (𝒟 : ι → Submodule R D)
  [DirectSum.Decomposition 𝒞] [DirectSum.Decomposition 𝒟]
  [CoalgebraStruct R C] [CoalgebraStruct R D]

/-- The tensor product `C ⊗ D` of graded coalgebras. Its counit is `ε ⊗ ε : C ⊗ D → R ⊗ R = R` and
its coproduct is `(id ⊗ γ ⊗ id)(ψ ⊗ ψ) : C ⊗ D → C ⊗ C ⊗ D ⊗ D → C ⊗ D ⊗ C ⊗ D`, with the Koszul
swap `γ` on the middle factors. So `ψ(c ⊗ d) = ∑ (-1)^{|c''||d'|} (c' ⊗ d') ⊗ (c'' ⊗ d'')`. This
is a definition (not an instance), because Mathlib's unsigned `Coalgebra (C ⊗[R] D)` already
exists.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.2.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1 §1; Definitions 2.1–2.2;
Grinberg–Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Definition 1.3.15.
Catalogue: ht-con-tensor-product-of-coalgebras. -/
noncomputable abbrev tensorCoalgebraStruct : CoalgebraStruct R (C ⊗[R] D) where
  comul := (TensorProduct.assoc R C C (D ⊗[R] D) ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl R C) ((TensorProduct.assoc R C D D).symm ≪≫ₗ
        TensorProduct.congr (TensorProduct.internalGradedComm 𝒞 𝒟) (LinearEquiv.refl R D) ≪≫ₗ
        TensorProduct.assoc R D C D) ≪≫ₗ
      (TensorProduct.assoc R C D (C ⊗[R] D)).symm).toLinearMap ∘ₗ
    TensorProduct.map Coalgebra.comul Coalgebra.comul
  counit := (TensorProduct.lid R R).toLinearMap ∘ₗ
    TensorProduct.map Coalgebra.counit Coalgebra.counit

/-- A graded coalgebra is cocommutative if `γψ = ψ : C → C ⊗ C`, with `γ` the Koszul swap. So the
coproduct is unchanged by `c' ⊗ c'' ↦ (-1)^{|c'||c''|} c'' ⊗ c'`. This differs from Mathlib's
unsigned `Coalgebra.IsCocomm` when there are odd-degree elements.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.2.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1 §1; Definition 2.2; Rognes,
Spectral Sequences; Freed, Differential geometry, Remark 4.27.
Catalogue: ht-def-cocommutative-coalgebra-2. -/
class IsGradedCocomm : Prop where
  /-- `γψ = ψ`. -/
  comul_comm (c : C) :
    TensorProduct.internalGradedComm 𝒞 𝒞 (Coalgebra.comul (R := R) c) = Coalgebra.comul c

end GradedCoalgebra
