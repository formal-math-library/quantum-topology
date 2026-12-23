import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.Submodule.Ker

universe u v w

open TensorProduct

/-- A derivation of an `R`-algebra `A` into an `A`-bimodule `M` (a module over `A ⊗[R] Aᵐᵒᵖ`
whose `R`-action is the restricted one): an `R`-linear map with
`d (a * b) = a • d b + d a • b`, written `(a ⊗ 1) • d b + (1 ⊗ bᵒᵖ) • d a`.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered (p. 1320, second paragraph).
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.2, unnumbered.
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
structure BimoduleDerivation (R : Type u) (A : Type v) (M : Type w) [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module (A ⊗[R] Aᵐᵒᵖ) M] [Module R M]
    [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) M] extends A →ₗ[R] M where
  /-- The Leibniz rule `d (a b) = a d(b) + d(a) b`. -/
  leibniz' (a b : A) :
    toFun (a * b) =
      (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • toFun b + ((1 : A) ⊗ₜ[R] MulOpposite.op b) • toFun a

namespace BimoduleDerivation

variable {R : Type u} {A : Type v} {M : Type w} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module (A ⊗[R] Aᵐᵒᵖ) M] [Module R M] [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) M]

/-- A bimodule derivation is a function `A → M`.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered (p. 1320, second paragraph).
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.2, unnumbered.
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
instance instFunLike : FunLike (BimoduleDerivation R A M) A M where
  coe d := d.toFun
  coe_injective d₁ d₂ h := by
    cases d₁; cases d₂; congr; exact DFunLike.coe_injective h

/-- A bimodule derivation is an `R`-linear map.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered (p. 1320, second paragraph).
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.2, unnumbered.
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
instance instLinearMapClass : LinearMapClass (BimoduleDerivation R A M) R A M where
  map_add d := d.toLinearMap.map_add'
  map_smulₛₗ d := d.toLinearMap.map_smul'

/-- Two bimodule derivations agreeing pointwise are equal.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered (p. 1320, second paragraph).
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.2, unnumbered.
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
@[ext]
theorem ext {d₁ d₂ : BimoduleDerivation R A M} (h : ∀ a, d₁ a = d₂ a) : d₁ = d₂ :=
  DFunLike.ext _ _ h

/-- The zero derivation.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered (p. 1320, second paragraph).
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.2, unnumbered.
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
instance instZero : Zero (BimoduleDerivation R A M) :=
  ⟨{ toLinearMap := 0
     leibniz' := fun a b => by
       change (0 : M) = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • (0 : M) + ((1 : A) ⊗ₜ[R] MulOpposite.op b) • 0
       rw [smul_zero, smul_zero, add_zero] }⟩

/-- The pointwise sum of two derivations.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered (p. 1320, second paragraph).
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.2, unnumbered.
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
instance instAdd : Add (BimoduleDerivation R A M) :=
  ⟨fun d₁ d₂ =>
    { toLinearMap := d₁.toLinearMap + d₂.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.add_apply, LinearMap.toFun_eq_coe]
        rw [show d₁.toLinearMap (a * b) = _ from d₁.leibniz' a b,
          show d₂.toLinearMap (a * b) = _ from d₂.leibniz' a b, smul_add, smul_add]
        exact add_add_add_comm _ _ _ _ }⟩

/-- The pointwise scalar multiple of a derivation, for scalars commuting with `R` and `Aᵉ`
(in particular `R` itself and `ℕ`).
See more: Lurie, Higher Algebra, §7.3.5, unnumbered (p. 1320, second paragraph).
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.2, unnumbered.
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
instance instSMul {S : Type*} [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]
    [SMulCommClass S (A ⊗[R] Aᵐᵒᵖ) M] : SMul S (BimoduleDerivation R A M) :=
  ⟨fun s d =>
    { toLinearMap := s • d.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.smul_apply, LinearMap.toFun_eq_coe]
        rw [show d.toLinearMap (a * b) = _ from d.leibniz' a b, smul_add, smul_comm s,
          smul_comm s ((1 : A) ⊗ₜ[R] MulOpposite.op b)]
        rfl }⟩

/-- Bimodule derivations form an additive commutative monoid under pointwise addition.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered (p. 1320, second paragraph).
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.2, unnumbered.
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
instance instAddCommMonoid : AddCommMonoid (BimoduleDerivation R A M) :=
  DFunLike.coe_injective.addCommMonoid _ rfl (fun _ _ => rfl) fun _ _ => rfl

/-- `Der_R(A, M)` is a module over any ring of scalars commuting with `R` and `Aᵉ`, in
particular an `R`-module, under pointwise operations.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered (p. 1320, second paragraph).
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.2, unnumbered.
Catalogue: ht-def-derivation-of-an-associative-algebra. -/
instance instModule {S : Type*} [Semiring S] [Module S M] [SMulCommClass R S M]
    [SMulCommClass S (A ⊗[R] Aᵐᵒᵖ) M] : Module S (BimoduleDerivation R A M) :=
  DFunLike.coe_injective.module S ⟨⟨DFunLike.coe, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

end BimoduleDerivation

namespace Algebra

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A]

/-- The bimodule `I_{A/R}` of noncommutative differentials of an `R`-algebra `A`: the kernel of
the multiplication `Aᵉ = A ⊗[R] Aᵐᵒᵖ → A`, `a ⊗ bᵒᵖ ↦ a b`, as a sub-`Aᵉ`-module (left ideal)
of `Aᵉ`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered (p. 1320, second paragraph).
Catalogue: ht-def-noncommutative-associative-algebra-k-hler-differentials. -/
noncomputable def noncommKaehler : Submodule (A ⊗[R] Aᵐᵒᵖ) (A ⊗[R] Aᵐᵒᵖ) :=
  letI : Module (A ⊗[R] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
  LinearMap.ker (LinearMap.toSpanSingleton (A ⊗[R] Aᵐᵒᵖ) A 1)

/-- The universal derivation `d : A → I_{A/R}`, `d a = 1 ⊗ aᵒᵖ - a ⊗ 1` (the image of
`1 ⊗ a ⊗ 1` under `A ⊗ A ⊗ A → I_{A/R}`, `x ⊗ y ⊗ z ↦ x ⊗ (y z)ᵒᵖ - x y ⊗ zᵒᵖ`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §19.1, unnumbered.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered (p. 1320, second paragraph).
Catalogue: ht-def-noncommutative-associative-algebra-k-hler-differentials. -/
noncomputable def noncommKaehlerD : BimoduleDerivation R A (noncommKaehler R A) where
  toFun a := ⟨1 ⊗ₜ MulOpposite.op a - a ⊗ₜ 1, by
    let _ : Module (A ⊗[R] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
    simp only [noncommKaehler, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
      TensorProduct.Algebra.smul_def, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul,
      smul_eq_mul, one_smul, mul_one, sub_self]⟩
  map_add' a b := by
    ext
    simp only [MulOpposite.op_add, tmul_add, add_tmul, Submodule.coe_add]
    abel
  map_smul' c a := by
    ext
    simp only [MulOpposite.op_smul, tmul_smul, smul_tmul', RingHom.id_apply,
      SetLike.val_smul_of_tower, smul_sub]
  leibniz' a b := by
    ext
    simp only [MulOpposite.op_mul, Submodule.coe_add, SetLike.val_smul, smul_eq_mul, mul_sub,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, sub_add_sub_cancel']

end Algebra
