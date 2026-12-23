import Canon.RingTheory.Frobenius.Basic
import Canon.RingTheory.Frobenius.Form
import Canon.RingTheory.Frobenius.Separable
import Mathlib.Algebra.FiniteSupport.Defs
import Mathlib.RingTheory.GradedAlgebra.Basic

open TensorProduct MulOpposite

universe u v w

/-- A graded algebra `A = ⊕ᵢ 𝒜 i` is *finite* if `𝒜 i = 0` for all but finitely many `i`.
See more: Turaev, HQFTs in dimension 2 and group algebras, Remark 9.7.3.
Catalogue: qt-def-finite-algebra. -/
def GradedAlgebra.HasFiniteSupport {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R]
    [Semiring A] [Algebra R A] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] : Prop :=
  Function.HasFiniteSupport 𝒜

namespace Algebra

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]

/-- The `k`-dual `Â = Hom_k(A, k)` of a `k`-algebra `A`, an `A`-`A`-bimodule by
`(a · f · b)(x) = f(b x a)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.2, unnumbered
(p. 234, prose).
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
def DualBimodule : Type (max u v) := Module.Dual k A

namespace DualBimodule

/-- The additive group of `Â`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.2, unnumbered
(p. 234, prose).
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
instance : AddCommGroup (DualBimodule k A) := inferInstanceAs (AddCommGroup (Module.Dual k A))
/-- The left `A`-action on `Â`: `(a · f)(x) = f(x a)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.2, unnumbered
(p. 234, prose).
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
instance : Module A (DualBimodule k A) where
  smul a f := (f : Module.Dual k A) ∘ₗ LinearMap.mulRight k a
  one_smul f := LinearMap.ext fun x => congrArg (DFunLike.coe (F := Module.Dual k A) f) (mul_one x)
  mul_smul a b f := LinearMap.ext fun x =>
    congrArg (DFunLike.coe (F := Module.Dual k A) f) (mul_assoc x a b).symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b f := LinearMap.ext fun x =>
    (congrArg (DFunLike.coe (F := Module.Dual k A) f) (mul_add x a b)).trans (map_add _ _ _)
  zero_smul f := LinearMap.ext fun x =>
    (congrArg (DFunLike.coe (F := Module.Dual k A) f) (mul_zero x)).trans (map_zero _)

/-- The `k`-module `Â`: the left `A`-action restricted along `algebraMap k A`,
`(c · f)(x) = f(x c)`, which is `c f(x)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.2, unnumbered
(p. 234, prose).
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
instance : Module k (DualBimodule k A) := Module.compHom _ (algebraMap k A)

/-- `Hom_k(A, k) ≃ Â` (the identity on underlying functionals), `k`-linear since
`f(x · algebraMap c) = c f(x)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.2, unnumbered
(p. 234, prose).
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
def ofDual : Module.Dual k A ≃ₗ[k] DualBimodule k A where
  toFun f := f
  invFun f := f
  map_add' _ _ := rfl
  map_smul' c f := LinearMap.ext fun x => by
    change c • f x = f (x * algebraMap k A c)
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul]
  left_inv _ := rfl
  right_inv _ := rfl

/-- The right `A`-action on `Â`, as a left `Aᵐᵒᵖ`-action: `(f · b)(x) = f(b x)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.2, unnumbered
(p. 234, prose).
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
instance : Module Aᵐᵒᵖ (DualBimodule k A) where
  smul b f := (ofDual k A).symm f ∘ₗ LinearMap.mulLeft k b.unop
  one_smul f := LinearMap.ext fun x => congrArg ((ofDual k A).symm f) (one_mul x)
  mul_smul a b f := LinearMap.ext fun x =>
    congrArg ((ofDual k A).symm f) (mul_assoc b.unop a.unop x)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b f := LinearMap.ext fun x =>
    (congrArg ((ofDual k A).symm f) (add_mul a.unop b.unop x)).trans (map_add _ _ _)
  zero_smul f := LinearMap.ext fun x =>
    (congrArg ((ofDual k A).symm f) (zero_mul x)).trans (map_zero _)

/-- The two actions commute: `(a · f) · b = a · (f · b) = (x ↦ f(b x a))`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.2, unnumbered
(p. 234, prose).
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
instance : SMulCommClass A Aᵐᵒᵖ (DualBimodule k A) where
  smul_comm a b f := LinearMap.ext fun x =>
    congrArg ((ofDual k A).symm f) (mul_assoc b.unop x a).symm

/-- The left action is `k`-bilinear: `(c a) · f = c (a · f)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.2, unnumbered
(p. 234, prose).
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
instance : IsScalarTower k A (DualBimodule k A) where
  smul_assoc c a f := by
    change (c • a) • f = algebraMap k A c • a • f
    rw [Algebra.smul_def, mul_smul]

/-- The right action is `k`-bilinear: `f · (c b) = c (f · b)`, i.e. `f((c b) x) = c f(b x)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.2, unnumbered
(p. 234, prose).
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
instance : IsScalarTower k Aᵐᵒᵖ (DualBimodule k A) where
  smul_assoc c b f := LinearMap.ext fun x => by
    change (ofDual k A).symm f (unop (c • b) * x) =
      (ofDual k A).symm f (b.unop * (x * algebraMap k A c))
    rw [unop_smul, smul_mul_assoc, ← mul_assoc, ← Algebra.commutes, ← Algebra.smul_def]

/-- `(a · f)(x) = f(x a)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.2, unnumbered
(p. 234, prose).
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
@[simp] theorem ofDual_symm_smul (a : A) (f : DualBimodule k A) (x : A) :
    (ofDual k A).symm (a • f) x = (ofDual k A).symm f (x * a) := rfl

/-- `(f · b)(x) = f(b x)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.2, unnumbered
(p. 234, prose).
Catalogue: qt-def-k-dual-of-an-algebra-as-an-a-a-bimodule. -/
@[simp] theorem ofDual_symm_op_smul (b : A) (f : DualBimodule k A) (x : A) :
    (ofDual k A).symm (op b • f) x = (ofDual k A).symm f (b * x) := rfl

end DualBimodule

/-- EGNO's separable Frobenius algebra `(A, Δ)` in `Vec`: `Δ : A → A ⊗ A` is coassociative and an
`A`-bimodule map, `Δ(xy) = (x ⊗ 1) Δ(y) = Δ(x) (1 ⊗ y)`, and `m ∘ Δ : A → A` is an isomorphism
(equivalently `u = m Δ(1)` is invertible, a characterisation).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §9.1, unnumbered (algebraic warm-up).
Catalogue: qt-def-separable-algebra-3. -/
structure IsSeparableFrobeniusComul (Δ : A →ₗ[k] A ⊗[k] A) : Prop where
  /-- `Δ` is coassociative. -/
  coassoc :
    (_root_.TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ
  /-- `Δ(xy) = (x ⊗ 1) Δ(y)`. -/
  comul_mul_left (x y : A) : Δ (x * y) = (x ⊗ₜ[k] (1 : A)) * Δ y
  /-- `Δ(xy) = Δ(x) (1 ⊗ y)`. -/
  comul_mul_right (x y : A) : Δ (x * y) = Δ x * ((1 : A) ⊗ₜ[k] y)
  /-- `m ∘ Δ` is bijective. -/
  bijective_mul'_comp : Function.Bijective (LinearMap.mul' k A ∘ₗ Δ)

end Algebra

namespace Module

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]

/-- The twist `M_γ` of a right `A`-module `M` by an automorphism `γ` of `A`: as a
`k`-module it is `M`, and `a ∈ A` acts by `m ·_γ a = m · γ(a)`.
See more: Rouquier, 2-Kac–Moody algebras, §2.1, unnumbered.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
def Twist (_γ : A ≃ₐ[k] A) (M : Type w) : Type w := M

variable (γ : A ≃ₐ[k] A) (M : Type w) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]

/-- The additive group of `M_γ`.
See more: Rouquier, 2-Kac–Moody algebras, §2.1, unnumbered.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
instance : AddCommGroup (Twist γ M) := inferInstanceAs (AddCommGroup M)
/-- The `k`-module `M_γ`.
See more: Rouquier, 2-Kac–Moody algebras, §2.1, unnumbered.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
instance : Module k (Twist γ M) := inferInstanceAs (Module k M)

/-- The twisted right action `m ·_γ a = m · γ(a)`: restriction of scalars along `γ`.
See more: Rouquier, 2-Kac–Moody algebras, §2.1, unnumbered.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
instance : Module Aᵐᵒᵖ (Twist γ M) := Module.compHom M (RingHom.op (γ : A →+* A))

/-- `M ≃ M_γ` (the identity).
See more: Rouquier, 2-Kac–Moody algebras, §2.1, unnumbered.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
def Twist.of : M ≃ₗ[k] Twist γ M := LinearEquiv.refl k M

/-- `m ·_γ a = m · γ(a)`.
See more: Rouquier, 2-Kac–Moody algebras, §2.1, unnumbered.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
@[simp] theorem Twist.op_smul_of (a : A) (m : M) :
    op a • Twist.of γ M m = Twist.of γ M (op (γ a) • m) := rfl

/-- The left `A`-action on `M_γ`, inherited from `M` (so that a bimodule twists to a bimodule).
See more: Rouquier, 2-Kac–Moody algebras, §2.1, unnumbered.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
instance [Module A M] : Module A (Twist γ M) := inferInstanceAs (Module A M)

/-- The inherited left action commutes with the twisted right action.
See more: Rouquier, 2-Kac–Moody algebras, §2.1, unnumbered.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
instance [Module A M] [SMulCommClass A Aᵐᵒᵖ M] : SMulCommClass A Aᵐᵒᵖ (Twist γ M) where
  smul_comm a b (m : M) := smul_comm a (op (γ b.unop)) m

/-- The inherited left action is `k`-bilinear.
See more: Rouquier, 2-Kac–Moody algebras, §2.1, unnumbered.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
instance [Module A M] [IsScalarTower k A M] : IsScalarTower k A (Twist γ M) :=
  inferInstanceAs (IsScalarTower k A M)

/-- The twisted right action is `k`-bilinear, since `γ` is `k`-linear: `m ·_γ (c a) = c (m ·_γ a)`.
See more: Rouquier, 2-Kac–Moody algebras, §2.1, unnumbered.
Catalogue: qt-def-twist-of-a-module-by-an-automorphism. -/
instance [IsScalarTower k Aᵐᵒᵖ M] : IsScalarTower k Aᵐᵒᵖ (Twist γ M) where
  smul_assoc c b (m : M) := by
    change op (γ (unop (c • b))) • m = c • (op (γ b.unop) • m)
    rw [unop_smul, map_smul, op_smul, smul_assoc]

end Module

/-- The invariants `M^A = {m ∈ M | a m = m a for all a ∈ A}` of an `A`-bimodule `M`.
See more: Rouquier, 2-Kac–Moody algebras, §2.1, unnumbered.
Catalogue: qt-not-invariant-submodule-of-a-bimodule. -/
def Submodule.bimoduleInvariants (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
    (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] : Submodule k M where
  carrier := {m | ∀ a : A, a • m = op a • m}
  add_mem' {m n} hm hn a := by rw [smul_add, smul_add, hm a, hn a]
  zero_mem' a := by rw [smul_zero, smul_zero]
  smul_mem' c m hm a := by rw [smul_comm a c m, hm a, smul_comm c (op a) m]

/-- `ker 2X(M) = {t ∈ M | 2 X t = 0}` for an operator `X` on a module `M`.
See more: Khovanov, A categorification of the Jones polynomial, p. 51, prose.
Catalogue: qt-not-notation-ker-2x-m. -/
def Module.End.kerTwoMul {R : Type u} [Semiring R] {M : Type v} [AddCommMonoid M] [Module R M]
    (X : Module.End R M) : Submodule R M :=
  LinearMap.ker ((2 : ℕ) • X)

namespace LinearMap

variable {k : Type u} [CommSemiring k] {I : Type v} {W : I → Type w} [∀ i, AddCommMonoid (W i)]
  [∀ i, Module k (W i)] {N : Type*} [AddCommMonoid N] [Module k N]

/-- The scalar-weighted diagonal map `x ↦ (cᵢ xᵢ)ᵢ` on the product `∀ i, W i` (that is, `Πᵢ Wᵢ`).
No `Finite I` is assumed: the product is the direct sum `⊕ᵢ Wᵢ` only when `I` is finite.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §4.3.3,
unnumbered.
Catalogue: qt-not-scalar-weighted-diagonal-map-shorthand. -/
def weightedDiagonal (c : I → k) : (∀ i, W i) →ₗ[k] ∀ i, W i :=
  LinearMap.piMap fun i => c i • LinearMap.id

/-- `Σᵢ cᵢ F` for `F` with domain the product `∀ i, W i`: the composite `F ∘ weightedDiagonal c`.
No `Finite I` is assumed; the product is the direct sum `⊕ᵢ Wᵢ` only when `I` is finite.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §4.3.3,
unnumbered.
Catalogue: qt-not-scalar-weighted-diagonal-map-shorthand. -/
def weightedPrecomp (F : (∀ i, W i) →ₗ[k] N) (c : I → k) : (∀ i, W i) →ₗ[k] N :=
  F ∘ₗ weightedDiagonal c

/-- `Σᵢ cᵢ F` for `F` with codomain the product `∀ i, W i`: the composite `weightedDiagonal c ∘ F`.
No `Finite I` is assumed; the product is the direct sum `⊕ᵢ Wᵢ` only when `I` is finite.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §4.3.3,
unnumbered.
Catalogue: qt-not-scalar-weighted-diagonal-map-shorthand. -/
def weightedPostcomp (F : N →ₗ[k] ∀ i, W i) (c : I → k) : N →ₗ[k] ∀ i, W i :=
  weightedDiagonal c ∘ₗ F

/-- `(weightedDiagonal c x)ᵢ = cᵢ xᵢ` for `x` in the product `∀ i, W i`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §4.3.3,
unnumbered.
Catalogue: qt-not-scalar-weighted-diagonal-map-shorthand. -/
@[simp] theorem weightedDiagonal_apply (c : I → k) (x : ∀ i, W i) (i : I) :
    weightedDiagonal c x i = c i • x i := rfl

end LinearMap
