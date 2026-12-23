import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Hochschild homology of a graded algebra

For a graded-commutative ring `R`, a graded `R`-algebra `A` that is flat over `R`, and a graded
`A`-bimodule `M`, the Hochschild homology `HH_{p,q}(A; M)` is the group `Tor_{p,q}` of `M` and
`A` over the enveloping algebra of `A`: `p` is the homological degree and `q` the internal
degree.  All three gradings are by the integers and any degree may occur, so the Koszul rule
gives signs in the commutation of scalars and in the last face.

The group is computed by the standard complex.  Its term of degree `p` is `M ⊗ A ⊗ ⋯ ⊗ A`, with
`p` factors `A`, all tensor products over `R`; as `R` need not be commutative, this is built as
the tensor power over `ℤ` modulo the relations `x r ⊗ a = x ⊗ r a`.  Its boundary is the
alternating sum of the faces

* `m ⊗ a₁ ⊗ ⋯ ⊗ aₚ ↦ m a₁ ⊗ a₂ ⊗ ⋯ ⊗ aₚ`,
* `m ⊗ a₁ ⊗ ⋯ ⊗ aₚ ↦ m ⊗ a₁ ⊗ ⋯ ⊗ aᵢ aᵢ₊₁ ⊗ ⋯ ⊗ aₚ` for `0 < i < p`,
* `m ⊗ a₁ ⊗ ⋯ ⊗ aₚ ↦ (-1)^{|aₚ| (|m| + |a₁| + ⋯ + |aₚ₋₁|)} aₚ m ⊗ a₁ ⊗ ⋯ ⊗ aₚ₋₁`.

A chain has internal degree `q` when it is a sum of tensors of homogeneous elements whose
degrees add up to `q`.

## Main definitions

* `Algebra.GradedHochschildHomology 𝓡 𝒜 ℳ hR hA hM hflat p q`: the group `HH_{p,q}(A; M)`.
* `Algebra.GradedHochschildHomology.classOf`: the class of a cycle.

The tensors and faces without signs, over a commutative ring of scalars, are the helper
definitions `chains`, `leftAction`, `rightMul`, `innerBoundary`, `lastFace` and `degree`, with
`boundary`, `cycles`, `boundaries` and `mk` for their homology.  The signs and the scalars are
the helpers `evenPart`, `parity`, `koszulTwist`, `koszulBoundary` and `scalarRelations`, from
which `koszulCycles` and `koszulBoundaries` are formed.
-/

universe u v

open TensorProduct

noncomputable section

namespace Algebra

namespace GradedHochschildHomology

section Complex

variable (R : Type u) [CommRing R] (A M : Type v) [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The chains of degree `p` of the standard complex of the algebra `A` over `R` with
coefficients in the bimodule `M`: the `R`-module `M ⊗ A ⊗ ⋯ ⊗ A` with `p` factors `A`, built
from the left, so that the chains of degree `p + 1` are the tensors `x ⊗ a` of a chain `x` of
degree `p` and an element `a` of `A`. -/
def chains : ℕ → ModuleCat.{v} R
  | 0 => ModuleCat.of R M
  | p + 1 => ModuleCat.of R (chains p ⊗[R] A)

/-- The chain `x ⊗ a` of degree `p + 1`, for a chain `x` of degree `p` and an element `a` of
`A`, as a bilinear map: `(m ⊗ a₁ ⊗ ⋯ ⊗ aₚ) ⊗ a = m ⊗ a₁ ⊗ ⋯ ⊗ aₚ ⊗ a`. -/
def tmul (p : ℕ) : chains R A M p →ₗ[R] A →ₗ[R] chains R A M (p + 1) :=
  show chains R A M p →ₗ[R] A →ₗ[R] chains R A M p ⊗[R] A from
    TensorProduct.mk R (chains R A M p) A

/-- The left action of `A` on the chains of degree `p`, through the coefficients:
`b • (m ⊗ a₁ ⊗ ⋯ ⊗ aₚ) = b m ⊗ a₁ ⊗ ⋯ ⊗ aₚ`. -/
def leftAction : (p : ℕ) → A →ₗ[R] chains R A M p →ₗ[R] chains R A M p
  | 0 => (Algebra.lsmul R R M : A →ₐ[R] Module.End R M).toLinearMap
  | p + 1 => show A →ₗ[R] chains R A M p ⊗[R] A →ₗ[R] chains R A M p ⊗[R] A from
      LinearMap.rTensorHom A ∘ₗ leftAction p

/-- The multiplication of the last two factors of a chain of degree `p + 1`, a chain of degree
`p`: `m ⊗ a ↦ m a` for `p = 0`, with the right action of `A` on `M`, and
`m ⊗ a₁ ⊗ ⋯ ⊗ aₚ ⊗ aₚ₊₁ ↦ m ⊗ a₁ ⊗ ⋯ ⊗ aₚ aₚ₊₁` for `p > 0`. -/
def rightMul : (p : ℕ) → chains R A M (p + 1) →ₗ[R] chains R A M p
  | 0 => show M ⊗[R] A →ₗ[R] M from
      _root_.TensorProduct.lift
        (((Algebra.lsmul R R M : Aᵐᵒᵖ →ₐ[R] Module.End R M).toLinearMap ∘ₗ
          (MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ).toLinearMap).flip)
  | p + 1 => show (chains R A M p ⊗[R] A) ⊗[R] A →ₗ[R] chains R A M p ⊗[R] A from
      LinearMap.lTensor (chains R A M p) (LinearMap.mul' R A) ∘ₗ
        (_root_.TensorProduct.assoc R (chains R A M p) A A).toLinearMap

/-- The alternating sum of all the faces but the last one, from the chains of degree `p + 1`
to the chains of degree `p`:
`m ⊗ a₁ ⊗ ⋯ ⊗ aₚ₊₁ ↦ m a₁ ⊗ a₂ ⊗ ⋯ ⊗ aₚ₊₁ + ∑ (-1)ⁱ m ⊗ a₁ ⊗ ⋯ ⊗ aᵢ aᵢ₊₁ ⊗ ⋯ ⊗ aₚ₊₁`, the sum
over `0 < i < p + 1`.  On a tensor `y ⊗ b` it is the sum of these faces of `y`, tensored with
`b`, and `(-1)ᵖ` times the product of the last two factors. -/
def innerBoundary : (p : ℕ) → chains R A M (p + 1) →ₗ[R] chains R A M p
  | 0 => rightMul R A M 0
  | p + 1 =>
      (show chains R A M (p + 2) →ₗ[R] chains R A M (p + 1) from
        LinearMap.rTensor A (innerBoundary p)) + (-1 : R) ^ (p + 1) • rightMul R A M (p + 1)

/-- The last face, from the chains of degree `p + 1` to the chains of degree `p`:
`m ⊗ a₁ ⊗ ⋯ ⊗ aₚ₊₁ ↦ aₚ₊₁ m ⊗ a₁ ⊗ ⋯ ⊗ aₚ`, with the left action of `A` on `M`. -/
def lastFace (p : ℕ) : chains R A M (p + 1) →ₗ[R] chains R A M p :=
  show chains R A M p ⊗[R] A →ₗ[R] chains R A M p from
    _root_.TensorProduct.lift (leftAction R A M p).flip

/-- The boundary of the standard complex, from the chains of degree `p + 1` to the chains of
degree `p`: the alternating sum of the faces, the last of which has the sign `(-1)ᵖ⁺¹`. -/
def boundary (p : ℕ) : chains R A M (p + 1) →ₗ[R] chains R A M p :=
  innerBoundary R A M p + (-1 : R) ^ (p + 1) • lastFace R A M p

end Complex

section Degree

variable (R : Type u) [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  {σA σM : Type*} [SetLike σA A] [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M]
  (𝒜 : ℤ → σA) (ℳ : ℤ → σM)

/-- The chains of degree `p` and internal degree `q`, for gradings `𝒜` of `A` and `ℳ` of `M`:
the sums of tensors `m ⊗ a₁ ⊗ ⋯ ⊗ aₚ` of homogeneous elements whose degrees add up to `q`.  In
degree zero they are the elements of `ℳ q`; in degree `p + 1` they are the sums of tensors
`x ⊗ a` of a chain `x` of degree `p` and internal degree `i` and an element `a` of `𝒜 j`, with
`i + j = q`. -/
def degree : (p : ℕ) → ℤ → AddSubgroup (chains R A M p)
  | 0, q => AddSubgroup.ofClass (ℳ q)
  | p + 1, q => AddSubgroup.closure
      {z | ∃ i j : ℤ, i + j = q ∧ ∃ x ∈ degree p i, ∃ a ∈ 𝒜 j, tmul R A M p x a = z}

/-- The cycles of degree `p` and internal degree `q` of the standard complex: the chains of
internal degree `q` whose boundary is zero; in degree zero every chain is a cycle. -/
def cycles : (p : ℕ) → ℤ → AddSubgroup (chains R A M p)
  | 0, q => degree R 𝒜 ℳ 0 q
  | p + 1, q => degree R 𝒜 ℳ (p + 1) q ⊓ (boundary R A M p).toAddMonoidHom.ker

/-- The boundaries of degree `p` and internal degree `q` of the standard complex: the
boundaries of the chains of degree `p + 1` and internal degree `q`. -/
def boundaries (p : ℕ) (q : ℤ) : AddSubgroup (chains R A M p) :=
  (degree R 𝒜 ℳ (p + 1) q).map (boundary R A M p).toAddMonoidHom

/-- The grading of the opposite algebra `Aᵐᵒᵖ`, which has the underlying module of `A` and the
reversed multiplication: an element has degree `i` when it has degree `i` in `A`. -/
def opGrading (i : ℤ) : AddSubgroup Aᵐᵒᵖ :=
  (AddSubgroup.ofClass (𝒜 i)).comap (MulOpposite.opAddEquiv (α := A)).symm.toAddMonoidHom

end Degree

section Koszul

variable {A M : Type v} [Ring A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  {σA σM : Type*} [SetLike σA A] [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M]

/-- The sum of the components of even degree of an element of a graded group. -/
def evenPart {N σN : Type*} [AddCommGroup N] [SetLike σN N] [AddSubgroupClass σN N]
    (𝒩 : ℤ → σN) [DirectSum.Decomposition 𝒩] : N →+ N :=
  (DirectSum.toAddMonoid fun i => if Even i then AddSubmonoidClass.subtype (𝒩 i) else 0).comp
    (DirectSum.decomposeAddEquiv 𝒩).toAddMonoidHom

/-- The sum of the components of odd degree of an element of a graded group. -/
def oddPart {N σN : Type*} [AddCommGroup N] [SetLike σN N] [AddSubgroupClass σN N]
    (𝒩 : ℤ → σN) [DirectSum.Decomposition 𝒩] : N →+ N :=
  AddMonoidHom.id N - evenPart 𝒩

variable (𝒜 : ℤ → σA) [DirectSum.Decomposition 𝒜] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ]

/-- The parity of the chains over `ℤ`: a chain of internal degree `n` goes to `(-1)ⁿ` times
itself. -/
def parity (𝒜 : ℤ → σA) [DirectSum.Decomposition 𝒜] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ] :
    (p : ℕ) → chains ℤ A M p →ₗ[ℤ] chains ℤ A M p
  | 0 => show M →ₗ[ℤ] M from (evenPart ℳ - oddPart ℳ).toIntLinearMap
  | p + 1 =>
      _root_.TensorProduct.map (parity 𝒜 ℳ p) (evenPart 𝒜 - oddPart 𝒜).toIntLinearMap

/-- The Koszul sign of carrying the last factor to the front: `x ⊗ a ↦ (-1)^{|x| |a|} x ⊗ a`. -/
def koszulTwist (𝒜 : ℤ → σA) [DirectSum.Decomposition 𝒜] (ℳ : ℤ → σM)
    [DirectSum.Decomposition ℳ] (p : ℕ) : chains ℤ A M (p + 1) →ₗ[ℤ] chains ℤ A M (p + 1) :=
  _root_.TensorProduct.map (LinearMap.id : chains ℤ A M p →ₗ[ℤ] chains ℤ A M p)
      (evenPart 𝒜).toIntLinearMap +
    _root_.TensorProduct.map (parity 𝒜 ℳ p) (oddPart 𝒜).toIntLinearMap

/-- The boundary of the standard complex with the Koszul sign: the alternating sum of the faces,
the last of which is `x ⊗ a ↦ (-1)^{|x| |a|} a x`, with the sign `(-1)ᵖ⁺¹` in the sum. -/
def koszulBoundary (p : ℕ) : chains ℤ A M (p + 1) →ₗ[ℤ] chains ℤ A M p :=
  innerBoundary ℤ A M p + (-1 : ℤ) ^ (p + 1) • (lastFace ℤ A M p ∘ₗ koszulTwist 𝒜 ℳ p)

variable {R : Type u} [Ring R] [Module R A] {σR : Type*} [SetLike σR R] (𝓡 : ℤ → σR)

omit [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℳ] in
/-- The chains over `ℤ` that vanish in the tensor product over `R`: in degree `p + 1` the group
generated by the tensors `y ⊗ a` with such a chain `y` and by the differences
`x r ⊗ a - x ⊗ r a` for homogeneous `x`, `r` and `a`, where `r` acts on `A` as `r • 1` does and
on the right of `x` through its last factor. -/
def scalarRelations : (p : ℕ) → AddSubgroup (chains ℤ A M p)
  | 0 => ⊥
  | p + 1 => AddSubgroup.closure
      ({z | ∃ y ∈ scalarRelations p, ∃ a, tmul ℤ A M p y a = z} ∪
        {z | ∃ (i j k : ℤ), ∃ x ∈ degree ℤ 𝒜 ℳ p i, ∃ r ∈ 𝓡 j, ∃ a ∈ 𝒜 k,
          tmul ℤ A M p (rightMul ℤ A M p (tmul ℤ A M p x (r • (1 : A)))) a -
            tmul ℤ A M p x (r • a) = z})

/-- The cycles of degree `p` and internal degree `q` in the tensors over `R`: the chains of
internal degree `q` whose boundary is a scalar relation. -/
def koszulCycles : (p : ℕ) → ℤ → AddSubgroup (chains ℤ A M p)
  | 0, q => degree ℤ 𝒜 ℳ 0 q
  | p + 1, q => degree ℤ 𝒜 ℳ (p + 1) q ⊓
      (scalarRelations 𝒜 ℳ 𝓡 p).comap (koszulBoundary 𝒜 ℳ p).toAddMonoidHom

/-- The boundaries of degree `p` and internal degree `q` in the tensors over `R`: the boundaries
of the chains of internal degree `q`, up to scalar relations. -/
def koszulBoundaries (p : ℕ) (q : ℤ) : AddSubgroup (chains ℤ A M p) :=
  (degree ℤ 𝒜 ℳ (p + 1) q).map (koszulBoundary 𝒜 ℳ p).toAddMonoidHom ⊔
    scalarRelations 𝒜 ℳ 𝓡 p

end Koszul

/-- A module is flat by equations: every relation `∑ fᵢ xᵢ = 0` comes from relations among the
scalars, `xᵢ = ∑ aᵢⱼ yⱼ` with `∑ fᵢ aᵢⱼ = 0`.  Over a commutative ring this is flatness. -/
def IsFlatByEquations (R : Type u) (A : Type v) [Ring R] [AddCommGroup A] [Module R A] : Prop :=
  ∀ ⦃l : ℕ⦄ (f : Fin l → R) (x : Fin l → A), ∑ i, f i • x i = 0 →
    ∃ (k : ℕ) (a : Fin l → Fin k → R) (y : Fin k → A),
      (∀ i, x i = ∑ j, a i j • y j) ∧ ∀ j, ∑ i, f i * a i j = 0

end GradedHochschildHomology

section Homology

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A]
  [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  {σR σA σM : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A] [AddSubgroupClass σA A]
  [SetLike σM M] [AddSubgroupClass σM M]

open GradedHochschildHomology in
/-- The Hochschild homology group `HH_{p,q}(A; M)` of a graded algebra `A` over a
graded-commutative ring `R`, flat as a module over `R`, with coefficients in a graded bimodule
`M` over `A`: the group `Tor` of `M` and `A` over the enveloping algebra `A ⊗ Aᵐᵒᵖ`, the graded
tensor product, in homological degree `p` and internal degree `q`, as the homology of the
standard complex.

The gradings `𝓡`, `𝒜` and `ℳ` are by the integers, with no degree excluded, and every action adds
degrees.  For `r`, `s`, `a`, `m` of degrees `i`, `j`, `j`, `j` the hypotheses are
`r s = (-1)^{ij} s r`; `a (r 1) = (-1)^{ij} r a`, which with `(r a) b = r (a b)` makes `A` an
algebra over `R`; and
`(r 1) m = (-1)^{ij} m (r 1)`, so that the bimodule, with `(a m) b = a (m b)`, is a module over
the enveloping algebra over `R`.  The boundary of `m ⊗ a₁ ⊗ ⋯ ⊗ aₚ` is

`m a₁ ⊗ a₂ ⊗ ⋯ ⊗ aₚ + ∑ (-1)ⁱ m ⊗ ⋯ ⊗ aᵢ aᵢ₊₁ ⊗ ⋯ ⊗ aₚ +
  (-1)^{p + |aₚ| (|m| + |a₁| + ⋯ + |aₚ₋₁|)} aₚ m ⊗ a₁ ⊗ ⋯ ⊗ aₚ₋₁`,

the sum over `0 < i < p`, in the tensor products over `R`.  The group is that of the cycles of
degree `p` and internal degree `q` modulo the boundaries of the chains of degree `p + 1` and
internal degree `q`.  For `M = A` it is written `HH_{p,q}(A)`.

Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.182.
See more: Nikolaus–Scholze, On topological cyclic homology, arXiv:1707.01799
See more: khovanov-triply-graded p.1
Convention: the corresponding `Ext` groups, when nothing has odd degree, are `GradedHochschildCohomology`; `Tor` is the standard complex's homology, `A` being flat over `R` (stated by equations); commutative is meant with the Koszul sign, and `a ⊗ bᵒᵖ` acts by `(-1)^{|b| |m|} a m b`. -/
def GradedHochschildHomology (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜]
    [SetLike.GradedSMul 𝓡 𝒜] [IsScalarTower R A A] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ]
    [SMulCommClass A Aᵐᵒᵖ M] [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
    (_hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
    (_hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (_hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (_hflat : IsFlatByEquations R A) (p : ℕ) (q : ℤ) : AddCommGrpCat.{v} :=
  AddCommGrpCat.of (koszulCycles 𝒜 ℳ 𝓡 p q ⧸
    (koszulBoundaries 𝒜 ℳ 𝓡 p q).addSubgroupOf (koszulCycles 𝒜 ℳ 𝓡 p q))

namespace GradedHochschildHomology

/-- The class in `HH_{p,q}(A; M)` of a cycle of degree `p` and internal degree `q`. -/
def classOf (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜]
    [SetLike.GradedSMul 𝓡 𝒜] [IsScalarTower R A A] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ]
    [SMulCommClass A Aᵐᵒᵖ M] [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (hflat : IsFlatByEquations R A) (p : ℕ) (q : ℤ) :
    koszulCycles 𝒜 ℳ 𝓡 p q →+ GradedHochschildHomology 𝓡 𝒜 ℳ hR hA hM hflat p q :=
  QuotientAddGroup.mk' _

end GradedHochschildHomology

end Homology

namespace GradedHochschildHomology

section EvenDegrees

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  {σR σA σM : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A] [AddSubgroupClass σA A]
  [SetLike σM M] [AddSubgroupClass σM M]

/-- When `R` and `A` vanish in the odd degrees, no sign occurs and the tensors may be formed
directly over `R`: the class of a cycle in the homology of that complex. -/
def mk (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜]
    [Module.Flat R A] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ] [SMulCommClass A Aᵐᵒᵖ M]
    [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
    [Fact (∀ i, Odd i → (∀ r ∈ 𝓡 i, r = 0) ∧ ∀ a ∈ 𝒜 i, a = 0)] (p : ℕ) (q : ℤ) :
    cycles R 𝒜 ℳ p q →+
      AddCommGrpCat.of (cycles R 𝒜 ℳ p q ⧸
        (boundaries R 𝒜 ℳ p q).addSubgroupOf (cycles R 𝒜 ℳ p q)) :=
  QuotientAddGroup.mk' _

end EvenDegrees

end GradedHochschildHomology

end Algebra
