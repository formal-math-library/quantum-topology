import Canon.RingTheory.Hochschild.Graded
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Hochschild cohomology of a graded algebra

For a graded-commutative ring `R`, a graded `R`-algebra `A` that is flat over `R` and a graded
`A`-bimodule `M`, the Hochschild cohomology `HH^{p,q}(A; M)` is the group `Ext^{p,q}` from `A` to
`M` over the enveloping algebra of `A`, in the graded modules.  All gradings are by the integers
and any degree may occur, so the Koszul rule gives signs.

A graded module over the enveloping algebra is a graded bimodule with `r m = (-1)^{|r| |m|} m r`
for the scalars `r`.  Flatness does not make the standard complex a projective resolution, so the
group is computed with the canonical resolution of `A` by free objects among these bimodules: the
one on the homogeneous elements of `A`, then, in each step, the one on the homogeneous elements of
the kernel of the map before.  A bimodule is a module over `A ⊗ Aᵐᵒᵖ`, the tensor product over `ℤ`,
and the free object on a generator `s` is that ring modulo the relations `r s = (-1)^{|r| |s|} s r`.

A map that lowers the degree by `q` has `f(a x b) = (-1)^{q |a|} a f(x) b`.

## Main definitions

* `Algebra.GradedHochschildCohomology 𝓡 𝒜 ℳ hR hA hM hflat p q`: the group `HH^{p,q}(A; M)`.
* `Algebra.GradedHochschildCohomology.mk`: the class of a cocycle.

The generators of the resolution, their degrees, the relations, the kernels, the cochains, the
cocycles and the coboundaries are the helper definitions `Generators`, `generators`, `freeDegree`,
`scalarRelations`, `leftSign`, `extend`, `cochains`, `coboundaryHom`, `cocycles` and
`coboundaries` of the namespace `Algebra.GradedHochschildCohomology`.
-/

universe u v

open TensorProduct

noncomputable section

namespace Algebra

namespace GradedHochschildCohomology

section Resolution

variable {A : Type v} [Ring A] {σA : Type*} [SetLike σA A] [AddSubgroupClass σA A] (𝒜 : ℤ → σA)

/-- The elements of degree `i` of `A ⊗ Aᵐᵒᵖ`: the sums of tensors `a ⊗ b` of homogeneous elements
whose degrees add up to `i`. -/
def envelopingDegree (i : ℤ) : AddSubgroup (A ⊗[ℤ] Aᵐᵒᵖ) :=
  AddSubgroup.closure {z | ∃ j l : ℤ, j + l = i ∧ ∃ a ∈ 𝒜 j, ∃ b ∈ 𝒜 l,
    a ⊗ₜ[ℤ] MulOpposite.op b = z}

variable (A) in
/-- One step of a resolution by graded bimodules: a set of generators, their degrees, and, in the
free module on them over `A ⊗ Aᵐᵒᵖ`, the elements that the map to the step before sends to zero. -/
def Generators : Type (v + 1) :=
  Σ carrier : Type v, (carrier → ℤ) × Submodule (A ⊗[ℤ] Aᵐᵒᵖ) (carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ)

/-- The set of generators of a step. -/
abbrev Generators.carrier (G : Generators A) : Type v :=
  G.1

/-- The degree of a generator. -/
abbrev Generators.deg (G : Generators A) : G.carrier → ℤ :=
  G.2.1

/-- The elements of the free module that the map to the step before sends to zero. -/
abbrev Generators.kernel (G : Generators A) :
    Submodule (A ⊗[ℤ] Aᵐᵒᵖ) (G.carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) :=
  G.2.2

/-- The elements of degree `i` of the free module on graded generators: a generator `s` times
an element of degree `j` of `A ⊗ Aᵐᵒᵖ` has degree `j + deg s`. -/
def freeDegree (G : Generators A) (i : ℤ) : AddSubgroup (G.carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) :=
  AddSubgroup.closure {z | ∃ s j, j + G.deg s = i ∧ ∃ e ∈ envelopingDegree 𝒜 j,
    Finsupp.single s e = z}

variable {R : Type u} [Ring R] [Module R A] {σR : Type*} [SetLike σR R] (𝓡 : ℤ → σR)

/-- The relations between the scalars and the generators: `r s - (-1)^{|r| |s|} s r`, for a
homogeneous scalar `r` and a generator `s`, and their multiples. -/
def scalarRelations (G : Generators A) :
    Submodule (A ⊗[ℤ] Aᵐᵒᵖ) (G.carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) :=
  Submodule.span (A ⊗[ℤ] Aᵐᵒᵖ) {z | ∃ (s : G.carrier) (i : ℤ), ∃ r ∈ 𝓡 i,
    Finsupp.single s ((r • (1 : A)) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ) -
      Int.negOnePow (i * G.deg s) • (1 : A) ⊗ₜ[ℤ] MulOpposite.op (r • (1 : A))) = z}

/-- The next step: one generator for each homogeneous element of the kernel, sent to it. -/
def Generators.next (G : Generators A) : Generators A :=
  ⟨Σ i : ℤ, {x : G.carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ // x ∈ freeDegree 𝒜 G i ∧ x ∈ G.kernel}, Sigma.fst,
    (scalarRelations 𝓡 G).comap (Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) fun s => s.2.1)⟩

/-- The generators of the canonical resolution of the bimodule `A`: the homogeneous elements of `A`
in step zero, and in step `p + 1` those of the kernel in step `p`. -/
def generators : ℕ → Generators A
  | 0 =>
    ⟨Σ i : ℤ, 𝒜 i, Sigma.fst,
      letI : Module (A ⊗[ℤ] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
      LinearMap.ker
        (Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) fun s : Σ i : ℤ, 𝒜 i => (s.2 : A))⟩
  | p + 1 => (generators p).next 𝒜 𝓡

end Resolution

section Complex

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] {σR σA σM : Type*} [SetLike σR R] [SetLike σA A]
  [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M] (𝓡 : ℤ → σR) (𝒜 : ℤ → σA)
  [DirectSum.Decomposition 𝒜] (ℳ : ℤ → σM)

/-- The Koszul sign of carrying a map of degree `q` past the left factor:
`a ⊗ b ↦ (-1)^{q |a|} a ⊗ b`. -/
def leftSign (q : ℤ) : A ⊗[ℤ] Aᵐᵒᵖ →ₗ[ℤ] A ⊗[ℤ] Aᵐᵒᵖ :=
  _root_.TensorProduct.map (GradedHochschildHomology.evenPart 𝒜 +
    Int.negOnePow q • GradedHochschildHomology.oddPart 𝒜).toIntLinearMap LinearMap.id

omit [DirectSum.Decomposition 𝒜] in
/-- The cochains of degree `p` and internal degree `q`: the maps from step `p` of the resolution to
`M` that lower the degree by `q`, given by their values on the generators. -/
def cochains (p : ℕ) (q : ℤ) : AddSubgroup ((generators 𝒜 𝓡 p).carrier → M) where
  carrier := {φ | ∀ s, φ s ∈ ℳ ((generators 𝒜 𝓡 p).deg s - q)}
  zero_mem' _ := zero_mem _
  add_mem' hφ hψ s := add_mem (hφ s) (hψ s)
  neg_mem' hφ s := neg_mem (hφ s)

/-- The map from the free module on graded generators to `M` that lowers the degree by `q` and has
the values `φ` at the generators: `a s b ↦ (-1)^{q |a|} a φ(s) b`. -/
def extend (q : ℤ) {G : Generators A} (φ : G.carrier → M) :
    (G.carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) →+ M :=
  letI : Module (A ⊗[ℤ] Aᵐᵒᵖ) M := TensorProduct.Algebra.module
  (Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) φ).toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom (leftSign 𝒜 q).toAddMonoidHom)

/-- The coboundary on internal degree `q`: composition with the map of the resolution, which sends a
generator of step `p + 1` to the element of the free module of step `p` that it is. -/
def coboundaryHom (p : ℕ) (q : ℤ) :
    ((generators 𝒜 𝓡 p).carrier → M) →+ ((generators 𝒜 𝓡 (p + 1)).carrier → M) where
  toFun φ s := extend 𝒜 q φ s.2.1
  map_zero' := by
    funext s
    simp [extend]
  map_add' φ ψ := by
    funext s
    simp [extend, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]

/-- The cocycles of degree `p` and internal degree `q`. -/
def cocycles (p : ℕ) (q : ℤ) : AddSubgroup ((generators 𝒜 𝓡 p).carrier → M) :=
  cochains 𝓡 𝒜 ℳ p q ⊓ (coboundaryHom 𝓡 𝒜 p q).ker

/-- The coboundaries of degree `p` and internal degree `q`: none in degree zero, and in degree
`p + 1` the images of the cochains of degree `p`. -/
def coboundaries : (p : ℕ) → ℤ → AddSubgroup ((generators 𝒜 𝓡 p).carrier → M)
  | 0, _ => ⊥
  | p + 1, q => (cochains 𝓡 𝒜 ℳ p q).map (coboundaryHom 𝓡 𝒜 p q)

end Complex

end GradedHochschildCohomology

section Cohomology

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] {σR σA σM : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A]
  [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M]

open GradedHochschildHomology in
/-- The Hochschild cohomology group `HH^{p,q}(A; M)` of a graded algebra `A` over a
graded-commutative ring `R`, flat as a module over `R`, with coefficients in a graded bimodule `M`
over `A`: the group `Ext` from `A` to `M` over the enveloping algebra `A ⊗ Aᵐᵒᵖ`, the graded tensor
product, in cohomological degree `p` and internal degree `q`.

The gradings and the hypotheses are those of `Algebra.GradedHochschildHomology`: any degree may
occur, and the scalars commute with each other, with `A` and with `M` up to the Koszul sign.  The
bimodule `A` has the canonical resolution by free objects among these graded bimodules in which step
zero is free on the homogeneous elements of `A` and step `p + 1` on those of the kernel in step `p`.
A cochain of degree `p` and internal degree `q` is a map `f` from step `p` to `M` with
`f(a x b) = (-1)^{q |a|} a f(x) b` that sends the elements of degree `i` into `ℳ (i - q)`, and the
group is that of the cocycles modulo the coboundaries.  For `M = A` it is written `HH^{p,q}(A)`.

Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.182.
See more: Ginzburg, Lectures on Noncommutative Geometry, arXiv:math/0506603
Convention: the cohomology half of the definition; commutative is meant with the Koszul sign; internal degree `q` means that maps lower the degree by `q`; flatness is stated by equations; `Ext` is computed with the canonical resolution by free graded bimodules, the choice of which does not matter. -/
def GradedHochschildCohomology (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜]
    [SetLike.GradedSMul 𝓡 𝒜] [IsScalarTower R A A] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ]
    [SMulCommClass A Aᵐᵒᵖ M] [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
    (_hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
    (_hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (_hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (_hflat : IsFlatByEquations R A) (p : ℕ) (q : ℤ) : AddCommGrpCat.{v} :=
  AddCommGrpCat.of (GradedHochschildCohomology.cocycles 𝓡 𝒜 ℳ p q ⧸
    (GradedHochschildCohomology.coboundaries 𝓡 𝒜 ℳ p q).addSubgroupOf
      (GradedHochschildCohomology.cocycles 𝓡 𝒜 ℳ p q))

namespace GradedHochschildCohomology

open GradedHochschildHomology in
/-- The class in `HH^{p,q}(A; M)` of a cocycle of degree `p` and internal degree `q`. -/
def mk (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜]
    [SetLike.GradedSMul 𝓡 𝒜] [IsScalarTower R A A] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ]
    [SMulCommClass A Aᵐᵒᵖ M] [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (hflat : IsFlatByEquations R A) (p : ℕ) (q : ℤ) :
    cocycles 𝓡 𝒜 ℳ p q →+ GradedHochschildCohomology 𝓡 𝒜 ℳ hR hA hM hflat p q :=
  QuotientAddGroup.mk' _

end GradedHochschildCohomology

end Cohomology

end Algebra
