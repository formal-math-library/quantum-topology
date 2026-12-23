import Canon.RepresentationTheory.Smooth.ParabolicLevi.Basic
import Canon.LinearAlgebra.RootSystem.ElementaryConjugation
import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Schubert
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.BilinearForm.Properties

noncomputable section

open Set

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

section Real

variable [Finite ι] [Module ℝ M] [Module ℝ N] (P : RootPairing ι ℝ M N)

/-- The walls in `a_M` (`M ⊇ A` the Levi with roots `L`, `a_M = rootVanishingSubspace L ⊆ a`):
the hyperplanes `a_M ∩ ker α` of `rootArrangement L`, as subspaces of `a`; they are cut out by
the roots `α ∉ Σ_L` with `α|_{a_M} ≠ 0` (for a Levi `L`, the source's roots `α ∉ R_M`).
See more: clay-harmonic-analysis-trace-formula, §12.4, unnumbered.
Catalogue: nt-def-walls-and-chambers-of-a-parabolic-levi-decomposition. -/
def leviWalls (L : Set ι) : Set (Submodule ℝ N) :=
  Submodule.map (P.rootVanishingSubspace L).subtype '' (P.rootArrangement L).hyperplanes

/-- `C` is a chamber in `a_M`: the image in `a` of a chamber of `rootArrangement L`
(`HyperplaneArrangement.IsChamber`, a connected component of `a_M ∖ ⋃ walls`), `a` with its
canonical topology; for `L = ∅` (`M = A`) these are the Weyl chambers.
See more: clay-harmonic-analysis-trace-formula, §12.4, unnumbered.
Catalogue: nt-def-walls-and-chambers-of-a-parabolic-levi-decomposition. -/
def IsLeviChamber [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
    [FiniteDimensional ℝ N] (L : Set ι) (C : Set N) : Prop :=
  ∃ D, (P.rootArrangement L).IsChamber D ∧ C = Subtype.val '' D

end Real

section Ordered

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] [Module R M] [Module R N]
  (P : RootPairing ι R M N)

/-- `a^M = span {α^∨ | α ∈ R_M}` (`R_M = leviRootSet Ψ`, `Ψ` the roots of `P = MU`); for `R = ℤ`
the coroot lattice of `M`, `Λ_M = X_*(A) / leviCorootSpan Ψ`.
See more: clay-harmonic-analysis-trace-formula, §12.13, unnumbered, including equation (12.13.1).
See more: clay-harmonic-analysis-trace-formula, §12.4, unnumbered.
Catalogue: nt-not-the-partial-order-p-on-a-m-and-the-canonical-surjection-m,
nt-def-the-element-p-p-for-adjacent-parabolic-subgroups. -/
def leviCorootSpan (Ψ : Set ι) : Submodule R N := Submodule.span R (P.coroot '' P.leviRootSet Ψ)

/-- `π_M : a ↠ a_M = a / a^M`; for `R = ℤ` it is `X_*(A) ↠ Λ_M`.
See more: clay-harmonic-analysis-trace-formula, §12.13, unnumbered, including equation (12.13.1).
Catalogue: nt-not-the-partial-order-p-on-a-m-and-the-canonical-surjection-m. -/
def leviProjection (Ψ : Set ι) : N →ₗ[R] N ⧸ P.leviCorootSpan Ψ := (P.leviCorootSpan Ψ).mkQ

/-- `x ≤_P y` on `a_M`: `y - x` is a nonnegative combination of the `π_M(α^∨)`, `α ∈ R_U`.
See more: clay-harmonic-analysis-trace-formula, §12.13, unnumbered, including equation (12.13.1).
Catalogue: nt-not-the-partial-order-p-on-a-m-and-the-canonical-surjection-m. -/
def ParabolicDominanceLE (Ψ : Set ι) (x y : N ⧸ P.leviCorootSpan Ψ) : Prop :=
  y - x ∈ PointedCone.hull R (P.leviProjection Ψ '' (P.coroot '' P.unipotentRadicalRootSet Ψ))

/-- The images in `Λ_M` (`R = ℤ`) of the coroots `α^∨`, `α ∈ R_U ∩ R_{Ū'}` (`R_{Ū'} = -R_{U'}`),
for `P = MU`, `P' = MU' ∈ P(M)` with roots `Ψ`, `Ψ'`.
See more: clay-harmonic-analysis-trace-formula, §12.4, unnumbered.
Catalogue: nt-def-the-element-p-p-for-adjacent-parabolic-subgroups. -/
def separatingCorootImages (Ψ Ψ' : Set ι) : Set (N ⧸ P.leviCorootSpan Ψ) :=
  P.leviProjection Ψ ''
    (P.coroot '' (P.unipotentRadicalRootSet Ψ ∩ P.negRootSet (P.unipotentRadicalRootSet Ψ')))

open Classical in
/-- `β_{P,P'}`: the member of `separatingCorootImages Ψ Ψ'` of which every member is a positive
integral multiple (`P`, `P'` adjacent); `0` if there is none.
See more: clay-harmonic-analysis-trace-formula, §12.4, unnumbered.
Catalogue: nt-def-the-element-p-p-for-adjacent-parabolic-subgroups. -/
def adjacentParabolicCoroot (Ψ Ψ' : Set ι) : N ⧸ P.leviCorootSpan Ψ :=
  if h : ∃ β ∈ P.separatingCorootImages Ψ Ψ',
      ∀ γ ∈ P.separatingCorootImages Ψ Ψ', ∃ n : ℕ, 0 < n ∧ γ = n • β then h.choose else 0

namespace Base

variable [CharZero R] {P} (b : P.Base)

/-- `µ` is `B`-dominant (`B ↔ b`): `⟨α, µ⟩ ≥ 0` for every root `α` in `Lie N`, i.e. `µ` lies in the
closed Weyl chamber of `B`; `R = ℤ` for `µ ∈ X_*(A)`.
See more: clay-harmonic-analysis-trace-formula, §12.8, unnumbered.
Catalogue: nt-def-dominant-element-relative-to-a-weyl-chamber. -/
def IsChamberDominant (μ : N) : Prop :=
  ∀ i, b.IsPos i → 0 ≤ P.toLinearMap (P.root i) μ

/-- `x ≤_B y`: `y - x` is a nonnegative `R`-combination of the coroots positive for `B ↔ b`; on
`X_*(A)` (`R = ℤ`, integral coefficients, `CoweightDominanceLE`) and on `a` (`R = ℝ`).
See more: clay-harmonic-analysis-trace-formula, §12.10, unnumbered.
Catalogue: nt-not-dominance-order-relative-to-a-chamber. -/
def CorootConeLE (x y : N) : Prop :=
  y - x ∈ PointedCone.hull R (P.coroot '' {i | b.IsPos i})

end Base

end Ordered

namespace Base

variable {P : RootPairing ι ℤ M N} (b : P.Base)

/-- `µ ∈ X_*(A)` is dominant: `⟨α, µ⟩ ≥ 0` for every simple root `α` (`IsDominant` for `b.flip`).
See more: clay-harmonic-analysis-trace-formula, §8.3, prose.
Catalogue: nt-def-dominant-cocharacters-and-the-partial-order-on-x-a. -/
abbrev IsDominantCocharacter (μ : N) : Prop := b.flip.IsDominant μ

/-- `ν ≤ µ` on `X_*(A)`: `µ - ν` is a nonnegative integral combination of the simple (equivalently
positive) coroots; the existing `CoweightDominanceLE`.
See more: clay-harmonic-analysis-trace-formula, §8.3, prose.
See more: clay-harmonic-analysis-trace-formula, §22.1, unnumbered (preceding Lemma 22.2).
See more: zhu-intro-affine-grassmannians, §0.3.5, prose.
Catalogue: nt-def-dominant-cocharacters-and-the-partial-order-on-x-a,
nt-not-dominance-order-on-the-coweight-lattice. -/
abbrev CocharacterLE (ν μ : N) : Prop := b.CoweightDominanceLE ν μ

end Base

end RootPairing

/-- The set-up of §11.1: a basis `v_1, …, v_n` of a Euclidean space `V` with `(v_i, v_j) ≤ 0` for
`i ≠ j`.
See more: clay-harmonic-analysis-trace-formula, §11.1, unnumbered.
Catalogue: nt-con-abstract-set-up-a-euclidean-space-with-a-pairwise-non-positi. -/
structure ObtuseBasis (ι V : Type*) [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The basis `v_1, …, v_n`. -/
  basis : Module.Basis ι ℝ V
  /-- `(v_i, v_j) ≤ 0` for `i ≠ j`. -/
  inner_nonpos : ∀ i j, i ≠ j → inner ℝ (basis i) (basis j) ≤ 0

namespace ObtuseBasis

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (o : ObtuseBasis ι V)

/-- The dual basis `v_1^*, …, v_n^*`: `(v_i^*, v_j) = δ_{ij}`.
See more: clay-harmonic-analysis-trace-formula, §11.1, unnumbered.
Catalogue: nt-con-abstract-set-up-a-euclidean-space-with-a-pairwise-non-positi. -/
def dualBasis : Module.Basis ι ℝ V :=
  LinearMap.BilinForm.dualBasis (innerₗ V)
    ⟨fun x hx => inner_self_eq_zero.mp (hx x), fun y hy => inner_self_eq_zero.mp (hy y)⟩ o.basis

/-- The cone `C` generated by the `v_i^*`.
See more: clay-harmonic-analysis-trace-formula, §11.1, unnumbered.
Catalogue: nt-con-abstract-set-up-a-euclidean-space-with-a-pairwise-non-positi. -/
def coneC : PointedCone ℝ V := PointedCone.hull ℝ (range o.dualBasis)

/-- The cone `D` generated by the `v_i`.
See more: clay-harmonic-analysis-trace-formula, §11.1, unnumbered.
Catalogue: nt-con-abstract-set-up-a-euclidean-space-with-a-pairwise-non-positi. -/
def coneD : PointedCone ℝ V := PointedCone.hull ℝ (range o.basis)

/-- `V_I = span {v_i^* | i ∈ I}`, a Euclidean space with the restricted inner product.
See more: clay-harmonic-analysis-trace-formula, §11.2, unnumbered.
Catalogue: nt-con-the-subspaces-v-i-of-v-their-induced-euclidean-structure-and. -/
def subspace (I : Set ι) : Submodule ℝ V := Submodule.span ℝ (o.dualBasis '' I)

variable [FiniteDimensional ℝ V]

/-- The orthogonal projection `π_I` of `V` onto `V_I`, as a map `V → V`.
See more: clay-harmonic-analysis-trace-formula, §11.2, unnumbered.
Catalogue: nt-con-the-subspaces-v-i-of-v-their-induced-euclidean-structure-and. -/
def proj (I : Set ι) : V →L[ℝ] V := (o.subspace I).starProjection

/-- The cone `C_I ⊆ V_I` generated by the `v_i^*`, `i ∈ I`.
See more: clay-harmonic-analysis-trace-formula, §11.2, unnumbered.
Catalogue: nt-con-the-subspaces-v-i-of-v-their-induced-euclidean-structure-and. -/
def coneCI (I : Set ι) : PointedCone ℝ V := PointedCone.hull ℝ (o.dualBasis '' I)

/-- The cone `D_I ⊆ V_I` generated by the `π_I v_i`, `i ∈ I`.
See more: clay-harmonic-analysis-trace-formula, §11.2, unnumbered.
Catalogue: nt-con-the-subspaces-v-i-of-v-their-induced-euclidean-structure-and. -/
def coneDI (I : Set ι) : PointedCone ℝ V :=
  PointedCone.hull ℝ ((fun i => o.proj I (o.basis i)) '' I)

end ObtuseBasis
