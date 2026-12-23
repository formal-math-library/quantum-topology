import Canon.AlgebraicTopology.KTheory.Equivariant.Bundle
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Algebra.MonoidAlgebra.Module

open CategoryTheory
open scoped InnerProductSpace Manifold ContDiff

noncomputable section

/-- A representation of `G`: a finite-dimensional real inner product space `V` with a continuous
homomorphism `ρ : G → O(V)`, given as a representation `G → GL(V)` whose values preserve the inner
product and whose orbit maps `g ↦ ρ g v` are continuous.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered, p. 10.
See more: Schwede, Global homotopy theory, §1.1, unnumbered, p. 3.
Catalogue: ht-def-representation-of-a-compact-lie-group. -/
structure OrthogonalRepresentation (G : Type*) [Group G] [TopologicalSpace G] (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] where
  /-- The underlying linear representation `G → GL(V)`. -/
  toRepresentation : Representation ℝ G V
  /-- Every `ρ g` preserves the inner product, so `ρ` takes values in `O(V)`. -/
  inner_map (g : G) (v w : V) : ⟪toRepresentation g v, toRepresentation g w⟫_ℝ = ⟪v, w⟫_ℝ
  /-- `ρ : G → O(V)` is continuous: every orbit map `g ↦ ρ g v` is continuous. -/
  continuous_apply (v : V) : Continuous fun g => toRepresentation g v

namespace OrthogonalRepresentation

variable {G : Type*} [Group G] [TopologicalSpace G]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- `dim hom_G(U, V)`: the real dimension of the space of `G`-equivariant linear maps `U → V`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Definition 2.3, p. 10.
Catalogue: ht-def-partial-order-on-g-representations. -/
def finrankHom (σ : OrthogonalRepresentation G U) (ρ : OrthogonalRepresentation G V) : ℕ :=
  Module.finrank ℝ (σ.toRepresentation.IntertwiningMap ρ.toRepresentation)

/-- HHR's order `V₁ < V₂` on representations: `V₁` is non-zero and, for every irreducible
representation `U`, `dim hom_G(U, V₁) < dim hom_G(U, V₂) - 1` (written `+ 1 <` in `ℕ`).
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Definition 2.3, p. 10.
Catalogue: ht-def-partial-order-on-g-representations. -/
def Precedes (ρ₁ : OrthogonalRepresentation G V) (ρ₂ : OrthogonalRepresentation G W) : Prop :=
  Nontrivial V ∧ ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (σ : OrthogonalRepresentation G U), σ.toRepresentation.IsIrreducible →
      finrankHom σ ρ₁ + 1 < finrankHom σ ρ₂

end OrthogonalRepresentation

section Adjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [Group G]

/-- The linear representation `g ↦ d(c g)_e` of `G` on `T_e N` obtained by differentiating at the
identity an action `c` of `G` on a manifold group `N` by automorphisms differentiable at `e`; the
chain rule makes it multiplicative. `Ad(N; G)` is the case of conjugation on a normal subgroup.
See more: Greenlees–May, Equivariant stable homotopy theory (Handbook), p. 23, prose.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §7, unnumbered, p. 98.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 290, prose.
Catalogue: ht-def-adjoint-representation-ad-n-g-of-a-normal-subgroup. -/
def MulAut.tangentRepresentation {N : Type*} [Group N] [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I 1 N] (c : G →* MulAut N) (hc : ∀ g, MDifferentiableAt I I (c g) 1) :
    Representation ℝ G (TangentSpace I (1 : N)) where
  toFun g :=
    (show TangentSpace I (1 : N) →L[ℝ] TangentSpace I (1 : N) from mfderiv I I (c g) 1).toLinearMap
  map_one' := LinearMap.ext fun v => by
    have key : ∀ f : N → N, f = id → ∀ w : TangentSpace I (1 : N),
        (show TangentSpace I (1 : N) →L[ℝ] TangentSpace I (1 : N) from mfderiv I I f 1) w = w := by
      rintro f rfl w
      rw [mfderiv_id]
      rfl
    exact key _ (by rw [map_one c, MulAut.coe_one]) v
  map_mul' g h := LinearMap.ext fun v => by
    have key : ∀ f : N → N, f = ⇑(c g) ∘ ⇑(c h) → ∀ w : TangentSpace I (1 : N),
        (show TangentSpace I (1 : N) →L[ℝ] TangentSpace I (1 : N) from mfderiv I I f 1) w =
          (show TangentSpace I (1 : N) →L[ℝ] TangentSpace I (1 : N) from mfderiv I I (c g) 1)
            ((show TangentSpace I (1 : N) →L[ℝ] TangentSpace I (1 : N) from
              mfderiv I I (c h) 1) w) := by
      rintro f rfl w
      exact mfderiv_comp_apply_of_eq (x := (1 : N)) (hg := hc g) (hf := hc h)
        (hy := map_one (c h)) (v := w)
    exact key _ (by rw [map_mul, MulAut.coe_mul]) v

/-- The adjoint representation `Ad(N; G)` of a normal subgroup `N` of `G` that is a Lie group
for its subspace topology: `G` acts on `T_e N` by `g ↦ d(n ↦ g n g⁻¹)_e`, the derivative at the
identity of the conjugation action of `G` on `N` (each conjugation assumed differentiable at `e`).
See more: Greenlees–May, Equivariant stable homotopy theory (Handbook), p. 23, prose.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §7, unnumbered, p. 98.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 290, prose.
Catalogue: ht-def-adjoint-representation-ad-n-g-of-a-normal-subgroup. -/
def Subgroup.adjointRepresentation [TopologicalSpace G] (N : Subgroup G) [N.Normal]
    [ChartedSpace H N] [LieGroup I ∞ N]
    (hN : ∀ g : G, MDifferentiableAt I I (MulAut.conjNormal g : N → N) 1) :
    Representation ℝ G (TangentSpace I (1 : N)) :=
  MulAut.tangentRepresentation I MulAut.conjNormal hN

end Adjoint

section Regular

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- The complex left regular representation `ℂ[G]` of a finite discrete group, as an object of
`Rep_G` (continuous, since `G` is discrete).
See more: Greenlees–May, Equivariant stable homotopy theory (Handbook), §8.1, unnumbered, p. 40.
Catalogue: ht-con-regular-representation-element-cg-in-r-g. -/
def ContinuousFDRep.leftRegular : ContinuousFDRep G :=
  haveI : Module.Finite ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv ℂ).symm
  ⟨FDRep.of (Representation.leftRegular ℂ G), fun _ _ => continuous_of_discreteTopology⟩

/-- `ρ_G = [ℂG] ∈ R(G)`: the class of the complex regular representation of a finite group.
See more: Greenlees–May, Equivariant stable homotopy theory (Handbook), §8.1, unnumbered, p. 40.
Catalogue: ht-con-regular-representation-element-cg-in-r-g. -/
def RepresentationRing.regular : RepresentationRing G :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (ContinuousFDRep.leftRegular G))

/-- The ideal `(ℂG) ⊆ R(G)` generated by the regular representation.
See more: Greenlees–May, Equivariant stable homotopy theory (Handbook), §8.1, unnumbered, p. 40.
Catalogue: ht-con-regular-representation-element-cg-in-r-g. -/
def RepresentationRing.regularIdeal : Ideal (RepresentationRing G) :=
  Ideal.span {RepresentationRing.regular G}

end Regular
