/-
Factorizable Poisson-Lie groups.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Factorizable Poisson-Lie groups

A Manin triple `(𝔤, 𝔤*, 𝔡)` of finite-dimensional Lie bialgebras is integrated by three connected,
simply connected Lie groups `G`, `G*`, `D` and the two homomorphisms of `G` and `G*` into the
double `D` whose differentials are the inclusions of `𝔤` and `𝔤*`.  Multiplying the images in
the two orders gives maps `G × G* → D` and `G* × G → D`, local diffeomorphisms at the neutral
elements.  The Poisson-Lie group `G` is factorizable when both are diffeomorphisms.

## Main definitions

* `PoissonLie.IntegratedManinTriple E E₁ E₂ D G G'`: a Manin triple integrated by `D`, `G` and `G'`.
* `PoissonLie.IntegratedManinTriple.IsFactorizable T`: the group `G` of the triple `T` is
  factorizable.
-/

namespace PoissonLie

open scoped Manifold ContDiff

/-- The differential at the neutral element of a map between groups modelled on the vector spaces
`V` and `W`, as a linear map of these spaces, which are the tangent spaces at those points. -/
noncomputable def differential (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Type*} [One M] [TopologicalSpace M]
    [ChartedSpace V M] {N : Type*} [TopologicalSpace N] [ChartedSpace W N] (f : M → N) :
    V →L[ℝ] W :=
  mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f 1

/-- A **Manin triple of finite-dimensional Lie bialgebras, integrated** to connected, simply
connected Lie groups `D`, `G` and `G'`, the double, the group and its dual.  There are smooth
homomorphisms `incl : G → D` and `incl' : G' → D` with injective differentials at the neutral
elements, and a bilinear form on the Lie algebra of `D` which is symmetric, non-degenerate and
invariant under conjugation by every element of `D`.  The images of the two differentials, two Lie
subalgebras, are isotropic for the form, and the Lie algebra of `D` is their direct sum.

See more: korinman-stated-skein-survey p.28
Convention: a Manin triple is its invariant form and two isotropic subalgebras, which fix the Lie bialgebras and so the Poisson structures of the groups; for a connected `D` invariance under conjugation is the invariance of the form for the bracket; connected is part of simply connected. -/
structure IntegratedManinTriple (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (E₁ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] (E₂ : Type*) [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] (D : Type*) [Group D] [TopologicalSpace D] [ChartedSpace E D]
    [LieGroup 𝓘(ℝ, E) ∞ D] [SimplyConnectedSpace D] (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace E₁ G] [LieGroup 𝓘(ℝ, E₁) ∞ G] [SimplyConnectedSpace G] (G' : Type*) [Group G']
    [TopologicalSpace G'] [ChartedSpace E₂ G'] [LieGroup 𝓘(ℝ, E₂) ∞ G']
    [SimplyConnectedSpace G'] where
  /-- The homomorphism of the group into the double. -/
  incl : G →* D
  /-- The homomorphism of the dual group into the double. -/
  incl' : G' →* D
  /-- The homomorphism of the group is smooth. -/
  contMDiff_incl : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E) ∞ incl
  /-- The homomorphism of the dual group is smooth. -/
  contMDiff_incl' : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E) ∞ incl'
  /-- The differential of the homomorphism of the group is injective. -/
  injective_differential : Function.Injective (differential E₁ E incl)
  /-- The differential of the homomorphism of the dual group is injective. -/
  injective_differential' : Function.Injective (differential E₂ E incl')
  /-- The form on the tangent space `E` of the double at its neutral element. -/
  form : LinearMap.BilinForm ℝ E
  /-- The form is symmetric. -/
  isSymm_form : form.IsSymm
  /-- The form is non-degenerate. -/
  nondegenerate_form : form.Nondegenerate
  /-- The form is invariant under conjugation. -/
  form_conj (g : D) (x y : E) :
    form (differential E E (fun h : D => g * h * g⁻¹) x)
      (differential E E (fun h : D => g * h * g⁻¹) y) = form x y
  /-- The Lie algebra of the group is isotropic. -/
  isotropic (x y : E₁) : form (differential E₁ E incl x) (differential E₁ E incl y) = 0
  /-- The Lie algebra of the dual group is isotropic. -/
  isotropic' (x y : E₂) : form (differential E₂ E incl' x) (differential E₂ E incl' y) = 0
  /-- The Lie algebra of the double is the direct sum of the other two. -/
  bijective_coprod :
    Function.Bijective ((differential E₁ E incl).coprod (differential E₂ E incl'))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {D : Type*} [Group D] [TopologicalSpace D] [ChartedSpace E D] [LieGroup 𝓘(ℝ, E) ∞ D]
  [SimplyConnectedSpace D] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E₁ G]
  [LieGroup 𝓘(ℝ, E₁) ∞ G] [SimplyConnectedSpace G] {G' : Type*} [Group G'] [TopologicalSpace G']
  [ChartedSpace E₂ G'] [LieGroup 𝓘(ℝ, E₂) ∞ G'] [SimplyConnectedSpace G']

/-- The Poisson-Lie group `G` of an integrated Manin triple is **factorizable** when the map
`G × G' → D`, `(x, y) ↦ incl x * incl' y`, and the map `G' × G → D`,
`(y, x) ↦ incl' y * incl x`, are diffeomorphisms of the whole products onto the double.

See more: korinman-stated-skein-survey p.28
See more: korinman-stated-skein-survey p.28 -/
def IntegratedManinTriple.IsFactorizable (T : IntegratedManinTriple E E₁ E₂ D G G') : Prop :=
  (∃ Φ : Diffeomorph (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E) (G × G') D ∞,
      ∀ x y, Φ (x, y) = T.incl x * T.incl' y) ∧
    ∃ Φ : Diffeomorph (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₁)) 𝓘(ℝ, E) (G' × G) D ∞,
      ∀ y x, Φ (y, x) = T.incl' y * T.incl x

end PoissonLie
