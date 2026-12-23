/-
Local defining functions of a subset of a manifold, and critical points of a function restricted
to a subset of a normed space.
-/
import Canon.Geometry.Manifold.RegularValueOn
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local defining functions

A hypersurface, and more generally an embedded submanifold `S` of a manifold `M`, is described near
each of its points by an equation: on an open set `U` it is the zero set of a smooth function whose
differential is surjective along `S`.  Such a function is a local defining function of `S`.

## Main definitions

* `Published3.LocalDefiningFunction I F S`: the local defining functions of the subset `S` of the
  manifold `M` with values in the vector space `F`; hypersurfaces have `F = ℝ`.
* `Published3.LocalDefiningFunction.map`: a diffeomorphism carries a local defining function of `S`
  to one of the image of `S`.
* `Published3.IsCriticalPointOn f S x`: the point `x` is a critical point of the restriction of `f`
  to `S`, for instance of the height on a surface in space.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A **local defining function** of a subset `S` of the smooth manifold `M`: a smooth function,
with values in the finite-dimensional vector space `F`, on an open subset `U` of `M`, such that the
points of `S` in `U` are exactly the zeros of the function in `U`, and `0` is a regular value of it:
its differential is surjective at each of these zeros.  For `F = ℝ` this says that the differential
vanishes at no point of `S` in `U`, and `S` is a hypersurface there.  When `U` contains `S`, the
function defines the whole of `S`.

See more: standard textbooks
Convention: the level that is cut out is the level of the value `0`, which a translation of `F` achieves; the function is recorded as a map on all of `M`, whose values outside `U` have no meaning. -/
structure LocalDefiningFunction [IsManifold I ∞ M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ F] (S : Set M) where
  /-- The open set on which the function defines `S`. -/
  domain : Set M
  /-- The domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The function. -/
  toFun : M → F
  /-- The function is smooth on its domain. -/
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, F) ∞ toFun domain
  /-- In the domain, `S` is the zero set of the function. -/
  mem_iff : ∀ x ∈ domain, x ∈ S ↔ toFun x = 0
  /-- Zero is a regular value of the function. -/
  isRegularValueOn : Manifold.IsRegularValueOn I 𝓘(ℝ, F) toFun 0 domain

namespace LocalDefiningFunction

variable {I F} [IsManifold I ∞ M] [BoundarylessManifold I M] [FiniteDimensional ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] {S : Set M}

/-- A diffeomorphism `φ : M → N` carries a local defining function `f` of a subset `S` of `M`, with
domain `U`, to the local defining function `f ∘ φ⁻¹` of the image `φ(S)`, with domain `φ(U)`.

See more: standard textbooks -/
noncomputable def map (f : LocalDefiningFunction I F S) (φ : M ≃ₘ⟮I, J⟯ N) :
    LocalDefiningFunction J F (φ '' S) where
  domain := φ '' f.domain
  isOpen_domain := φ.toHomeomorph.isOpenMap _ f.isOpen_domain
  toFun := f.toFun ∘ φ.symm
  contMDiffOn := f.contMDiffOn.comp φ.symm.contMDiff.contMDiffOn
    (φ.image_eq_preimage_symm f.domain).subset
  mem_iff y hy := by
    rw [φ.image_eq_preimage_symm] at hy ⊢
    exact f.mem_iff _ hy
  isRegularValueOn y hy h0 := by
    rw [φ.image_eq_preimage_symm] at hy
    obtain ⟨hf, hsurj⟩ := f.isRegularValueOn (φ.symm y) hy h0
    have hφ : MDifferentiableAt J I φ.symm y := φ.symm.mdifferentiable (by simp) y
    refine ⟨hf.comp y hφ, ?_⟩
    rw [mfderiv_comp y hf hφ]
    exact hsurj.comp (φ.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective

end LocalDefiningFunction

/-- The point `x` is a **critical point of the restriction of the real function `f` to `S`**, a
subset of the normed space `E`: it is a point of `S`, and the derivative of `f` at `x` vanishes on
every tangent vector of `S` at `x`.  For the height on a smooth surface in space this says that the
tangent plane of the surface at `x` is horizontal.

See more: standard textbooks
Convention: `f` is a function on the ambient space, differentiable at `x`; `S` may be any subset, and its tangent vectors at `x` are those of the tangent cone `tangentConeAt ℝ S x`, which for an embedded submanifold is the tangent space. -/
def IsCriticalPointOn (f : E → ℝ) (S : Set E) (x : E) : Prop :=
  x ∈ S ∧ DifferentiableAt ℝ f x ∧ ∀ v ∈ tangentConeAt ℝ S x, fderiv ℝ f x v = 0

end Published3
