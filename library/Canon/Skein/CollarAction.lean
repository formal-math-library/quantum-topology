/-
The action of the skein algebra of a boundary surface on the skein module of a 3-manifold,
along a collar of the end.
-/
import Canon.Lemmas.Skein.CollarPush
import Canon.Skein.Algebra
import Canon.Skein.Module

/-!
# The skein module as a module over the skein algebra of a boundary surface

Let `M` be an oriented 3-manifold with a boundary component parametrised by an oriented surface
`F`, for instance a torus.  The manifold is taken without its boundary, and the parametrised
boundary component with a collar is recorded as an end collar `e : F × ℝ → M`, an orientation-
preserving open embedding of the thickened surface whose heights increase towards the boundary.
A framed link of `F × ℝ` can be placed in the outer part of the collar, after the framed links
of `M` have been pushed off that part along the collar.  This defines an action of the skein
algebra of `F` on the skein module of `M`, under which the skein module is a left module.

## Main definitions

* `Skein.IsCollarOfEnd oF o e`: the map `e : F × ℝ → M` is an end collar.
* `Skein.collarAction h R A`: the module structure along the end collar `e`, where
  `h : Skein.IsCollarOfEnd oF o e`, as a homomorphism of algebras from the skein algebra of `F`
  to the endomorphisms of the skein module of `M`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

/-- The map `e : F × ℝ → M` is an end collar of the oriented manifold `M`, parametrised by the
oriented surface `F`: it is a local diffeomorphism, it is injective, it carries the orientation
of the thickened surface `F × ℝ` (surface first, line upwards) to the orientation of `M`, and
the image of `F × [0, ∞)` is closed in `M`.  So `e` is an open embedding, and the points
`e (x, t)` leave every compact subset of `M` as the height `t` grows: the collar runs to an end
of `M`, where a boundary component parametrised by `F` is missing. -/
def IsCollarOfEnd (oF : Manifold.Orientation I F) (o : Manifold.Orientation I' M)
    (e : F × ℝ → M) : Prop :=
  IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e ∧ Function.Injective e ∧
    (thickenedOrientation oF).Preserves o e ∧ IsClosed (e '' {p | 0 ≤ p.2})

variable {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M} {e : F × ℝ → M}

/-- The **module structure of the Kauffman bracket skein module** of an oriented 3-manifold `M`
**over the skein algebra of a boundary surface** `F`, along an end collar `e : F × ℝ → M`
(`Skein.IsCollarOfEnd`), given as the homomorphism of algebras from the skein algebra of `F` to
the endomorphisms of the skein module of `M` which sends `x` to the action `m ↦ x · m`.  The
class of a framed link `L₁` of the thickened surface `F × ℝ` acts on the class of a framed link
`L₂` of `M` by the class of the framed link `e₁(L₁) ∪ s(L₂)` of `M`.  Here
`e₁ (x, t) = e (x, 1 + exp t)` copies the thickened surface onto the part of the collar above
the height `1` (`Skein.Collar.outer`), and `s` is the shrinking of `M` along the collar
(`Skein.Collar.shrink`): it moves `e (x, t)` to `e (x, σ t)`, where `σ t = t` for `t ≤ 0` and
`σ t = t (1 - exp (-1 / t)) < 1` for `t > 0`, and fixes the points outside the collar.  There is
exactly one such homomorphism (`Skein.Collar.existsUnique_algHom_collar`).  That it is a
homomorphism of algebras says that the skein module of `M` is a left module: the class of the
empty link acts by the identity, and a product, the first factor stacked above the second, acts
by the composite.

See more: frohman-gelca-torus p.2
See more: frohman-gelca-torus p.3
See more: frohman-gelca-torus p.2
See more: frohman-gelca-torus p.3
Convention: the manifold is taken without its boundary, and the parametrised boundary component with a collar is an end collar e : F × ℝ → M, heights increasing towards the boundary; h is the shrinking along e; the module structure is the algebra homomorphism into the endomorphisms; any surface, ring, unit A.
-/
def collarAction [T2Space M] [T2Space F] (h : IsCollarOfEnd oF o e) (R : Type*) [CommRing R]
    (A : Rˣ) :
    SkeinAlgebra oF R A →ₐ[R] Module.End R (SkeinModule o R A) :=
  Classical.choose
    (p := fun φ : SkeinAlgebra oF R A →ₐ[R] Module.End R (SkeinModule o R A) =>
      ∀ (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ L : FramedLink I' M),
        (L : Set M) = Collar.outer e '' (L₁ : Set (F × ℝ)) ∪ Collar.shrink e '' (L₂ : Set M) →
          φ (SkeinModule.mk (thickenedOrientation oF) R A L₁) (SkeinModule.mk o R A L₂) =
            SkeinModule.mk o R A L)
    (Collar.existsUnique_algHom_collar R A h.1 h.2.1 h.2.2.1 h.2.2.2).exists

end Skein
