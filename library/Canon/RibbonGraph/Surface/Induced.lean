/-
The functor between skein categories that an embedding of oriented surfaces induces, after
Cooke, Excision of skein categories and factorisation homology, Remark 1.6.
-/
import Canon.RibbonGraph.Skein
import Canon.Lemmas.RibbonGraph.Surface.Empty

/-!
# The functor of skein categories induced by an embedding of surfaces

An orientation-preserving embedding `p` of an oriented surface `Σ` into an oriented surface `Π`
induces a linear functor from the skein category of `Σ` to the skein category of `Π`: it moves
the framed points of an object by `p` and its differential, and the ribbon diagrams by
`p × id`.

The image of a diagram is described by its figure, the datum that isotopies compare: a diagram
over `Π` is an image of a diagram over `Σ` when its figure is the image of the figure of the
latter under `p × id`.

## Main definitions

* `RibbonGraphB.surfaceMapDeriv`: the differential of `f × id` on the tangent vectors of
  `M × ℝ`.
* `RibbonGraphB.SurfaceFigure.image`: the image of a figure under `f × id`.
* `RibbonGraphB.SkeinCat.IsInduced`: a functor of skein categories has the values that the
  embedding prescribes on the objects and on the diagrams, and is linear.
* `RibbonGraphB.SkeinCat.induced`: the functor of skein categories induced by an embedding of
  surfaces.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ℝ × ℝ) M] {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

/-- The differential of the map `f × id` of `M × ℝ` to `N × ℝ` at a point over `p`, for a map
`f` of surfaces, applied to the tangent vector `v = (ξ₁, ξ₂, τ)` of `M × ℝ`: the vector
`(df (ξ₁, ξ₂), τ)`, where the tangent vectors of the surfaces are read in the charts at `p` and
at `f p` and the component `τ` along the line is kept. -/
def surfaceMapDeriv (f : M → N) (p : M) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p (v.1, v.2.1) : ℝ × ℝ).1,
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p (v.1, v.2.1) : ℝ × ℝ).2, v.2.2)

/-- The image of a figure in `M × ℝ` under `f × id`, for a map `f` of surfaces: a point `(p, t)`
becomes `(f p, t)`, its tangent vector and its framing vector are moved by the differential of
`f × id`, its colour is kept, and a square is composed with `f × id`, with its colour kept. -/
def SurfaceFigure.image (f : M → N) (T : SurfaceFigure M C) : SurfaceFigure N C :=
  ((fun z => ((f z.1.1, z.1.2), surfaceMapDeriv f z.1.1 z.2.1, surfaceMapDeriv f z.1.1 z.2.2.1,
      z.2.2.2)) '' T.1,
    (fun w => (fun q => (f (w.1 q).1, (w.1 q).2), w.2)) '' T.2)

namespace SkeinCat

variable [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  (k : Type w) [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N]

/-- The functor `F` from the skein category of the surface `U` to the skein category of the
surface `V` has the values that the map `f` of surfaces prescribes, where `f` sends `U` into
`V`, is injective on `U` and has differentials of positive determinant there:

* `F` is additive and commutes with multiples;
* `F` sends a boundary, a finite set of framed, coloured and directed points of `U`, to its
  image `RibbonGraphB.SurfaceBoundary.map`: each point is moved by `f`, its framing is carried
  by the differential of `f`, and its colour and its direction are kept;
* `F` sends the morphism of a ribbon diagram `T` over `U` to the morphism of an image of `T`
  under `f × id`: a diagram over `V`, between the images of the bottom and of the top of `T`,
  whose figure is the image of the figure of `T`. The two morphisms lie between equal objects
  and are compared as such. -/
def IsInduced (f : M → N) {U : Opens M} {V : Opens N} (hV : ∀ p ∈ U, f p ∈ V)
    (hinj : InjOn f U)
    (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (F : SkeinCat k θ U ⥤ SkeinCat k θ V) : Prop :=
  (∀ {A B : SkeinCat k θ U} (g h : A ⟶ B), F.map (g + h) = F.map g + F.map h) ∧
    (∀ {A B : SkeinCat k θ U} (a : k) (g : A ⟶ B), F.map (a • g) = a • F.map g) ∧
    (∀ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, F.obj (obj k θ X) =
      obj k θ (X.map f V hV hinj fun p hp => injective_of_det_pos (hdet p hp))) ∧
    ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
      ∃ T' : SurfaceDiagram V (X.map f V hV hinj fun p hp => injective_of_det_pos (hdet p hp))
          (Y.map f V hV hinj fun p hp => injective_of_det_pos (hdet p hp)),
        T'.figure = T.figure.image f ∧ HEq (F.map (homMk k θ T)) (homMk k θ T')

open Classical in
/-- The functor from the skein category of the surface `U` to the skein category of the surface
`V` induced by an orientation-preserving embedding `f` that sends `U` into `V`.

It is the functor that is additive and commutes with multiples, and is given as follows. On
objects it sends a boundary, a finite set of framed, coloured and directed points of `U`, to
its image `RibbonGraphB.SurfaceBoundary.map`: each point is moved by `f`, its framing is carried
by the differential of `f`, and its colour and its direction are kept. On morphisms it sends
the morphism of a ribbon diagram `T` over `U` to the morphism of the image of `T` under
`f × id`, a diagram over `V` whose figure is the image of the figure of `T`, so that a linear
combination of diagrams goes to the linear combination of their images with the same
coefficients. For a smooth, injective map `f` into a Hausdorff surface whose differentials have
positive determinant there is exactly one such functor
(`RibbonGraphB.SkeinCat.existsUnique_isInduced`): the images satisfy the four relations of the
skein category of `V`, and the diagrams generate the morphisms.

See more: cooke-excision-skein-categories p.5
See more: cooke-excision-skein-categories p.5
Convention: the source's `p : Σ → Π` is the case `M = U = Σ`, `f = p`: there `f` is smooth, injective, of positive Jacobian determinant on `M`, and for such `f` (`N` Hausdorff) exactly one functor has these values (theorem `existsUnique_isInduced`), so nothing is chosen; for other `f` the value may be constant. -/
def induced (f : M → N) {U : Opens M} {V : Opens N} (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    SkeinCat k θ U ⥤ SkeinCat k θ V :=
  if h : ∃! F : SkeinCat k θ U ⥤ SkeinCat k θ V, IsInduced k θ f hV hinj hdet F then
    h.exists.choose
  else (Functor.const (SkeinCat k θ U)).obj (obj k θ (SurfaceBoundary.empty V C))

end SkeinCat

end RibbonGraphB
