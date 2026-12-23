import Canon.Lemmas.Published5.StringNet.InsertionLegs

/-!
# Composition of a coloured graph on a surface with graphs on annuli

The annular string nets act on the string nets of a surface with parametrised boundary circles: an
annulus is glued to each boundary circle of the surface, and the legs of the graph on the surface
are joined with the upper legs of the graphs on the annuli.

## Main definitions

* `Published5.StringNet.collarInsertion`: the graph composed of a graph on a surface and graphs on
  annuli.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet
open scoped Manifold

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] {c : Collars σ A} {V W : A → CircleValue C}

/-- The graph `fΓ` of (7.1), for a graph `Γ` on a surface `Σ` with the boundary value `V` and graphs
`F a` from `V a` to `W a` on the annulus, one for each boundary circle `a` of `Σ`: the annuli are
glued to `Σ` along the boundary circles, where the legs of `Γ` run on into the annuli as the upper
legs of the graphs `F a`. The glued surface is identified with `Σ` by pushing `Γ` into `Σ` along the
collars, which makes room for the annuli.

See more: kirillov-string-net-turaev-viro p.20
Convention: the morphism `f` is given by graphs on the annuli along the boundary circles that represent it. -/
noncomputable def collarInsertion (Γ : GraphWithLegs σ c.interior (c.value V))
    (F : ∀ a, AnnulusGraph (V a) (W a)) : GraphWithLegs σ c.interior (c.value W) where
  toColouredGraph := (c.meetAtLegs Γ F).join
  agree := c.join_agree Γ F

end Published5.StringNet
