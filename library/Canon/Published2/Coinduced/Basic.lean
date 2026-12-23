import Canon.Lemmas.Links2.SimplicialGroup.Basic

/-!
# Coinduced simplicial sets

Let `φ : H → G` be a homomorphism of simplicial groups, for instance the inclusion of a subgroup. A
simplicial set `Y` with an action of `H` has a coinduced simplicial set `map_H(G, Y)`, on which `G`
acts.

## Main definition

* `Published2.Coinduced.coinduced φ Y`: the simplicial set `map_H(G, Y)`, with its action of `G`.
-/

open CategoryTheory MonoidalCategory Simplicial HigherCat Published2.SimplicialGroup

universe u

namespace Published2.Coinduced

variable {H G : SSet.{u}} [GrpObj H] [GrpObj G]

/-- The coinduced simplicial set `map_H(G, Y)` of a simplicial set `Y` with an action of `H`: the
maps `f : G → Y` with `f (g h⁻¹) = h f(g)`, as a simplicial subset of the simplicial set of all maps
from `G` to `Y`. The group `G` acts on it by `(γ f)(g) = f(γ⁻¹ g)`.

See more: greenlees-may-equivariant-handbook p.6
See more: standard textbooks
Convention: simplicial sets instead of spaces; `H → G` may be any homomorphism, and for a subgroup it is the inclusion. -/
def coinduced (φ : H ⟶ G) [IsMonHom φ] (Y : SSet.{u}) [ModObj H Y] :
    ((ihom G).obj Y).Subcomplex where
  obj n := {f | ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (g : G.obj c) (h : H.obj c),
    f.app c b (mulApp G g (φ.app c (invApp H h))) = smulApp H Y h (f.app c b g)}
  map θ _ hf c b := hf c (θ ≫ b)

/-- The action `(γ f)(g) = f(γ⁻¹ g)` of `G` on the coinduced simplicial set. -/
instance (φ : H ⟶ G) [IsMonHom φ] (Y : SSet.{u}) [ModObj H Y] :
    ModObj G (coinduced φ Y).toSSet where
  smul :=
    { app := fun n => ↾fun x =>
        ⟨{ app := fun c b => ↾fun g => x.2.1.app c b (mulApp G (invApp G (G.map b x.1)) g)
           naturality := fun {c d} θ b => by
            ext g
            refine Eq.trans ?_ (ihom_app_map x.2.1 b θ (mulApp G (invApp G (G.map b x.1)) g))
            rw [map_mulApp, map_invApp, ← Functor.map_comp_apply]
            rfl },
          fun c b g h => (congrArg (x.2.1.app c b) (mulApp_assoc G _ _ _).symm).trans
            (x.2.2 c b _ h)⟩
      naturality := fun n m θ => by
        ext x
        refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
        ext g
        change x.2.1.app c (θ ≫ b) (mulApp G (invApp G (G.map b (G.map θ x.1))) g) =
          x.2.1.app c (θ ≫ b) (mulApp G (invApp G (G.map (θ ≫ b) x.1)) g)
        rw [Functor.map_comp_apply] }
  one_smul := by
    ext n x
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext g
    change x.2.1.app c b (mulApp G (invApp G (G.map b (oneApp G n))) g) = x.2.1.app c b g
    rw [map_oneApp, invApp_oneApp, oneApp_mulApp]
  mul_smul := by
    ext n x
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext g
    change x.2.1.app c b (mulApp G (invApp G (G.map b (mulApp G x.1.1 x.1.2))) g) =
      x.2.1.app c b (mulApp G (invApp G (G.map b x.1.2)) (mulApp G (invApp G (G.map b x.1.1)) g))
    rw [map_mulApp, invApp_mulApp_rev, mulApp_assoc]

end Published2.Coinduced
