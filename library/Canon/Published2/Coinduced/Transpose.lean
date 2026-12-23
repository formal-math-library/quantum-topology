import Canon.Published2.Coinduced.Basic

/-!
# Coinduction is right adjoint to restriction

For a homomorphism `φ : H → G` of simplicial groups, the `H`-equivariant maps `X → Y` from a
simplicial set with an action of `G` correspond to the `G`-equivariant maps `X → map_H(G, Y)`.

## Main definition

* `Published2.Coinduced.transpose φ q`: the map `X → map_H(G, Y)` adjoint to `q : X → Y`.
-/

open CategoryTheory MonoidalCategory Simplicial HigherCat Published2.SimplicialGroup

universe u

namespace Published2.Coinduced

variable {H G : SSet.{u}} [GrpObj H] [GrpObj G] (φ : H ⟶ G) [IsMonHom φ]

/-- The map `X → map_H(G, Y)` adjoint to an `H`-equivariant map `q : X → Y` from a simplicial set
with an action of `G`, on which `H` acts through `φ`: it sends `x` to the map `g ↦ q(g⁻¹ x)`.

See more: greenlees-may-equivariant-handbook p.6
See more: standard textbooks -/
def transpose {X Y : SSet.{u}} [ModObj G X] [ModObj H Y] (q : X ⟶ Y)
    (hq : letI := Mod.scalarRestriction φ X; IsModHom H q) : X ⟶ (coinduced φ Y).toSSet where
  app n := ↾fun x =>
    ⟨{ app := fun c b => ↾fun g => q.app c (smulApp G X (invApp G g) (X.map b x))
       naturality := fun {c d} θ b => by
        ext g
        refine Eq.trans ?_ (congrArg (fun f => f (smulApp G X (invApp G g) (X.map b x)))
          (q.naturality θ))
        change q.app d (smulApp G X (invApp G (G.map θ g)) (X.map (b ≫ θ) x)) =
          q.app d (X.map θ (smulApp G X (invApp G g) (X.map b x)))
        rw [map_smulApp, map_invApp, Functor.map_comp_apply] },
      fun c b g h => by
        have e := congrArg (fun f => f.app c (h, smulApp G X (invApp G g) (X.map b x)))
          hq.smul_hom
        refine Eq.trans (congrArg (q.app c) ?_) e
        change smulApp G X (invApp G (mulApp G g (φ.app c (invApp H h)))) (X.map b x) =
          smulApp G X (φ.app c h) (smulApp G X (invApp G g) (X.map b x))
        rw [invApp_mulApp_rev, app_invApp, invApp_invApp, mulApp_smulApp]⟩
  naturality n m θ := by
    ext x
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext g
    change q.app c (smulApp G X (invApp G g) (X.map b (X.map θ x))) =
      q.app c (smulApp G X (invApp G g) (X.map (θ ≫ b) x))
    rw [Functor.map_comp_apply]

end Published2.Coinduced
