import Canon.Lemmas.Links2.SimplicialAction.HomotopyFibre

/-!
# The action on the homotopy fibre of an equivariant map

A simplicial group that acts on the source and on the target of an equivariant map acts on its
homotopy fibre over every vertex that it fixes.

## Main definition

* `Published2.SimplicialAction.homotopyFibreAction f hz`: the action on the homotopy fibre of `f`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory

namespace Published2.SimplicialAction

variable {G X Z : SSet.{u}} [GrpObj G] [ModObj G X] [ModObj G Z]

/-- The *action on the homotopy fibre* of an equivariant map `f : X ⟶ Z` over a vertex `z` of `Z`
that the simplicial group `G` fixes. A point of the homotopy fibre is a point `x` of `X` with a path
`γ` from `f x` to `z`. An element `g` of `G` carries the point `x` to `g x`, and the path `γ` to the
path `t ↦ g γ(t)` from `f (g x)` to `z`.

See more: schwede-global-homotopy-theory p.264
Convention: the source has based spaces, or orthogonal spectra, with an action of a topological group; here these are simplicial sets with an action of a simplicial group, and the base point is any fixed vertex `z`, at which the paths end. -/
noncomputable abbrev homotopyFibreAction (f : X ⟶ Z) [IsModHom G f] {z : Z _⦋0⦌}
    (hz : z ∈ (HomotopyFixedPoints.fixedPoints G Z).obj (op ⦋0⦌)) : ModObj G (hoFiber f z) :=
  letI := ModObj.trivialAction G (Δ[1] : SSet.{u})
  letI := CobordismLurie.mappingSpaceModObj G Δ[1] Z
  { smul := hoPullback.mk (G ◁ hoPullback.fst f _ ≫ ModObj.smul (M := G) (X := X))
      (snd G _ ≫ hoPullback.snd f _)
      (G ◁ hoPullback.path f _ ≫ ModObj.smul (M := G) (X := pathSpace Z))
      (whiskerLeft_fst_smul_comp (isModHom_pathSpace_ev 0))
      (snd_snd_comp_const (isModHom_pathSpace_ev 1) hz)
    one_smul := one_hoFiber_smul (hoPullback.mk_fst _ _ _ _ _) (hoPullback.mk_path _ _ _ _ _)
    mul_smul := mul_hoFiber_smul (hoPullback.mk_fst _ _ _ _ _) (hoPullback.mk_path _ _ _ _ _) }

end Published2.SimplicialAction
