/-
The map of stacks of bundles that a homomorphism of structure groups gives.
-/
import Canon.ClassicalLanglands.Bun
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack

/-!
# Extension of the structure group

A homomorphism `φ : G ⟶ G'` of group schemes takes a `G`-torsor `P` to the `G'`-torsor
`P ×^G G'`: the torsor over the same base to which `P` has a map that is equivariant along `φ`.  For
families of torsors on a fixed scheme this is a map of stacks of bundles.

## Main definitions

* `StatementNotions.inducedBundle C φ`: the map `Bun_G → Bun_G'` of stacks of bundles on `C`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsTheory.BunPicard

namespace StatementNotions

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] (C : Over B) (φ : G ⟶ G')
  [IsMonHom φ] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- **Extension of the structure group** along the homomorphism `φ : G ⟶ G'`, as a map
`Bun_G → Bun_G'` of stacks of bundles on `C`: a family `P` of `G`-torsors over a test scheme goes to
the family `P ×^G G'` of `G'`-torsors over it.

See more: standard textbooks
Convention: the target group is affine, flat and of finite presentation over the base, so that the induced torsor is a scheme; it is determined up to a unique isomorphism, of which one choice is made. -/
def inducedBundle : Bun C G ⥤ Bun C G' where
  obj a := ⟨a.base, inducedAlong φ a.torsor⟩
  map f := ⟨f.base, inducedMapOver φ f.map⟩
  map_id a := Bun.Hom.ext' rfl (congrArg SchemeTorsor.MapOver.hom
    (inducedMapOver_idMap (show C ◁ 𝟙 a.base = 𝟙 _ by simp)))
  map_comp f g := Bun.Hom.ext' rfl (congrArg SchemeTorsor.MapOver.hom
    (inducedMapOver_compOver f.map g.map (show _ = C ◁ (f.base ≫ g.base) by simp)))

end StatementNotions

end
