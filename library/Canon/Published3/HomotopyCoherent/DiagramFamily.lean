/-
Families of maps of nerves as maps to the simplicial set of homotopy coherent diagrams.
-/
import Canon.Published3.HomotopyCoherent.CoherentDiagrams
import Canon.Published3.HomotopyCoherent.Nerve

/-!
# Families of homotopy coherent diagrams

The simplicial set of the homotopy coherent diagrams of shape `J` in a simplicial category `C` is
the simplicial set of the maps from the nerve of `J` to the homotopy coherent nerve of `C`: a family
of such maps, parametrised by a simplicial set `X`, is a map from `X` to it.

## Main definitions

* `Published3.toCoherentDiagrams g`: the map that a family of maps of nerves gives.
-/

universe w v u v' u'

namespace Published3

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial

/-- The families of maps from the nerve of `J` to the homotopy coherent nerve of `C` that are
parametrised by a simplicial set `X`. Both nerves are lifted to the universe of `X`. -/
abbrev NerveFamily (J : Type u') [Category.{v'} J] (C : Type u) [Category.{v} C]
    [SimplicialCategory C] (X : SSet.{max u' v' u v}) :=
  SSet.uliftFunctor.{max u v}.obj (nerve J) ⊗ X ⟶
    SSet.uliftFunctor.{max u' v'}.obj (SimplicialNerve C)

variable {J : Type u'} [Category.{v'} J] {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The map from the nerve of `J × [n]` to the product of the nerve of `J` and `X` that an
`n`-simplex of `X` gives. -/
def nerveProdMap {X : SSet.{max u' v' w}} {n : ℕ} (x : X.obj (.op ⦋n⦌)) :
    SSet.uliftFunctor.{w}.obj (nerve (J × Fin (n + 1))) ⟶
      SSet.uliftFunctor.{w}.obj (nerve J) ⊗ X where
  app m := ↾fun σ => (⟨σ.down ⋙ CategoryTheory.Prod.fst J _⟩,
    X.map (SimplexCategory.mkHom (σ.down ⋙ CategoryTheory.Prod.snd J _).toOrderHom).op x)
  naturality _ _ θ := by
    ext σ
    refine Prod.ext rfl ?_
    have h := X.map_comp_apply
      (SimplexCategory.mkHom (σ.down ⋙ CategoryTheory.Prod.snd J _).toOrderHom).op θ x
    exact h

/-- A family of maps from the nerve of `J` to the homotopy coherent nerve of `C`, parametrised by a
simplicial set `X`, as a **map from `X` to the simplicial set of homotopy coherent diagrams**: an
`n`-simplex of `X` goes to the diagram of the map from the nerve of `J × [n]`, the product of the
nerve of `J` with the standard simplex, that it gives.

Original citation: Riehl (2014), Categorical homotopy theory, p.247.
See more: Riehl, Homotopy coherent structures, arXiv:1801.07404, Corollary II.2.6(ii); Riehl,
Homotopical categories, arXiv:1904.00886, Definition 7.2.1; Riehl, Verity, The comprehension
construction, arXiv:1706.10023, Definition 4.3.2 -/
def toCoherentDiagrams {X : SSet.{max u' v' u v}} (g : NerveFamily J C X) :
    X ⟶ coherentDiagrams J C where
  app n := ↾fun x => .ofNerve (nerveProdMap.{max u v} (n := n.unop.len) x ≫ g)
  naturality m n θ := by
    ext x
    refine CoherentFunctor.ext_onChain fun {k} σ => ?_
    have h := X.map_comp_apply θ
      (SimplexCategory.mkHom (σ ⋙ CategoryTheory.Prod.snd J _).toOrderHom).op x
    refine (CoherentFunctor.onChain_ofNerve _ σ).trans (Eq.trans ?_
      (CoherentFunctor.onChain_ofNerve (nerveProdMap.{max u v} (n := m.unop.len) x ≫ g)
        (σ ⋙ (𝟭 J).prod θ.unop.toOrderHom.monotone.functor)).symm)
    exact congrArg (fun y => (g.app (.op ⦋k⦌) (⟨σ ⋙ CategoryTheory.Prod.fst J _⟩, y)).down) h.symm

end Published3
