import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemEquivalence
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.SheafMaps

/-!
# The sheaves `Ext^j(K, L)` on a quotient stack

## Main definitions

* `WebsterWilliamson.Weil.extSystem S F R j`: the functor of two complexes of Weil sheaves with the
  sheaves `Ext^j(K, L)` as values.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

instance : (toSystem S F R).inv.Additive :=
  have : (toSystem S F R).asEquivalence.functor.Additive :=
    inferInstanceAs (toSystem S F R).Additive
  (toSystem S F R).asEquivalence.inverse_additive

/-- The functor `Ext^j` of two complexes `K` and `L` of Weil sheaves on a quotient stack. Its value
is the sheaf `Ext^j(K, L)`, the cohomology sheaf in degree `j` of the complex `RHom(K, L)`. The
category of the Weil sheaves is equivalent to that of the sheaves of modules on the site of the
charts of the stack, where this is the sheaf `WebsterWilliamson.extSheaf`. The lemma
`WebsterWilliamson.Weil.nonempty_derivedHomSystem_homology_iso` proves that its values are the
cohomology sheaves of `RHom(K, L)`, the right derived functor of the complex `Hom(K, L)` of Weil
sheaves, naturally in `K` and `L`.

See more: decataldo-migliorini-decomposition p.86
See more: bbd-faisceaux-pervers p.65
Convention: the Weil sheaves are all projective systems of sheaves of `R`-modules with a Frobenius isomorphism. Their category is equivalent to that of the sheaves of modules on a site, where `Ext^j` is taken, and the `ℓ`-adic sheaves are among them. -/
def extSystem (j : ℤ) : (DerivedCategory.Plus (WeilSystem S F R))ᵒᵖ ⥤
    DerivedCategory.Plus (WeilSystem S F R) ⥤ WeilSystem S F R :=
  letI := HasDerivedCategory.standard (Charts.WeilSheaf S F R)
  let T := (toSystem S F R).inv.rightDerivedFunctorPlus
  T.op ⋙ extSheaf _ R j ⋙ (Functor.whiskeringLeft _ _ _).obj T ⋙
    (Functor.whiskeringRight _ _ _).obj (toSystem S F R)

end WebsterWilliamson.Weil
