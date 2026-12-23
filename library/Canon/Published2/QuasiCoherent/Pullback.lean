/-
Pullback of quasi-coherent sheaves along a map of stacks, given by categories of points.
-/
import Canon.Lemmas.Links2.QuasiCoherent.BasedFunctor

/-!
# Pullback of quasi-coherent sheaves

A stack over `k` is given by its category of points, which lies over the category of commutative
`k`-algebras, and a map of stacks by a functor between these categories over the algebras.  A
quasi-coherent sheaf on a stack is a module for each of its points, compatible with extension of
scalars.  Pulled back along a map `j` it has at a point `x` of the source the module at `j x`.

## Main definitions

* `Published2.QuasiCoherent.pullback j`: the functor of pullback along `j`.
-/

universe u v w v' w'

open CategoryTheory BasedCategory

namespace Published2.QuasiCoherent

variable {k : Type u} [CommRing k] {𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)}
  {𝒴 : BasedCategory.{v', w'} (CommAlgCat.{u} k)}

/-- The **pullback** `j^* G` of quasi-coherent sheaves along a map of stacks `j : 𝒳 → 𝒴`, given by
categories of points.  The module of `j^* G` at a point `x` of `𝒳` is the module of `G` at the point
`j x` of `𝒴`, which lies over the same algebra, and the map along a morphism `φ` of points is the
map of `G` along `j φ`.

See more: goerss-quasi-coherent-sheaves p.45
See more: ben-zvi-sakellaridis-venkatesh-relative p.385
See more: ben-zvi-sakellaridis-venkatesh-relative p.386
See more: ben-zvi-sakellaridis-venkatesh-relative p.223
Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: Stacks Project, Tag 06TJ and Tag 06WH; Gómez, Algebraic stacks, arXiv:math/9911199, Definition
2.45
Convention: sheaves of modules, not complexes, on stacks over k given by their points in commutative k-algebras; the algebras under x and j x are equal, and the module is carried along this equality. -/
noncomputable def pullback (j : BasedFunctor 𝒳 𝒴) : 𝒴.QCoh ⥤ 𝒳.QCoh where
  obj G :=
    { module := fun x => ofImage j (G.module (j.obj x))
      map := fun {x y} φ =>
        { toFun := fun m => G.map (j.map φ) m
          map_add' := (G.map (j.map φ)).map_add
          map_smul' := fun r m =>
            ((G.map (j.map φ)).map_smulₛₗ (algebraEquiv j x r) m).trans
              (congrArg (· • G.map (j.map φ) m) (algebraEquiv_map j φ r).symm) }
      map_id := fun x m =>
        (congrArg (fun φ => G.map φ m) (j.map_id x)).trans (G.map_id _ m)
      map_comp := fun φ ψ m =>
        (congrArg (fun χ => G.map χ m) (j.map_comp φ ψ)).trans (G.map_comp _ _ m)
      cartesian := fun {x y} φ P g => by
        let P' := (ModuleCat.restrictScalars (algebraEquiv j y).symm.toRingHom).obj P
        let g' : G.module (j.obj x) →ₛₗ[(𝒴.p.map (j.map φ)).hom.toRingHom] P' :=
          { toFun := g
            map_add' := g.map_add
            map_smul' := fun r m =>
              (congrArg g (smul_eq_symm_smul j r m)).trans ((g.map_smulₛₗ _ m).trans
                (congrArg (· • g m) (algebraEquiv_symm_map j φ r).symm)) }
        obtain ⟨h, h1, h2⟩ := G.cartesian (j.map φ) P' g'
        refine ⟨{ toFun := h, map_add' := h.map_add, map_smul' := fun r m => ?_ }, h1,
          fun f hf => ?_⟩
        · exact (h.map_smul (algebraEquiv j y r) m).trans
            (congrArg (· • (h m : P)) ((algebraEquiv j y).symm_apply_apply r))
        · let f' : G.module (j.obj y) →ₗ[𝒴.p.obj (j.obj y)] P' :=
            { toFun := f
              map_add' := f.map_add
              map_smul' := fun r m => (congrArg f (smul_eq_symm_smul j r m)).trans (f.map_smul _ m) }
          exact LinearMap.ext fun m => LinearMap.congr_fun (h2 f' hf) m }
  map α := ⟨fun x => ((ModuleCat.restrictScalars (algebraEquiv j x).toRingHom).map
    (ModuleCat.ofHom (α.1 (j.obj x)))).hom, fun φ m => α.2 (j.map φ) m⟩

end Published2.QuasiCoherent
