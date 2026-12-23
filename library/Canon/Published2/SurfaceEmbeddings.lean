import Canon.FactorizationHomology.SurfaceOperad

/-!
# Spaces of embeddings of surfaces

The smooth embeddings of disjoint copies of one surface, for instance of finitely many planes, in
another surface.  The surfaces are framed or oriented, and so are the embeddings.

## Main definitions

* `Published2.SurfaceEmbeddings K N M`: the space of the embeddings in the surface `M` of disjoint
  copies of the surface `N`, numbered by `K`.
* `Published2.SurfaceEmbeddings.pushforward g`: the composite with an embedding `g` of the target.
-/

universe u v

open CategoryTheory FactorizationHomology

noncomputable section

namespace Published2

variable {s : Bool}

/-- The space of the embeddings in the surface `M` of the disjoint union of copies of the surface
`N`, one for each element of `K`.  Such an embedding is a family of embeddings `f k` of `N` in `M`
whose images are pairwise disjoint.  The surfaces are framed when `s` is `true` and oriented when it
is `false`, and the embeddings are framed or oriented embeddings.  The space is a subspace of the
product over `K` of the spaces of embeddings of `N` in `M`, which carry the compact-open topology.

See more: bzbj-integrating-quantum-groups p.16 ; entries p.4202
Convention: the source of the embeddings is a disjoint union of copies of one surface; for the plane as `N` these are the embeddings of disjoint discs. -/
def SurfaceEmbeddings (K : Type v) (N M : Surface.{u} s) : Type (max u v) :=
  {f : K → (N ⟶ M) // Pairwise fun k l => Disjoint (Set.range (Surface.Hom.toContinuousMap (f k)))
    (Set.range (Surface.Hom.toContinuousMap (f l)))}

namespace SurfaceEmbeddings

variable {K : Type v} {N M M' : Surface.{u} s}

/-- An embedding of disjoint copies of a surface is given by its restrictions to the copies. -/
instance : FunLike (SurfaceEmbeddings K N M) K (N ⟶ M) where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

/-- The topology induced by the product of the compact-open topologies. -/
instance : TopologicalSpace (SurfaceEmbeddings K N M) :=
  instTopologicalSpaceSubtype

/-- Composition with an embedding keeps images disjoint. -/
private theorem disjoint_range_comp {f f' : N ⟶ M} (g : M ⟶ M')
    (h : Disjoint (Set.range (Surface.Hom.toContinuousMap f))
      (Set.range (Surface.Hom.toContinuousMap f'))) :
    Disjoint (Set.range (Surface.Hom.toContinuousMap (f ≫ g)))
      (Set.range (Surface.Hom.toContinuousMap (f' ≫ g))) := by
  rw [Surface.Hom.toContinuousMap_comp, Surface.Hom.toContinuousMap_comp, ContinuousMap.coe_comp,
    ContinuousMap.coe_comp, Set.range_comp, Set.range_comp]
  exact Set.disjoint_image_of_injective (Surface.Hom.isEmbedding g).1 h

/-- The map of spaces of embeddings that an embedding `g` of the surface `M` in the surface `M'`
induces: it sends an embedding in `M` to its composite with `g`.

See more: standard textbooks -/
def pushforward (g : M ⟶ M') : C(SurfaceEmbeddings K N M, SurfaceEmbeddings K N M') where
  toFun f := ⟨fun k => f k ≫ g, fun _ _ h => disjoint_range_comp g (f.2 h)⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun k =>
    (Surface.continuous_comp s N M M').comp
      (((continuous_apply k).comp continuous_subtype_val).prodMk continuous_const)) _

end SurfaceEmbeddings

end Published2
