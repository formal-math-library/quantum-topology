/-
The A∞ category of blob complexes of cylinders, and its modules.
-/
import Canon.Lemmas.StatementNotions.PLBlobMaps.Functoriality
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Intervals
import Canon.FurtherNotions.BlobComplex.Evaluation
import Canon.StatementNotions.AInfinityCategoryModule
import Canon.StatementNotions.PLUnion

/-!
# The A∞ `1`-category of blob complexes of cylinders

Let `Y` be a manifold with a field `d` on its boundary.  The blob complexes of the cylinders
`Y × J`, with the product field of `d` on the side, are the morphisms of a disk-like A∞
`1`-category, whose objects are the fields on `Y` that restrict to `d`.  If `Y` is a part of the
boundary of `M`, then the blob complexes of `M` with a collar `Y × J` are a right module and a left
module over it.  Diagrams on adjacent cylinders, and on a manifold with a collar and an adjacent
cylinder, are composed by gluing.  Families of homeomorphisms of intervals act through the action of
the homeomorphisms of these manifolds.

## Main definitions

* `PLBlob.LocalRelations.BlobCategory U d`: the A∞ `1`-category.
* `PLBlob.LocalRelations.BlobCategory.RightModule A p r`,
  `PLBlob.LocalRelations.BlobCategory.LeftModule A p r`: the modules.
-/

open CategoryTheory MonoidalCategory Set FurtherNotions.BlobComplex

universe w

noncomputable section

namespace PLBlob.LocalRelations

variable {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)} (U : LocalRelations S K)

/-- The map `m` **glues** the diagrams on `X` and on `X'`: the manifold `W` is obtained by a gluing
`g` from the disjoint union `Z` of `X` and `X'`, so that these are mapped to `W` by `i` and `i'`;
and `m` unites the diagrams on `Z` and glues them. -/
def IsGluingMap {X X' W : Manifold (n + 1)} {C : Set (S.Field X.boundary)}
    {C' : Set (S.Field X'.boundary)} {D : Set (S.Field W.boundary)} (i : X → W) (i' : X' → W)
    (m : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D) : Prop :=
  ∃ (Z : Manifold (n + 1)) (u : X → Z) (u' : X' → Z) (g : Gluing Z W)
    (E : Set (S.Field Z.boundary)) (s : _ ⟶ U.blobComplex E) (f : _ ⟶ _),
    g.proj ∘ u = i ∧ g.proj ∘ u' = i' ∧ IsSumMap u u' s ∧
      IsPushMap (.glue g (.homeo (.refl _))) f ∧ m = s ≫ f

variable {Y : Manifold n} (d : S.Field Y.bdry)

/-- The blob complexes of the cylinders `Y × J`, with the fields `x` and `y` at the ends and the
product of `d` on the side. -/
def cylinderComplex (x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) :
    OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ where
  obj J := U.blobComplex (S.boundaryConditions J (Y.cylinderStart J) (Y.cylinderEnd J)
    (Y.cylinderSide J) x.1 y.1 d)
  map f := U.push (.homeo (Y.cylinderHomeo f)) fun u hu =>
    ⟨_, S.restricts_map _ u, S.bd_map _ u ▸ Y.map_mem_boundaryConditions f hu⟩
  map_id J := push_eq_id (funext (Y.cylinderHomeo_id J)) _
  map_comp _ _ := (push_comp_push rfl _ _ _).symm

/-- The **disk-like A∞ `1`-category of blob complexes**: its objects are the fields on `Y` that
restrict to `d` on the boundary, its morphisms on the interval `J` are the blob complexes of
`Y × J`, with the product of `d` on the side; the composition is gluing, the product morphism of a
field is its product with the interval, and a family of homeomorphisms of the interval acts as the
evaluation map, by which the chains on the homeomorphisms of `Y × [0, 1]` act on the blob complex,
lets its product with `Y` act.  If `Y` has no boundary, then all fields on `Y` are objects, and all
boundary conditions on `Y × J` occur.

Over a field there is exactly one such category, up to homotopies of the actions of families, for
every `Y`, all fields and all local relations: see
`PLBlob.LocalRelations.BlobCategory.nonempty_and_unique`.  It consists of the gluing maps, the
product fields and the evaluation maps, by
`PLBlob.LocalRelations.BlobCategory.exists_eq_sum_comp_push`.  Over a ring there is one exactly if
there are evaluation maps and every single embedding of the interval acts by a map homotopic to the
identity, by `PLBlob.LocalRelations.nonempty_blobCategory_iff`.

See more: morrison-walker-blob-complex p.67 ; morrison-walker-blob-complex p.98 ; morrison-walker-blob-complex p.10
Convention: one interval direction (k = 1); if `Y` has a boundary, the source names no field on the side: here it is the product of a fixed `d`, and families act by evaluation up to homotopy; any evaluation map serves, and collar maps act in any way that the laws allow: all these actions are homotopic. -/
structure BlobCategory extends AInfinityCategory (U.cylinderComplex d) where
  isGluingMap_comp (x y z) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    U.IsGluingMap (Y.cylinderIncl (OneBall.subset_left hab hbc))
      (Y.cylinderIncl (OneBall.subset_right hab hbc)) (comp x y z hab hbc)
  exists_product_eq (x) (J : OneBall) : ∃ e : S.Field (Y.cylinder J),
    S.Restricts (Y.cylinderProj J) x.1 e ∧ product x J = U.ofField _ e
  actsByEvaluation_families (x y) : ActsByEvaluation U (families x y)
  actsThrough_families (x y) : ActsThrough U id (families x y)

namespace BlobCategory

variable {M : Manifold (n + 1)} (p : BoundaryPart M Y) (r : S.Field p.rest)

/-- The blob complexes of `M` with the collar `Y × J` at the right, with the field `r` on the rest
of the boundary of `M`, the field `x` at the end and the product of `d` on the side. -/
def rightComplex (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) :
    OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ where
  obj J := U.blobComplex (S.boundaryConditions J (p.collarRest J (.inl rfl))
    (p.collarCylinder J (.inl rfl) ∘ Y.cylinderEnd J)
    (p.collarCylinder J (.inl rfl) ∘ Y.cylinderSide J) r x.1 d)
  map f := U.push (.homeo (p.rightHomeo f)) fun u hu =>
    ⟨_, S.restricts_map _ u, S.bd_map _ u ▸ p.map_rightHomeo_mem f hu⟩
  map_id J := push_eq_id (funext (p.rightHomeo_id J)) _
  map_comp _ _ := (push_comp_push rfl _ _ _).symm

/-- The blob complexes of `M` with the collar `Y × J` at the left, with the field `r` on the rest of
the boundary of `M`, the field `x` at the end and the product of `d` on the side. -/
def leftComplex (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) :
    OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ where
  obj J := U.blobComplex (S.boundaryConditions J (p.collarRest J (.inr rfl))
    (p.collarCylinder J (.inr rfl) ∘ Y.cylinderStart J)
    (p.collarCylinder J (.inr rfl) ∘ Y.cylinderSide J) r x.1 d)
  map f := U.push (.homeo (p.leftHomeo f)) fun u hu =>
    ⟨_, S.restricts_map _ u, S.bd_map _ u ▸ p.map_leftHomeo_mem f hu⟩
  map_id J := push_eq_id (funext (p.leftHomeo_id J)) _
  map_comp _ _ := (push_comp_push rfl _ _ _).symm

variable {U d} (A : U.BlobCategory d)

/-- A **right module of blob complexes**: its values are the blob complexes of `M` with a collar
`Y × J` at the right, the category acts by gluing cylinders to the collar, and a family of
homeomorphisms of the interval acts as its product with `Y` does.  Over a field the gluing maps form
such a module, and every other one agrees with it up to homotopy, by
`PLBlob.LocalRelations.BlobCategory.exists_right_eq_sum_comp_push`.

See more: morrison-walker-blob-complex p.80 ; morrison-walker-blob-complex p.98
Convention: families of collar maps may act in any way that the laws of a module allow; all such ways are homotopic. -/
structure RightModule extends A.toAInfinityCategory.RightModule (rightComplex U d p r) where
  isGluingMap_act (x y) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    U.IsGluingMap (p.collarIncl (hm' := .inl rfl) (OneBall.subset_left hab hbc))
      (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (OneBall.subset_right hab hbc))
      (act x y hab hbc)
  actsThrough_families (x) : ActsThrough U (p.collarCylinder _ (.inl rfl)) (families x)

/-- A **left module of blob complexes**: its values are the blob complexes of `M` with a collar
`Y × J` at the left, the category acts by gluing cylinders to the collar, and a family of
homeomorphisms of the interval acts as its product with `Y` does.  Over a field the gluing maps form
such a module, and every other one agrees with it up to homotopy, by
`PLBlob.LocalRelations.BlobCategory.exists_left_eq_sum_comp_push`.

See more: morrison-walker-blob-complex p.80 ; morrison-walker-blob-complex p.98
Convention: families of collar maps may act in any way that the laws of a module allow; all such ways are homotopic. -/
structure LeftModule extends A.toAInfinityCategory.LeftModule (leftComplex U d p r) where
  isGluingMap_act (x y) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    U.IsGluingMap (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (OneBall.subset_left hab hbc))
      (p.collarIncl (hm' := .inr rfl) (OneBall.subset_right hab hbc)) (act x y hab hbc)
  actsThrough_families (x) : ActsThrough U (p.collarCylinder _ (.inr rfl)) (families x)

end BlobCategory

end PLBlob.LocalRelations

end
