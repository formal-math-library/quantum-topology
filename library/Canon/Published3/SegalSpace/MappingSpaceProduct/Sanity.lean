import Canon.Lemmas.Links3.SegalSpace.NerveMappingSpace
import Canon.Published3.SegalSpace.Composition
import Canon.Published3.SegalSpace.MappingSpaceProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Tests for products of mapping spaces

* `exists_composition_iff`: the chains that the Segal map takes to two given arrows are the
  compositions of these arrows.
* `existsUnique_chain`: in the discrete nerve of a category, arrows `x i ⟶ x (i + 1)` are the edges
  of exactly one chain.
* `isEmpty_chainSpace_vertex`: in the boundary of a triangle two composable arrows need not come
  from a chain, so that the Segal map is no equivalence there.
* `objMap_prodIso_hom`: an arrow of the product of two categories is a pair of arrows.
* `objMap_prodIso_hom_id`: the pair of two identities is an identity.
* `exists_chain_number`, `objMap_prodIso_hom_number`: examples in the monoid of the natural numbers.
-/

namespace Published3.SegalSpace.MappingSpaceProductSanity

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace Limits
  MonoidalCategory CartesianMonoidalCategory

open nerveSpace (obj)

section General

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The components of the Segal map are restrictions of chains. -/
theorem segalMap_comp_π {a : ℕ} (x : Fin (a + 1) → X.Obj) (i : Fin a) :
    chainSpace.segalMap x ≫ Pi.π _ i =
      chainSpace.restrict (SimplexCategory.mkOfSucc i) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) :=
  Pi.lift_π _ _

/-- Equal maps of ordinals have equal restrictions. -/
theorem restrict_congr {a b : ℕ} {θ θ' : ⦋b⦌ ⟶ ⦋a⦌} (e : θ = θ') {x : Fin (a + 1) → X.Obj}
    {y : Fin (b + 1) → X.Obj} (h : ∀ i, x (θ.toOrderHom i) = y i) :
    chainSpace.restrict θ h = chainSpace.restrict θ' fun i => e ▸ h i := by
  subst e
  rfl

/-- The chains that the Segal map takes to two given arrows are the compositions of the arrows. -/
theorem exists_composition_iff {x y z : X.Obj} (f : (mappingSpace X x y).Obj)
    (g : (mappingSpace X y z).Obj) (p : (chainSpace X ![x, y, z]).Obj) :
    (∃ h, ∃ k : Composition f g h, k.1 = p) ↔
      objMap (chainSpace.segalMap ![x, y, z] ≫ Pi.π _ 0) p = f ∧
        objMap (chainSpace.segalMap ![x, y, z] ≫ Pi.π _ 1) p = g := by
  rw [segalMap_comp_π, segalMap_comp_π, restrict_congr
    (show SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 by decide), restrict_congr
    (show SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 by decide)]
  constructor
  · rintro ⟨h, k, rfl⟩
    exact ⟨k.2.1, k.2.2.1⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, ⟨p, h₁, h₂, rfl⟩, rfl⟩

/-- The pair of two identities is the identity of the pair of objects. -/
theorem objMap_prodIso_hom_id {Y : NUpleSimplicialSpace.{u} (n + 1)} (x : X.Obj) (y : Y.Obj) :
    objMap (mappingSpace.prodIso X Y x x y y).hom (mappingSpace.id X x, mappingSpace.id Y y) =
      mappingSpace.id (X ⊗ Y) (x, y) :=
  rfl

end General

section Boundary

/-- The boundary of a triangle as a discrete simplicial space. -/
def triangleBoundary : NUpleSimplicialSpace.{0} 1 :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ (∂Δ[2] : SSet.{0}) ⋙ SimplicialObject.const _

/-- The vertices of the triangle. -/
def vertex (i : Fin 3) : triangleBoundary.Obj :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm i,
    Set.eq_univ_iff_forall.1 (SSet.boundary_obj_eq_univ 0 2) _⟩

/-- In the boundary of a triangle there are arrows from the vertex `0` to the vertex `1` and from
there to the vertex `2`, but there is no chain through the three vertices. -/
theorem isEmpty_chainSpace_vertex :
    (∀ i : Fin 2,
      Nonempty (mappingSpace triangleBoundary (vertex i.castSucc) (vertex i.succ)).Obj) ∧
        IsEmpty (chainSpace triangleBoundary vertex).Obj := by
  constructor
  · intro i
    refine ⟨⟨⟨SSet.stdSimplex.edge 2 i.castSucc i.succ (Fin.castSucc_le_succ i),
      Set.eq_univ_iff_forall.1 (SSet.boundary_obj_eq_univ 1 2) _⟩, (mem_level_zero_iff _ _ _).2
        (Fin.forall_fin_two.2 ⟨Subtype.ext ?_, Subtype.ext ?_⟩)⟩⟩
    · exact SSet.stdSimplex.ext _ _ fun j => rfl
    · exact SSet.stdSimplex.ext _ _ fun j => rfl
  · exact ⟨fun p => p.1.2 fun j => ⟨j, congrArg (fun t : (Δ[2] : SSet.{0}) _⦋0⦌ => t 0)
      (congrArg Subtype.val ((mem_level_zero_iff _ _ _).1 p.2 j))⟩⟩

end Boundary

section Nerve

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The component `i` of the image of a chain under the Segal map, as an arrow of the category. -/
noncomputable def edge {a : ℕ} {x : Fin (a + 1) → C}
    (p : (chainSpace (nerveSpace (0 : Fin 1) C) fun i => obj (x i)).Obj) (i : Fin a) :
    x i.castSucc ⟶ x i.succ :=
  homEquiv (n := 0) (x i.castSucc) (x i.succ) (objMap (chainSpace.segalMap
    (X := nerveSpace (0 : Fin 1) C) (fun i => obj (x i)) ≫ Pi.π (fun i : Fin a =>
      mappingSpace (nerveSpace (0 : Fin 1) C) (obj (x i.castSucc)) (obj (x i.succ))) i) p)

/-- The components are the edges from a vertex to the next one. -/
theorem edge_eq_iff {a : ℕ} {x : Fin (a + 1) → C}
    (p : (chainSpace (nerveSpace (0 : Fin 1) C) fun i => obj (x i)).Obj) (i : Fin a)
    (f : x i.castSucc ⟶ x i.succ) :
    edge p i = f ↔ (nerve C).map (SimplexCategory.mkOfSucc i).op p.1 = ComposableArrows.mk₁ f := by
  rw [edge, segalMap_comp_π, ← Equiv.eq_symm_apply]
  exact Subtype.ext_iff

/-- In the discrete nerve of a category, arrows `x i ⟶ x (i + 1)` come from exactly one chain. -/
theorem existsUnique_chain {a : ℕ} (x : Fin (a + 1) → C)
    (f : ∀ i : Fin a, x i.castSucc ⟶ x i.succ) :
    ∃! p : (chainSpace (nerveSpace (0 : Fin 1) C) fun i => obj (x i)).Obj,
      ∀ i, edge p i = f i := by
  let t : SSet.Path (nerve C) a :=
    { vertex i := ComposableArrows.mk₀ (x i)
      arrow i := ComposableArrows.mk₁ (f i)
      arrow_src i := ComposableArrows.ext₀ rfl
      arrow_tgt i := ComposableArrows.ext₀ rfl }
  have h := Nerve.strictSegal C
  refine ⟨⟨h.spineToSimplex t, (mem_level_zero_iff _ _ _).2 fun i => h.spineToSimplex_vertex i t⟩,
    fun i => (edge_eq_iff _ _ _).2 (h.spineToSimplex_arrow i t), fun p hp => Subtype.ext
      (h.spineInjective (SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_)))⟩
  · exact ((mem_level_zero_iff _ _ _).1 p.2 i).trans (h.spineToSimplex_vertex i t).symm
  · exact ((edge_eq_iff _ _ _).1 (hp i)).trans (h.spineToSimplex_arrow i t).symm

/-- Two natural numbers, arrows of the monoid of the natural numbers, are the edges of a chain. -/
theorem exists_chain_number (a b : ℕ) :
    ∃ p : (chainSpace (nerveSpace (0 : Fin 1) (SingleObj (Multiplicative ℕ)))
        fun _ : Fin 3 => obj (SingleObj.star _)).Obj,
      objMap (chainSpace.segalMap _ ≫ Pi.π _ 0) p = number a ∧
        objMap (chainSpace.segalMap _ ≫ Pi.π _ 1) p = number b := by
  obtain ⟨p, hp, -⟩ := existsUnique_chain (C := SingleObj (Multiplicative ℕ))
    (fun _ : Fin 3 => SingleObj.star _) ![Multiplicative.ofAdd a, Multiplicative.ofAdd b]
  exact ⟨p, (Equiv.eq_symm_apply _).2 (hp 0), (Equiv.eq_symm_apply _).2 (hp 1)⟩

/-- An arrow of the product of two categories is a pair of arrows. -/
theorem objMap_prodIso_hom {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y') :
    objMap (mappingSpace.prodIso _ _ _ _ _ _).hom
        ((homEquiv (n := 0) x x').symm f, (homEquiv (n := 0) y y').symm g) =
      objMap (chainSpace.map (lift (nerveSpace.map 0 (CategoryTheory.Prod.fst C D))
          (nerveSpace.map 0 (CategoryTheory.Prod.snd C D))) (Fin.forall_fin_two.2
            ⟨Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl),
              Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)⟩))
        ((homEquiv (n := 0) (x, y) (x', y')).symm (Prod.mkHom f g)) :=
  Subtype.ext (Prod.ext
    (nerveMap_app_mk₁ (CategoryTheory.Prod.fst C D) (Prod.mkHom f g)).symm
    (nerveMap_app_mk₁ (CategoryTheory.Prod.snd C D) (Prod.mkHom f g)).symm)

/-- The first and the second projection of a pair of numbers are the two numbers. -/
theorem objMap_prodIso_hom_number (a b : ℕ) :
    objMap (chainSpace.map (fst _ _) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
        (objMap (mappingSpace.prodIso _ _ _ _ _ _).hom (number a, number b)) = number a ∧
      objMap (chainSpace.map (snd _ _) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
        (objMap (mappingSpace.prodIso _ _ _ _ _ _).hom (number a, number b)) = number b :=
  ⟨rfl, rfl⟩

end Nerve

end Published3.SegalSpace.MappingSpaceProductSanity
