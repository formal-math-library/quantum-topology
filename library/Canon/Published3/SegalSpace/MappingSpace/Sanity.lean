import Canon.HigherCat.MappingSpace
import Canon.Lemmas.Links3.SegalSpace.NerveMappingSpace
import Canon.Published3.SegalSpace.MappingSpace
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Tests for the mapping spaces of a Segal space

* For the discrete nerve of a category the objects of a mapping space are the arrows
  (`homEquiv`), the identity of an object is the identity arrow (`id_nerve`, `homEquiv_id`), the
  long edge of a chain is the composite of the short ones (`side_comp_side`), and a functor acts as
  it does on arrows (`homEquiv_map`).
* `nonempty_zero_one`, `isEmpty_one_zero`, `isEmpty_second_direction`: in the order `0 < 1` arrows
  go from `0` to `1`, and only arrows of the first direction count.
* `isPullback_vertices`: the chains through given objects are the fibre of the map that takes the
  vertices of a simplex.
* `level_eq_mappingSpace`, `nonempty_iso_fibreMappingSpace`: every level is a mapping space of a
  simplicial space.
* `exists_isWeakEquivalence`: the mapping space is the homotopy fibre where the end points of
  arrows form a Kan fibration.
* `restrict_comp_ι`, `objMap_map_id`: restrictions of chains, and identities under induced maps.
-/

namespace Published3.SegalSpace.MappingSpaceSanity

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace Limits
  MonoidalCategory CartesianMonoidalCategory

open nerveSpace (obj)

section Nerve

variable {C : Type u} [Category.{v} C]

/-- The identity of an object, as a chain of one arrow, is its identity arrow. -/
theorem id_nerve (x : C) :
    (mappingSpace.id (nerveSpace (0 : Fin 1) C) (obj x)).1 = ComposableArrows.mk₁ (𝟙 x) :=
  nerve.σ₀_mk₀_eq x

/-- The identity of an object is its identity arrow. -/
theorem homEquiv_id (x : C) :
    homEquiv (n := 0) x x (mappingSpace.id (nerveSpace 0 C) (obj x)) = 𝟙 x :=
  nerve.homEquiv_id (ComposableArrows.mk₀ x)

/-- The side of a chain of arrows opposite to the vertex `i`, an arrow from `a` to `b`. -/
def side {x y z : C} (p : (chainSpace (nerveSpace (0 : Fin 1) C) ![obj x, obj y, obj z]).Obj)
    (i : Fin 3) {a b : C} (h : ∀ j, ![obj (n := 1) (i := 0) x, obj y, obj z]
      ((SimplexCategory.δ i).toOrderHom j) = ![obj a, obj b] j) : a ⟶ b :=
  homEquiv (n := 0) a b (objMap (chainSpace.restrict (SimplexCategory.δ i) h) p)

/-- The long edge of a chain of two arrows is their composite. -/
theorem side_comp_side {x y z : C}
    (p : (chainSpace (nerveSpace (0 : Fin 1) C) ![obj x, obj y, obj z]).Obj) :
    side p 2 (a := x) (b := y) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) ≫
        side p 0 (a := y) (b := z) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) =
      side p 1 (a := x) (b := z) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) :=
  nerve.homEquiv_comp (SSet.Edge.CompStruct.mk (X := nerve C) p.1 rfl rfl rfl)

/-- The map of mapping spaces induced by a functor is the functor on arrows. -/
theorem homEquiv_map {D : Type u} [Category.{v} D] (F : C ⥤ D) {x y : C}
    (p : (mappingSpace (nerveSpace (0 : Fin 1) C) (obj x) (obj y)).Obj) :
    homEquiv (n := 0) (F.obj x) (F.obj y) (objMap (chainSpace.map (nerveSpace.map 0 F)
      (Fin.forall_fin_two.2 ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩)) p) =
        F.map (homEquiv x y p) := by
  obtain ⟨f, rfl⟩ := (homEquiv x y).symm.surjective p
  rw [Equiv.apply_symm_apply]
  exact nerve.homEquiv_edgeMk_map_nerveMap f F

/-- There is an arrow from `0` to `1` in the order `0 < 1`. -/
theorem nonempty_zero_one :
    Nonempty (mappingSpace (nerveSpace (0 : Fin 1) (Fin 2)) (obj 0) (obj 1)).Obj :=
  ⟨(homEquiv 0 1).symm (homOfLE (by decide))⟩

/-- There is no arrow from `1` to `0` in the order `0 < 1`. -/
theorem isEmpty_one_zero :
    IsEmpty (mappingSpace (nerveSpace (0 : Fin 1) (Fin 2)) (obj 1) (obj 0)).Obj :=
  ⟨fun p => absurd (leOfHom (homEquiv 1 0 p)) (by decide)⟩

/-- An arrow of the second direction is no arrow: with the order `0 < 1` put there, the objects `0`
and `1` have an empty mapping space. -/
theorem isEmpty_second_direction :
    IsEmpty (mappingSpace (nerveSpace (1 : Fin 2) (Fin 2)) (obj 0) (obj 1)).Obj := by
  refine ⟨fun p => ?_⟩
  have h := (mem_level_zero_iff _ _ _).1 p.2
  have h' := (h 0).symm.trans (h 1)
  have : (0 : Fin 2) = 1 := congrArg (fun F : ComposableArrows (Fin 2) 0 => F.obj 0) h'
  exact absurd this (by decide)

end Nerve

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- At every level the chains through given objects are the fibre, over these objects, of the map
that takes the vertices of a simplex. -/
theorem isPullback_vertices {a : ℕ} (x : Fin (a + 1) → X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsPullback ((chainSpace.ι x).app k) ((toPoint _).app k) ((X.vertices a).app k)
      ((X.vertexPoint x).app k) :=
  isPullback_chainSpace x k

/-- Every level of a mapping space is the mapping space of a simplicial space: of the simplicial
space of the levels with the given last indices. -/
theorem level_eq_mappingSpace (x y : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (mappingSpace X x y).obj k = (SimplicialObject.mappingSpace (X.curry.flip.obj k)
      (objectImage X x k) (objectImage X y k) : SSet.{u}) :=
  congrArg (fun A : ((X.curry _⦋1⦌).obj k).Subcomplex => (A : SSet.{u})) (level_pair x y k)

/-- The same with the fibre formed as a pullback. -/
theorem nonempty_iso_fibreMappingSpace (x y : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Nonempty ((mappingSpace X x y).obj k ≅
      Export.fibreMappingSpace (X.curry.flip.obj k) (objectImage X x k) (objectImage X y k)) :=
  ⟨mappingSpaceIso x y k⟩

open SSet.modelCategoryQuillen in
/-- Where the end points of arrows form a Kan fibration, as they do in a Reedy fibrant Segal space,
the mapping space is the homotopy fibre. -/
theorem exists_isWeakEquivalence (x y : X.Obj) :
    ∃ c : mappingSpace X x y ⟶ X.mappingSpace x y, ∀ k,
      HomotopicalAlgebra.Fibration ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k) →
      IsWeakEquivalence (c.app k) :=
  ⟨toVertexFibre ![x, y], fun k h =>
    have : HomotopicalAlgebra.Fibration ((X.vertices 1).app k) := h
    isWeakEquivalence_toVertexFibre ![x, y] k⟩

/-- Chains restrict as the simplices that they are. -/
theorem restrict_comp_ι {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) {x : Fin (a + 1) → X.Obj}
    {y : Fin (b + 1) → X.Obj} (h : ∀ i, x (θ.toOrderHom i) = y i) :
    chainSpace.restrict θ h ≫ chainSpace.ι y = chainSpace.ι x ≫ X.curry.map θ.op :=
  rfl

/-- A map sends the identity of an object to the identity of its image. -/
theorem objMap_map_id {Y : NUpleSimplicialSpace.{u} (n + 1)} (F : X ⟶ Y) (x : X.Obj) :
    objMap (chainSpace.map F (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) :
      mappingSpace X x x ⟶ mappingSpace Y (objMap F x) (objMap F x)) (mappingSpace.id X x) =
        mappingSpace.id Y (objMap F x) := by
  refine Subtype.ext ((congrArg (fun α => (α.app (op (zeroIndex n))).app (op ⦋0⦌)
    (objectImage X x (op (zeroIndex n)))) ((curryMap F).naturality
      (SimplexCategory.σ (0 : Fin 1)).op)).trans ?_)
  exact congrArg (((Y.curry.σ (0 : Fin 1)).app (op (zeroIndex n))).app (op ⦋0⦌))
    (congrArg (fun t => t.app (op ⦋0⦌) x)
      (F.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op))

end Published3.SegalSpace.MappingSpaceSanity
