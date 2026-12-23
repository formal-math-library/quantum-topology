import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Classification
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.Links3.SegalSpace.Composition
import Canon.Published3.SegalSpace.Codiscrete

/-!
# Tests for codiscrete simplicial spaces

* `nonempty_obj_equiv`: the objects are the elements of the set.
* `existsUnique_objMap_eq`: every function on the objects of an n-uple simplicial space comes from
  exactly one map to a codiscrete one.
* `nonempty_unique_chain`, `isIso_arrowClass`: between two objects there is exactly one arrow, and
  it is invertible.
* `isWeakEquivalence_toPoint`, `isCompleteNFoldSegal`: on a nonempty set the levels are
  contractible, and the codiscrete space is a complete n-fold Segal space.
* `nonempty_iso_classifyingDiagram`: for `n = 1` it is Rezk's classifying diagram of the category
  with exactly one arrow between any two objects.
-/

namespace Published3.SegalSpace.CodiscreteSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {S : Type u}

/-- An object has only one vertex. -/
theorem obj_apply (s : (codiscrete n S).Obj) (v : Fin n → Fin 1) (j : Fin 1) : s v j = s 0 0 :=
  congrArg₂ s (Subsingleton.elim v 0) (Subsingleton.elim j 0)

variable (n S) in
/-- The objects are the elements of the set. -/
theorem nonempty_obj_equiv : Nonempty ((codiscrete n S).Obj ≃ S) :=
  ⟨{ toFun s := s 0 0
     invFun s _ _ := s
     left_inv s := funext fun v => funext fun j => (obj_apply s v j).symm
     right_inv _ := rfl }⟩

section Universal

variable {X : NUpleSimplicialSpace.{u} n} {k k' : (Fin n → SimplexCategory)ᵒᵖ}
  {m m' : SimplexCategoryᵒᵖ}

/-- The map of multi-indices given by a vertex. -/
abbrev vertexHom (k : Fin n → SimplexCategory) (v : (i : Fin n) → Fin ((k i).len + 1)) :
    zeroIndex n ⟶ k :=
  fun i => SimplexCategory.const ⦋0⦌ (k i) (v i)

/-- The vertices of a simplex, objects of the n-uple simplicial space. -/
def vertex (x : (X.obj k).obj m) (v : (i : Fin n) → Fin ((k.unop i).len + 1))
    (j : Fin (m.unop.len + 1)) : X.Obj :=
  (X.map (vertexHom k.unop v).op).app (op ⦋0⦌)
    ((X.obj k).map (SimplexCategory.const ⦋0⦌ m.unop j).op x)

/-- Vertices and the structure maps of a level. -/
theorem vertex_map (f : m ⟶ m') (x : (X.obj k).obj m)
    (v : (i : Fin n) → Fin ((k.unop i).len + 1)) (j : Fin (m'.unop.len + 1)) :
    vertex ((X.obj k).map f x) v j = vertex x v (f.unop.toOrderHom j) :=
  congrArg ((X.map (vertexHom k.unop v).op).app (op ⦋0⦌))
    ((X.obj k).map_comp_apply f (SimplexCategory.const ⦋0⦌ m'.unop j).op x).symm

/-- Vertices and the maps between the levels. -/
theorem vertex_map_app (f : k ⟶ k') (x : (X.obj k).obj m)
    (v : (i : Fin n) → Fin ((k'.unop i).len + 1)) (j : Fin (m.unop.len + 1)) :
    vertex ((X.map f).app m x) v j = vertex x (fun i => (f.unop i).toOrderHom (v i)) j :=
  (congrArg ((X.map (vertexHom k'.unop v).op).app (op ⦋0⦌))
    (NatTrans.naturality_apply (X.map f) (SimplexCategory.const ⦋0⦌ m.unop j).op x).symm).trans
      (congrArg (fun α => α.app (op ⦋0⦌)
        ((X.obj k).map (SimplexCategory.const ⦋0⦌ m.unop j).op x))
          (X.map_comp f (vertexHom k'.unop v).op)).symm

/-- An object is its own vertex. -/
theorem vertex_obj (x : X.Obj) (v : (i : Fin n) → Fin 1) (j : Fin 1) :
    vertex (k := op (zeroIndex n)) (m := op ⦋0⦌) x v j = x := by
  have h₁ : vertexHom (zeroIndex n) v = 𝟙 _ := funext fun i => Subsingleton.elim _ _
  have h₂ : SimplexCategory.const ⦋0⦌ ⦋0⦌ j = 𝟙 _ := Subsingleton.elim _ _
  have e : (X.obj (op (zeroIndex n))).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ j).op x = x := by
    rw [h₂]
    exact ConcreteCategory.congr_hom ((X.obj (op (zeroIndex n))).map_id (op ⦋0⦌)) x
  exact (congrArg ((X.map (vertexHom (zeroIndex n) v).op).app (op ⦋0⦌)) e).trans
    ((congrArg (fun f => (X.map (Quiver.Hom.op f)).app (op ⦋0⦌) x) h₁).trans
      (congrArg (fun α => α.app (op ⦋0⦌) x) (X.map_id _)))

/-- A map to a codiscrete space is given by the images of the vertices. -/
theorem app_app_apply (F : X ⟶ codiscrete n S) (x : (X.obj k).obj m)
    (v : (i : Fin n) → Fin ((k.unop i).len + 1)) (j : Fin (m.unop.len + 1)) :
    (F.app k).app m x v j = objMap F (vertex x v j) 0 0 := by
  have h₁ := congrArg (fun α => α.app (op ⦋0⦌) ((X.obj k).map
    (SimplexCategory.const ⦋0⦌ m.unop j).op x)) (F.naturality (vertexHom k.unop v).op)
  have h₂ := NatTrans.naturality_apply (F.app k) (SimplexCategory.const ⦋0⦌ m.unop j).op x
  exact (congrFun (congrFun (h₁.trans (congrArg
    (((codiscrete n S).map (vertexHom k.unop v).op).app (op ⦋0⦌)) h₂)) 0) 0).symm

/-- Every function on objects comes from exactly one map to a codiscrete space. -/
theorem existsUnique_objMap_eq (c : X.Obj → (codiscrete n S).Obj) :
    ∃! F : X ⟶ codiscrete n S, ∀ x, objMap F x = c x := by
  refine ⟨
    { app k := { app m := ↾fun x v j => c (vertex x v j) 0 0
                 naturality m m' f := ?_ }
      naturality k k' f := ?_ }, ?_, ?_⟩
  · ext x
    exact funext fun v => funext fun j => congrArg (fun y => c y 0 0) (vertex_map f x v j)
  · ext m x
    exact funext fun v => funext fun j => congrArg (fun y => c y 0 0) (vertex_map_app f x v j)
  · exact fun x => funext fun v => funext fun j =>
      (congrArg (fun y => c y 0 0) (vertex_obj x v j)).trans (obj_apply (c x) v j).symm
  · intro F hF
    ext k m x
    exact funext fun v => funext fun j => (app_app_apply F x v j).trans
      (congrFun (congrFun (hF (vertex x v j)) 0) 0)

end Universal

section Arrows

/-- There is exactly one chain through given objects, in particular exactly one arrow between two
objects. -/
theorem nonempty_unique_chain {a : ℕ} (x : Fin (a + 1) → (codiscrete (n + 1) S).Obj) :
    Nonempty (Unique (chainSpace (codiscrete (n + 1) S) x).Obj) := by
  refine ⟨⟨⟨⟨fun v _ => x (v 0) 0 0, (mem_level_zero_iff _ _ _).2 fun i => ?_⟩⟩, fun s => ?_⟩⟩
  · exact funext fun v => funext fun j => (obj_apply (x i) _ j).symm
  · refine Subtype.ext (funext fun v => funext fun j => ?_)
    have h := congrFun (congrFun ((mem_level_zero_iff _ _ _).1 s.2 (v 0)) 0) j
    refine Eq.trans (congrArg (fun w => s.1 w j) (funext (Fin.cases rfl fun l => ?_)))
      (h.trans (obj_apply (x (v 0)) _ _))
    exact Subsingleton.elim (α := Fin 1) _ _

variable {x y : (codiscrete (n + 1) S).Obj}

/-- Two arrows in opposite directions have the identity as a composition. -/
theorem nonempty_composition (f : (mappingSpace _ x y).Obj) (g : (mappingSpace _ y x).Obj) :
    Nonempty (Composition f g (mappingSpace.id _ x)) := by
  obtain ⟨k⟩ := nonempty_unique_chain ![x, y, x]
  obtain ⟨h₁⟩ := nonempty_unique_chain ![x, y]
  obtain ⟨h₂⟩ := nonempty_unique_chain ![y, x]
  obtain ⟨h₃⟩ := nonempty_unique_chain ![x, x]
  exact ⟨k.default, h₁.instSubsingleton.elim _ _, h₂.instSubsingleton.elim _ _,
    h₃.instSubsingleton.elim _ _⟩

/-- All arrows are invertible. -/
theorem isIso_arrowClass (f : (mappingSpace (codiscrete (n + 1) S) x y).Obj) :
    IsIso (arrowClass f) := by
  obtain ⟨g⟩ := nonempty_unique_chain ![y, x]
  obtain ⟨h⟩ := nonempty_composition f g.default
  obtain ⟨h'⟩ := nonempty_composition g.default f
  exact ⟨arrowClass g.default, h.arrowClass_comp.trans (arrowClass_id x),
    h'.arrowClass_comp.trans (arrowClass_id y)⟩

end Arrows

section Levels

/-- Every level is the nerve of a codiscrete category. -/
def levelIso (k : (Fin n → SimplexCategory)ᵒᵖ) : (codiscrete n S).obj k ≅
    nerve (Codiscrete (((i : Fin n) → Fin ((k.unop i).len + 1)) → S)) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun s := Codiscrete.functor fun j v => s v j
      invFun F v j := Codiscrete.invFunctor F j v
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ => rfl

/-- On a nonempty set the levels are contractible. -/
theorem isWeakEquivalence_toPoint [Nonempty S] (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toPoint (codiscrete n S)).app k) := by
  have h (K : SSet.{u}) : Subsingleton (K ⟶ nerve (Codiscrete PUnit.{u + 1})) :=
    ⟨fun f g => by ext⟩
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (nerve (Codiscrete PUnit.{u + 1}))) :=
    ⟨SSet.const (nerveEquiv.symm (Codiscrete.mk PUnit.unit)), Subsingleton.elim _ _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ((isWeakEquivalence_of_isIso (levelIso k).hom).comp
    (isWeakEquivalence_nerveMap_functorOfFun fun _ => PUnit.unit.{u + 1})).comp
      (isWeakEquivalence_of_isIso (SSet.stdSimplex.isTerminalObj₀.from _))

/-- On a nonempty set the codiscrete space is a complete n-fold Segal space. -/
theorem isCompleteNFoldSegal [Nonempty S] : IsCompleteNFoldSegal (codiscrete n S) :=
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence (toPoint _) isWeakEquivalence_toPoint
    (fun k => have := kanComplex_nerve_codiscrete (((i : Fin n) → Fin ((k.unop i).len + 1)) → S)
      kanComplex_of_isIso (levelIso k).hom)
    fun _ => kanComplex_stdSimplex_zero).2 (isCompleteNFoldSegal_const_point n)

end Levels

section ClassifyingDiagram

/-- A multi-index with one entry and a vertex of it. -/
abbrev single {k : Fin 1 → SimplexCategory} (a : Fin ((k 0).len + 1)) (i : Fin 1) :
    Fin ((k i).len + 1) :=
  Fin.cases (motive := fun i => Fin ((k i).len + 1)) a (fun i => i.elim0) i

/-- A family with one entry is given by this entry. -/
theorem single_zero {k : Fin 1 → SimplexCategory} (v : (i : Fin 1) → Fin ((k i).len + 1)) :
    single (v 0) = v :=
  funext (Fin.forall_fin_one.2 rfl)

/-- The chain of isomorphisms between chains of arrows of a codiscrete category that is given by
the objects. -/
def chain {a b : ℕ} (s : Fin (a + 1) → Fin (b + 1) → S) :
    ComposableArrows (WideSubcategory
      ((MorphismProperty.isomorphisms (Codiscrete S)).functorCategory (Fin (a + 1)))) b where
  obj j := ⟨Codiscrete.functor fun i => s i j⟩
  map _ := ⟨Codiscrete.natTrans, fun _ => ⟨⟨⟩, rfl, rfl⟩⟩

variable (S) in
/-- For `n = 1` the codiscrete space is the classifying diagram of the codiscrete category. -/
theorem nonempty_iso_classifyingDiagram :
    Nonempty (codiscrete 1 S ≅ ofSimplicial.obj (classifyingDiagram (Codiscrete S))) :=
  ⟨NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun s := chain fun a => s (single a)
      invFun (F : ComposableArrows _ _) v j := ((F.obj j).obj.obj (v 0)).as
      left_inv s := funext fun v => congrArg s (single_zero v)
      right_inv _ := rfl }) fun _ => rfl) fun f => by
    ext m s
    exact congrArg chain (funext fun a => congrArg s
      (single_zero fun i => (f.unop i).toOrderHom (single a i)).symm)⟩

end ClassifyingDiagram

end Published3.SegalSpace.CodiscreteSanity
