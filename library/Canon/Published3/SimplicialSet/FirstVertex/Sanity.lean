/-
Tests of the first vertex map.
-/
import Canon.Published3.SimplicialSet.FirstVertex
import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# Tests of the first vertex map

* The first vertex functor of a standard simplex gives the least vertex.  It has a left
  adjoint.
* A vertex of the nerve goes to the first vertex of the simplex.  For a standard simplex the map is
  the nerve of the first vertex functor.
* The map is natural, and it is the only natural map from the nerve of the category of elements.
-/

namespace Published3.FirstVertexSanity

open CategoryTheory Simplicial Opposite

universe u

/-- The value is the least vertex of the simplex. -/
theorem isLeast_firstVertexFunctor {m : ℕ} (x : (Δ[m] : SSet.{u}).Elements) :
    IsLeast (Set.range (SSet.stdSimplex.asOrderHom x.2)) ((firstVertexFunctor m).obj x) :=
  ⟨⟨0, rfl⟩, by
    rintro _ ⟨i, rfl⟩
    exact (SSet.stdSimplex.asOrderHom x.2).monotone (Fin.zero_le i)⟩

/-- Value.  The first vertex of the edge from `1` to `2` of a triangle is `1`. -/
theorem firstVertexFunctor_edge : (firstVertexFunctor 2).obj
    ⟨op ⦋1⦌, SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0)⟩ = 1 :=
  rfl

/-- The functor has a left adjoint, which sends `i` to the simplex with the vertices `i, …, m`. -/
theorem isRightAdjoint_firstVertexFunctor (m : ℕ) :
    (firstVertexFunctor.{u} m).IsRightAdjoint := by
  have (i : Fin (m + 1)) : Limits.HasInitial (StructuredArrow i (firstVertexFunctor.{u} m)) := by
    obtain ⟨i, hi⟩ := i
    let s : Fin (m - i + 1) →o Fin (m + 1) :=
      ⟨fun j => ⟨i + j, by omega⟩, fun a b h => Fin.mk_le_mk.2 (Nat.add_le_add_left h i)⟩
    have hs : Function.Injective s := fun a b h => Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))
    let A : StructuredArrow (⟨i, hi⟩ : Fin (m + 1)) (firstVertexFunctor.{u} m) :=
      StructuredArrow.mk (Y := ⟨op ⦋m - i⦌, SSet.stdSimplex.objMk s⟩) (homOfLE le_rfl)
    have h1 (B) : Nonempty (A ⟶ B) := by
      have hB (j) : i ≤ SSet.stdSimplex.asOrderHom B.right.2 j := (leOfHom B.hom).trans
        ((SSet.stdSimplex.asOrderHom B.right.2).monotone (Fin.zero_le j))
      refine ⟨StructuredArrow.homMk ⟨(SimplexCategory.mkHom ⟨fun j =>
        ⟨SSet.stdSimplex.asOrderHom B.right.2 j - i, by omega⟩, fun a b h =>
          Nat.sub_le_sub_right ((SSet.stdSimplex.asOrderHom B.right.2).monotone h) i⟩).op, ?_⟩
        (Subsingleton.elim _ _)⟩
      refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j => Fin.ext ?_)))
      exact Nat.add_sub_of_le (hB j)
    have h2 (B) : Subsingleton (A ⟶ B) := by
      refine ⟨fun f g => StructuredArrow.hom_ext _ _ (CategoryOfElements.ext _ _ _
        (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun j => hs ?_)))))⟩
      exact congrArg (fun y => SSet.stdSimplex.asOrderHom y j) (f.right.2.trans g.right.2.symm)
    exact Limits.hasInitial_of_unique A
  exact isRightAdjointOfStructuredArrowInitials _

variable {X Y : SSet.{u}}

/-- Value.  A simplex, as a vertex of the nerve, goes to its first vertex. -/
theorem firstVertexMap_mk₀ (x : X.Elements) :
    (firstVertexMap X).app (op ⦋0⦌) (ComposableArrows.mk₀ x) =
      X.map (SimplexCategory.const ⦋0⦌ x.1.unop 0).op x.2 :=
  congrArg (fun α => X.map α x.2) (congrArg Quiver.Hom.op
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) => rfl))))

/-- The first vertex map is natural. -/
theorem firstVertexMap_naturality (f : X ⟶ Y) :
    nerveMap (NatTrans.mapElements f) ≫ firstVertexMap Y = firstVertexMap X ≫ f := by
  ext n x
  exact (f.naturality_apply _ _).symm

/-- For the standard simplex it is the nerve of the first vertex functor. -/
theorem firstVertexMap_stdSimplex {m n : ℕ} (x : ComposableArrows (Δ[m] : SSet.{u}).Elements n)
    (i : Fin (n + 1)) :
    SSet.stdSimplex.asOrderHom ((firstVertexMap Δ[m]).app (op ⦋n⦌) x) i =
      (firstVertexFunctor m).obj (x.obj i) :=
  congrArg (fun y => SSet.stdSimplex.asOrderHom y 0) (x.map (homOfLE (Fin.zero_le i))).2

/-- Every chain of simplices of `X` comes from the simplices of a standard simplex. -/
theorem exists_lift {n : ℕ} (x : ComposableArrows X.Elements n) :
    ∃ (m : ℕ) (f : Δ[m] ⟶ X) (y : ComposableArrows (Δ[m] : SSet.{u}).Elements n),
      y ⋙ NatTrans.mapElements f = x := by
  let g (i : Fin (n + 1)) := (x.map (homOfLE (Fin.zero_le i))).1.unop
  refine ⟨(x.obj 0).1.unop.len, SSet.yonedaEquiv.symm (x.obj 0).2,
    { obj i := ⟨(x.obj i).1, SSet.stdSimplex.objEquiv.symm (g i)⟩
      map {i j} h := ⟨(x.map h).1, congrArg (fun f => SSet.stdSimplex.objEquiv.symm f.1.unop)
        (x.map_comp (homOfLE (Fin.zero_le i)) h).symm⟩
      map_id i := CategoryOfElements.ext _ _ _ (congrArg (·.1) (x.map_id i) :)
      map_comp h h' := CategoryOfElements.ext _ _ _ (congrArg (·.1) (x.map_comp h h') :) }, ?_⟩
  have key (s : ∀ i, X.obj (x.obj i).1) (hs : s = fun i => (x.obj i).2)
      (h0 : ∀ {i j} (h : i ⟶ j), X.map (x.map h).1 (s i) = s j) (h1) (h2) :
      ({ obj := fun i => ⟨(x.obj i).1, s i⟩
         map := fun h => ⟨(x.map h).1, h0 h⟩
         map_id := h1
         map_comp := h2 } : Fin (n + 1) ⥤ X.Elements) = x := by
    subst hs
    rfl
  exact key _ (funext fun i => (x.map (homOfLE (Fin.zero_le i))).2) _ _ _

/-- It is the only natural map from the nerve of the category of elements. -/
theorem eq_firstVertexMap (φ : ∀ X : SSet.{u}, nerve X.Elements ⟶ X)
    (h : ∀ {X Y : SSet.{u}} (f : X ⟶ Y),
      nerveMap (NatTrans.mapElements f) ≫ φ Y = φ X ≫ f) (X : SSet.{u}) :
    φ X = firstVertexMap X := by
  have h0 {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ} (x : ComposableArrows X.Elements n) :
      (φ Y).app (op ⦋n⦌) (x ⋙ NatTrans.mapElements f) = f.app _ ((φ X).app (op ⦋n⦌) x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (h f) (op ⦋n⦌)) x
  let v {m : ℕ} (x : (Δ[m] : SSet.{u}).Elements) : Fin (m + 1) :=
    SSet.stdSimplex.asOrderHom ((φ Δ[m]).app (op ⦋0⦌) (ComposableArrows.mk₀ x)) 0
  have h1 {m n : ℕ} (x : ComposableArrows (Δ[m] : SSet.{u}).Elements n) (i : Fin (n + 1)) :
      SSet.stdSimplex.asOrderHom ((φ Δ[m]).app (op ⦋n⦌) x) i = v (x.obj i) := by
    have h2 := ConcreteCategory.congr_hom
      ((φ Δ[m]).naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) x
    have h3 : ComposableArrows.mk₀ (x.obj i) =
      (nerve (Δ[m] : SSet.{u}).Elements).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x :=
        ComposableArrows.ext₀ rfl
    change _ = SSet.stdSimplex.asOrderHom ((φ Δ[m]).app (op ⦋0⦌) _) 0
    rw [h3]
    exact congrArg (fun y => SSet.stdSimplex.asOrderHom y 0) h2.symm
  have h2 {k m : ℕ} (g : ⦋k⦌ ⟶ ⦋m⦌) (x : (Δ[k] : SSet.{u}).Elements) :
      v ((NatTrans.mapElements (SSet.stdSimplex.map g)).obj x) = g.toOrderHom (v x) := by
    have h3 : ComposableArrows.mk₀ ((NatTrans.mapElements (SSet.stdSimplex.map g)).obj x) =
      ComposableArrows.mk₀ x ⋙ NatTrans.mapElements (SSet.stdSimplex.map g) :=
        ComposableArrows.ext₀ rfl
    change SSet.stdSimplex.asOrderHom ((φ Δ[m]).app (op ⦋0⦌) _) 0 = _
    rw [h3, h0]
    rfl
  have h3 (m : ℕ) : v ⟨op ⦋m⦌, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)⟩ = 0 := by
    let c := SimplexCategory.const ⦋0⦌ ⦋m⦌ 0
    let e (k : ℕ) : (Δ[k] : SSet.{u}).Elements := ⟨op ⦋k⦌, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)⟩
    let f : e m ⟶ (NatTrans.mapElements (SSet.stdSimplex.map c)).obj (e 0) := ⟨c.op, rfl⟩
    have h4 := (SSet.stdSimplex.asOrderHom ((φ Δ[m]).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f))).monotone (Fin.zero_le 1)
    rw [h1, h1] at h4
    exact Fin.le_zero_iff.1 (h4.trans (h2 c (e 0)).le)
  have h4 {m : ℕ} (x : (Δ[m] : SSet.{u}).Elements) : v x = (firstVertexFunctor m).obj x := by
    obtain ⟨⟨n⟩, y⟩ := x
    have h5 : y = SSet.stdSimplex.objEquiv.symm (𝟙 n ≫ SSet.stdSimplex.objEquiv y) := by
      rw [Category.id_comp, Equiv.symm_apply_apply]
    rw [h5]
    exact (h2 (SSet.stdSimplex.objEquiv y) ⟨op n, SSet.stdSimplex.objEquiv.symm (𝟙 _)⟩).trans
      (congrArg _ (h3 _))
  ext ⟨n⟩ x
  obtain ⟨m, f, y, rfl⟩ := exists_lift x
  refine (h0 f y).trans ((congrArg (f.app _) ?_).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (firstVertexMap_naturality f) (op n)) y).symm)
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j => ?_)))
  exact ((h1 y j).trans (h4 _)).trans (firstVertexMap_stdSimplex y j).symm

end Published3.FirstVertexSanity
