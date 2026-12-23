/-
Tests for the parts of a functor to the Burnside category.
-/
import Canon.Published3.Burnside.Subfunctor
import Canon.Lemmas.Burnside.CubeArrowFunctor
import Canon.Lemmas.Burnside.LaxIso
import Canon.Lemmas.Burnside.PointFunctor
import Canon.Lemmas.Links3.Burnside.MarkedGenerators
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronFaces
import Canon.StatementNotions.FlowCategory

/-!
# Tests for subfunctors and quotients of a functor to the Burnside category

* In an ordered set with morphisms that lead down, downward closed subcategories are lower sets. The
  objects that do not lie in a downward closed subcategory are closed against the direction of the
  morphisms.
* In the flow category of a functor on the cube, downward closed subsets contain all objects to
  which a space of morphisms leads that is not empty.
* Examples: on the cube of dimension one the elements over `0` are downward closed, those over `1`
  are not; on any cube, a set of vertices is downward closed or interval closed for the functor with
  one element at every vertex exactly if it is so for the order of the cube.
* The reduced Khovanov functor of a link diagram with a marked arc is a restriction.
* Interval closed subsets are the differences of downward closed ones.
* The sets, the correspondences and the composition of a restriction are those of the functor on the
  chosen elements, and the restriction to all the elements is the functor.
-/

namespace Published3.BurnsideFunctor.Sanity

universe v₁ u₁ u

open CategoryTheory Burnside

/-- **Lower sets.** An ordered set is a category with a morphism from `x` to `y` if `y ≤ x`. Its
downward closed full subcategories are the lower sets. -/
theorem isDownwardClosed_iff_isLowerSet {α : Type u} [Preorder α] (S : Set α) :
    IsDownwardClosed (C := αᵒᵈ) (fun x => OrderDual.ofDual x ∈ S) ↔ IsLowerSet S :=
  ⟨fun h _ _ hab => h ⟨homOfLE (OrderDual.toDual_le_toDual.2 hab)⟩, fun h _ _ ⟨f⟩ => h (leOfHom f)⟩

/-- **Complements.** The objects of a full subcategory are downward closed exactly if the other
objects are downward closed in the opposite category. -/
theorem isDownwardClosed_compl_iff {C : Type u₁} [Category.{v₁} C] (P : ObjectProperty C) :
    IsDownwardClosed (C := Cᵒᵖ) (fun x => ¬ P x.unop) ↔ IsDownwardClosed P :=
  ⟨fun h x y ⟨f⟩ hx => by_contra fun hy => h (x := .op y) (y := .op x) ⟨f.op⟩ hy hx,
    fun h _ _ ⟨f⟩ hx hy => hx (h ⟨f.unop⟩ hy)⟩

/-- **Flow categories.** Subsets of the sets of a functor on the cube are downward closed exactly if
they contain, with an object `x` of the flow category of the functor, all objects `y` for which the
space of morphisms from `x` to `y` is not empty. -/
theorem isDownwardClosed_iff_flowCategory {n : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
    {P : ∀ v : Cube n, Set (F.obj ⟨v⟩).carrier} :
    IsDownwardClosed (elementsIn F P) ↔ ∀ x y : StatementNotions.FlowCategory F,
      Nonempty (StatementNotions.FlowCategory.homSpace x y) → x.element ∈ P x.vertex →
        y.element ∈ P y.vertex := by
  rw [isDownwardClosed_elementsIn_iff]
  refine ⟨fun h x y ⟨⟨⟨f, a, hx, hy⟩, _⟩⟩ hP => ?_, fun h x y f a ha => ?_⟩
  · exact hy ▸ h f a (hx.symm ▸ hP)
  · exact h ⟨x, _⟩ ⟨y, _⟩
      ⟨⟨⟨f, a, rfl, rfl⟩, _, StatementNotions.KhovanovFlow.faceCenter_mem (Finset.empty_subset _)⟩⟩ ha

section Examples

/-- Example. On the cube `2^1`, with the correspondence `A` on the morphism `1 ⟶ 0`, the elements
over the vertex `0` are downward closed. -/
theorem isDownwardClosed_zero {X Y : FiniteSet.{u}} (A : X ⟶ Y) :
    IsDownwardClosed (elementsIn (cubeArrowFunctor A) fun v => {_x | v.vertex 0 = false}) := by
  rw [isDownwardClosed_elementsIn_iff]
  intro v w f a ha
  have h := f.down.down 0
  have hv : v.vertex 0 = false := ha
  rw [hv] at h
  exact Bool.eq_false_of_le_false h

/-- Non-example. If `A` has an element, the elements over the vertex `1` are not downward closed. -/
theorem not_isDownwardClosed_one {X Y : FiniteSet.{u}} (A : X ⟶ Y) (a : A.carrier) :
    ¬ IsDownwardClosed (elementsIn (cubeArrowFunctor A) fun v => {_x | v.vertex 0 = true}) := by
  rw [isDownwardClosed_elementsIn_iff]
  intro h
  have f : (⟨fun _ => true⟩ : Cube 1) ⟶ ⟨fun _ => false⟩ := ⟨⟨fun _ => Bool.false_le _⟩⟩
  have e := cubeArrowFunctor_map A f.toLoc
  exact Bool.false_ne_true (h f (cast (congrArg Correspondence.carrier e.symm) a) rfl)

/-- For the functor with one element at every vertex of the cube, downward closed subsets are sets
of vertices that contain, with a vertex, all vertices to which a morphism leads. -/
theorem isDownwardClosed_point_iff {n : ℕ} (S : Set (Cube n)) :
    IsDownwardClosed (elementsIn (cubePointFunctor.{u} n) fun v => {_x | v ∈ S}) ↔
      ∀ v w : Cube n, (v ⟶ w) → v ∈ S → w ∈ S :=
  isDownwardClosed_elementsIn_iff.trans
    ⟨fun h _ _ f hv => h f (cast (congrArg Correspondence.carrier
      (cubePointFunctor_map f.toLoc).symm) PUnit.unit) hv, fun h _ _ f _ hv => h _ _ f hv⟩

/-- For the functor with one element at every vertex of the cube, interval closed subsets are the
convex sets of vertices. -/
theorem isIntervalClosed_point_iff {n : ℕ} (S : Set (Cube n)) :
    IsIntervalClosed (cubePointFunctor.{u} n) (fun v => {_x | v ∈ S}) ↔
      ∀ u v w : Cube n, (u ⟶ v) → (v ⟶ w) → u ∈ S → w ∈ S → v ∈ S :=
  ⟨fun h _ _ _ f g hu hw => h f g
    (cast (congrArg Correspondence.carrier (cubePointFunctor_map f.toLoc).symm) PUnit.unit)
    (cast (congrArg Correspondence.carrier (cubePointFunctor_map g.toLoc).symm) PUnit.unit)
    rfl hu hw, fun h _ _ _ f g _ _ _ hu hw => h _ _ _ f g hu hw⟩

/-- Non-example. The two opposite vertices `11` and `00` of the square are not interval closed. -/
theorem not_isIntervalClosed_opposite :
    ¬ IsIntervalClosed (cubePointFunctor.{u} 2) fun v => {_x | v.vertex 0 = v.vertex 1} := by
  intro h
  have h' := (isIntervalClosed_point_iff.{u} {v : Cube 2 | v.vertex 0 = v.vertex 1}).1 h
    ⟨fun _ => true⟩ ⟨fun i => i = 0⟩ ⟨fun _ => false⟩ ⟨⟨fun _ => Bool.le_true _⟩⟩
    ⟨⟨fun _ => Bool.false_le _⟩⟩ rfl rfl
  exact absurd h' (by decide)

open Diagram KhovanovB in
/-- **The reduced Khovanov functor.** For a Khovanov functor `F` of a diagram with a marked arc `p`
there are downward closed subsets, the restriction to which has at each vertex of the cube the
Khovanov generators that label the circle through `p` by `x₊`. -/
theorem exists_restriction_marked {D : PD} {o : D.Orientation} {J : Set ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
    (hF : IsBurnsideFunctor D o J F) (p : D.Edge) :
    ∃ (P : ∀ v, Set (F.obj ⟨v⟩).carrier) (hP : IsDownwardClosed (elementsIn F P)), ∀ s : D.State,
      Nonempty (((restriction F P hP.isIntervalClosed).obj ⟨⟨s⟩⟩).carrier ≃
        {l : D.Circle s → Bool // (EnhancedState.mk s l).qDegree +
          (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J ∧
              l (D.circleOf s p) = false}) := by
  obtain ⟨e, he⟩ := exists_isDownwardClosed_marked hF p
  refine ⟨_, he, fun s => ⟨?_⟩⟩
  exact ((e s).subtypeEquiv fun _ => Iff.rfl).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun l => l (D.circleOf s p) = false)

end Examples

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}
  {P : ∀ c : C, Set (F.obj ⟨c⟩).carrier}

/-- **Interval closed subsets are the differences of downward closed subsets**, as the cells of a
subquotient complex are the differences of the cells of two subcomplexes. -/
theorem isIntervalClosed_iff :
    IsIntervalClosed F P ↔ ∃ D U : ∀ c : C, Set (F.obj ⟨c⟩).carrier,
      IsDownwardClosed (elementsIn F D) ∧ IsDownwardClosed (elementsIn F U) ∧
        ∀ c, P c = D c \ U c := by
  simp only [isDownwardClosed_elementsIn_iff]
  constructor
  · intro h
    let D : ∀ c : C, Set (F.obj ⟨c⟩).carrier := fun c => {y | y ∈ P c ∨
      ∃ (x : C) (f : x ⟶ c) (a : (F.map f.toLoc).carrier),
        (F.map f.toLoc).source a ∈ P x ∧ (F.map f.toLoc).target a = y}
    have hD ⦃y z : C⦄ (g : y ⟶ z) (b : (F.map g.toLoc).carrier) :
        (F.map g.toLoc).source b ∈ D y → (F.map g.toLoc).target b ∈ D z := by
      rintro (hb | ⟨x, f, a, ha, hab⟩)
      · exact Or.inr ⟨y, g, b, hb, rfl⟩
      · refine Or.inr ⟨x, f ≫ g, (F.mapComp f.toLoc g.toLoc).toEquiv ⟨(b, a), hab⟩, ?_, ?_⟩
        · exact ((F.mapComp f.toLoc g.toLoc).source_comm ⟨(b, a), hab⟩).symm ▸ ha
        · exact (F.mapComp f.toLoc g.toLoc).target_comm ⟨(b, a), hab⟩
    refine ⟨D, fun c => D c \ P c, hD, fun y z g b hb => ⟨hD g b hb.1, fun hz => ?_⟩, fun c => ?_⟩
    · obtain ⟨hb' | ⟨x, f, a, ha, hab⟩, hbP⟩ := hb
      · exact hbP hb'
      · exact hbP (hab ▸ h f g a b hab ha hz)
    · ext y
      exact ⟨fun hy => ⟨Or.inl hy, fun hy' => hy'.2 hy⟩,
        fun hy => by_contra fun hyP => hy.2 ⟨hy.1, hyP⟩⟩
  · rintro ⟨D, U, hD, hU, hP⟩ x y z f g a b hab ha hb
    rw [hP] at ha hb ⊢
    exact ⟨hD f a ha.1, fun hy => hb.2 (hU g b (hab ▸ hy))⟩

/-- **The data of a restriction.** The finite set at an object consists of the chosen elements, the
correspondence of a morphism of the elements of the correspondence of `F` with chosen source and
target, and two composable elements have the composite that they have in `F`. -/
theorem exists_restriction_equiv (hP : IsIntervalClosed F P) :
    ∃ (e : ∀ c : C, ((restriction F P hP).obj ⟨c⟩).carrier ≃ P c)
      (e' : ∀ {x y : C} (f : x ⟶ y), ((restriction F P hP).map f.toLoc).carrier ≃
        {a : (F.map f.toLoc).carrier //
          (F.map f.toLoc).source a ∈ P x ∧ (F.map f.toLoc).target a ∈ P y}),
      (∀ {x y : C} (f : x ⟶ y) (a : ((restriction F P hP).map f.toLoc).carrier),
        (e x (((restriction F P hP).map f.toLoc).source a)).1 =
            (F.map f.toLoc).source (e' f a).1 ∧
          (e y (((restriction F P hP).map f.toLoc).target a)).1 =
            (F.map f.toLoc).target (e' f a).1) ∧
      ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (b : ((restriction F P hP).map g.toLoc).carrier)
        (a : ((restriction F P hP).map f.toLoc).carrier)
        (h : ((restriction F P hP).map f.toLoc).target a =
          ((restriction F P hP).map g.toLoc).source b)
        (h' : (F.map f.toLoc).target (e' f a).1 = (F.map g.toLoc).source (e' g b).1),
        (e' (f ≫ g) ((compHom (restriction F P hP) f g (f ≫ g) rfl).toEquiv ⟨(b, a), h⟩)).1 =
          (compHom F f g (f ≫ g) rfl).toEquiv ⟨((e' g b).1, (e' f a).1), h'⟩ :=
  ⟨fun _ => Equiv.refl _, fun _ => Equiv.refl _, fun _ _ => ⟨rfl, rfl⟩,
    fun f g b a h _ => restrict_compHom_val hP f g (f ≫ g) rfl ⟨(b, a), h⟩⟩

/-- The restriction to all the elements is isomorphic to the functor. -/
theorem nonempty_laxIso_restriction_univ (h : IsIntervalClosed F fun _ => Set.univ) :
    Nonempty (LaxIso (restriction F (fun _ => Set.univ) h) F) :=
  ⟨{ obj := fun _ => Equiv.subtypeUnivEquiv fun _ => Set.mem_univ _
     map := fun _ => Equiv.subtypeUnivEquiv fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
     source_map := fun _ _ => rfl
     target_map := fun _ _ => rfl
     map_comp := fun f g p => restrict_compHom_val h f g (f ≫ g) rfl p }⟩

end Published3.BurnsideFunctor.Sanity
