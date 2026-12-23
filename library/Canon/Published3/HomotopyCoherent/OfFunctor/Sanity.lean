/-
Tests for functors as homotopy coherent diagrams.
-/
import Canon.Published3.HomotopyCoherent.OfFunctor
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

/-!
# Tests for `Published3.CoherentFunctor.ofFunctor`

* In a category of simplicial objects, so for diagrams of simplicial sets too, every simplex of
  paths acts by the image of the arrow between its end points.
* The functor is given back by the maps that its homotopy coherent diagram assigns to the arrows.
* The homotopy coherent diagrams of functors are those whose homotopies are all constant, and the
  functor is unique.
* Restriction of a functor along another one is the composition of functors.
* The simplicial thickening of `0 ⟶ 1 ⟶ 2` is a homotopy coherent diagram with a homotopy that is
  not constant; so it does not come from a functor.
-/

namespace Published3.CoherentFunctorOfFunctorSanity

universe v u v' u' v'' u''

open CategoryTheory SimplicialCategory MonoidalCategory Simplicial CoherentFunctor

variable {P : Type u'} [Category.{v'} P]

/-- **Value in a category of simplicial objects**: a simplex of paths from `i` to `j` acts by the
image of the arrow from the object at `i` to the object at `j`. -/
theorem map_app {D : Type u} [Category.{v} D] (F : P ⥤ SimplicialObject D) {n : ℕ}
    (σ : ComposableArrows P n) {i j : ULift.{v} (Fin (n + 1))} (h : i.down ≤ j.down)
    {k l : SimplexCategoryᵒᵖ} (x : (thickeningPaths i j).obj k) (φ : k ⟶ l) :
    Functor.HomObj.app (((ofFunctor F).map σ i j).app k x) l φ =
      (F.map (σ.map (homOfLE h))).app l :=
  rfl

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The restriction of the homotopy coherent diagram of a functor `F` along a functor `G` is that of
the composite of `G` and `F`. -/
theorem restrict_ofFunctor {Q : Type u''} [Category.{v''} Q] (F : P ⥤ C) (G : Q ⥤ P) :
    (ofFunctor F).restrict G = ofFunctor (G ⋙ F) :=
  rfl

/-! ### Diagrams with constant homotopies -/

/-- All homotopies of the homotopy coherent diagram `D` are constant: for any two vertices of a
chain all paths between them have the same image. -/
def IsStrict (D : CoherentFunctor P C) : Prop :=
  ∀ ⦃n : ℕ⦄ (σ : ComposableArrows P n) ⦃i j : ULift.{v} (Fin (n + 1))⦄ ⦃k : SimplexCategoryᵒᵖ⦄
    (x y : (thickeningPaths i j).obj k), (D.map σ i j).app k x = (D.map σ i j).app k y

/-- The longest path between two vertices of a chain. -/
def longest {n : ℕ} (i j : ULift.{v} (Fin (n + 1))) (h : i.down ≤ j.down) :
    SimplicialThickening.mk i ⟶ .mk j where
  I := Set.Icc i j
  left := ⟨le_rfl, h⟩
  right := ⟨h, le_rfl⟩
  left_le _ hk := hk.1
  le_right _ hk := hk.2

/-- The map that a homotopy coherent diagram assigns to an arrow. -/
def arrow (D : CoherentFunctor P C) {p q : P} (f : p ⟶ q) : D.obj p ⟶ D.obj q :=
  (eHomEquiv SSet).symm (eHomEquiv SSet (longest (.up 0) (.up 1) zero_le_one) ≫
    D.map (ComposableArrows.mk₁ f) (.up 0) (.up 1))

/-- **The functor is given back** by its homotopy coherent diagram. -/
theorem arrow_ofFunctor (F : P ⥤ C) {p q : P} (f : p ⟶ q) :
    arrow (ofFunctor F) f = F.map f :=
  (Equiv.symm_apply_eq _).2 rfl

/-- In a diagram with constant homotopies every path acts by the map of an arrow. -/
theorem map_eq_of_isStrict {D : CoherentFunctor P C} (hD : IsStrict D) {n : ℕ}
    (σ : ComposableArrows P n) {i j : ULift.{v} (Fin (n + 1))} (h : i.down ≤ j.down)
    {k : SimplexCategoryᵒᵖ} (x : (thickeningPaths i j).obj k) :
    (D.map σ i j).app k x =
      (eHomEquiv SSet (arrow D (σ.map (homOfLE h)))).app k PUnit.unit := by
  let θ : Fin 2 →o Fin (n + 1) := ⟨![i.down, j.down], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have h1 : θ.monotone.functor ⋙ σ = ComposableArrows.mk₁ (σ.map (homOfLE h)) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    change _ = 𝟙 _ ≫ σ.map (homOfLE h) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl
  have h2 : D.map (θ.monotone.functor ⋙ σ) (.up 0) (.up 1) =
      D.map (ComposableArrows.mk₁ (σ.map (homOfLE h))) (.up 0) (.up 1) :=
    eq_of_heq (congr_arg_heq (fun τ => D.map τ (.up 0) (.up 1)) h1)
  have h3 : D.map (ComposableArrows.mk₁ (σ.map (homOfLE h))) (.up 0) (.up 1) =
      thickeningPaths.map θ.uliftMap (.up 0) (.up 1) ≫ D.map σ i j :=
    h2.symm.trans (D.map_reindex θ σ (.up 0) (.up 1))
  rw [arrow, Equiv.apply_symm_apply, h3]
  exact hD σ _ _

/-- A homotopy coherent diagram with constant homotopies as a functor. -/
def toFunctor {D : CoherentFunctor P C} (hD : IsStrict D) : P ⥤ C where
  obj := D.obj
  map f := arrow D f
  map_id p := by
    refine (eHomEquiv SSet).injective ((SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _
      fun u => ?_).trans (eHomEquiv_id SSet (D.obj p)).symm)
    have h := ConcreteCategory.congr_hom
      (congrArg (fun a => NatTrans.app a k) (D.map_id (ComposableArrows.mk₀ p) (.up 0))) u
    exact (map_eq_of_isStrict hD (ComposableArrows.mk₀ p) (le_refl (0 : Fin 1)) _).symm.trans h
  map_comp f g := by
    refine (eHomEquiv SSet).injective ((SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _
      fun u => ?_).trans (eHomEquiv_comp SSet (arrow D f) (arrow D g)).symm)
    let x : (thickeningPaths (ULift.up.{v} (0 : Fin 3)) (.up 1)).obj k :=
      (eHomEquiv SSet (longest _ _ (Fin.zero_le _))).app k u
    let y : (thickeningPaths (ULift.up.{v} (1 : Fin 3)) (.up 2)).obj k :=
      (eHomEquiv SSet (longest _ _ (Fin.le_last _))).app k u
    let z : (thickeningPaths (ULift.up.{v} (0 : Fin 3)) (.up 1) ⊗
      thickeningPaths (ULift.up.{v} (1 : Fin 3)) (.up 2)).obj k := (x, y)
    have h := ConcreteCategory.congr_hom (congrArg (fun a => NatTrans.app a k)
      (D.map_comp (ComposableArrows.mk₂ f g) (.up 0) (.up 1) (.up 2))) z
    refine (map_eq_of_isStrict hD (ComposableArrows.mk₂ f g) (i := .up 0) (j := .up 2)
      (Fin.zero_le _) _).symm.trans (h.trans (congrArg ((sHomComp _ _ _).app k) (Prod.ext ?_ ?_)))
    · exact map_eq_of_isStrict hD (ComposableArrows.mk₂ f g) (Fin.zero_le _) x
    · exact map_eq_of_isStrict hD (ComposableArrows.mk₂ f g) (Fin.le_last _) y

/-- Two homotopy coherent diagrams with the same objects, maps and homotopies are equal. -/
theorem eq_of_map {D E : CoherentFunctor P C} (h : D.obj = E.obj)
    (h' : ∀ {n : ℕ} (σ : ComposableArrows P n) i j, D.map σ i j ≍ E.map σ i j) : D = E := by
  obtain ⟨obj, map, _, _, _⟩ := D
  obtain ⟨obj', map', _, _, _⟩ := E
  obtain rfl : obj = obj' := h
  obtain rfl : @map = @map' := by
    funext n σ i j
    exact eq_of_heq (h' σ i j)
  rfl

/-- **Diagrams with constant homotopies**: a homotopy coherent diagram is that of a functor, and of
exactly one, if and only if all its homotopies are constant. -/
theorem existsUnique_ofFunctor_eq_iff (D : CoherentFunctor P C) :
    (∃! F, ofFunctor F = D) ↔ IsStrict D := by
  constructor
  · rintro ⟨F, rfl, -⟩ n σ i j k x y
    rfl
  · refine fun hD => ⟨toFunctor hD, eq_of_map rfl fun σ i j => heq_of_eq <|
      SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x =>
        (map_eq_of_isStrict hD σ (le_of_path x) x).symm, ?_⟩
    rintro F rfl
    exact Functor.hext (fun _ => rfl) fun p q f => heq_of_eq (arrow_ofFunctor F f).symm

/-! ### Examples in a simplicial thickening -/

/-- The functor from `0 ⟶ ⋯ ⟶ m` to its simplicial thickening that sends an arrow to the longest
path. -/
def intervals (m : ℕ) : Fin (m + 1) ⥤ SimplicialThickening (Fin (m + 1)) where
  obj := .mk
  map {i j} f :=
    { I := Set.Icc i j
      left := ⟨le_rfl, leOfHom f⟩
      right := ⟨leOfHom f, le_rfl⟩
      left_le := fun _ hk => hk.1
      le_right := fun _ hk => hk.2 }
  map_id i := SimplicialThickening.Path.ext (Set.Icc_self i)
  map_comp f g := SimplicialThickening.Path.ext
    (Set.Icc_union_Icc_eq_Icc (leOfHom f) (leOfHom g)).symm

/-- **Example**: the objects of the homotopy coherent diagram of this functor. -/
theorem obj_ofFunctor_intervals (i : Fin 3) : (ofFunctor (intervals 2)).obj i = .mk i :=
  rfl

/-- A chain of arrows of the linear order `{0, …, m}` as a monotone map. -/
def chainMap {n m : ℕ} (σ : ComposableArrows (Fin (m + 1)) n) :
    ULift.{0} (Fin (n + 1)) →o Fin (m + 1) where
  toFun i := σ.obj i.down
  monotone' _ _ h := leOfHom (σ.map (homOfLE (ULift.down_le.2 h)))

/-- The **universal homotopy coherent diagram** of shape `0 ⟶ ⋯ ⟶ m`: the objects are those of the
simplicial thickening of `{0, …, m}`, and a path goes to its image. -/
def universal (m : ℕ) : CoherentFunctor (Fin (m + 1)) (SimplicialThickening (Fin (m + 1))) where
  obj := .mk
  map σ i j := (SimplicialThickening.functor (chainMap σ)).map (.mk i) (.mk j)
  map_id σ i := (SimplicialThickening.functor (chainMap σ)).map_id (.mk i)
  map_comp σ i j k := (SimplicialThickening.functor (chainMap σ)).map_comp (.mk i) (.mk j) (.mk k)
  map_reindex θ σ i j := eq_of_heq (congr_arg_heq (fun G => G.map (.mk i) (.mk j))
    (SimplicialThickening.functor_comp θ.uliftMap (chainMap σ)))

/-- The path from `0` to `2` through the elements of `s`. -/
def path (s : Set (Fin 3)) (h0 : 0 ∈ s) (h2 : 2 ∈ s) :
    (thickeningPaths (ULift.up.{0} (0 : Fin 3)) (ULift.up 2)).obj (.op ⦋0⦌) :=
  (nerveEquiv (C := SimplicialThickening.mk (ULift.up.{0} (0 : Fin 3)) ⟶ .mk (ULift.up 2))).symm
    { I := ULift.down ⁻¹' s
      left := h0
      right := h2
      left_le := fun k _ => Fin.zero_le k.down
      le_right := fun k _ => Fin.le_last k.down }

/-- **Not every homotopy coherent diagram is that of a functor**: in the universal diagram of shape
`0 ⟶ 1 ⟶ 2` the map of `0 ⟶ 2` is homotopic to the composite of the two other maps, but different
from it. -/
theorem ofFunctor_ne_universal (F : Fin 3 ⥤ SimplicialThickening (Fin 3)) :
    ofFunctor F ≠ universal 2 := by
  intro h
  have h1 : IsStrict (universal 2) := h ▸ fun _ _ _ _ _ _ _ => rfl
  have h2 := congrArg SimplicialThickening.Path.I (congrArg nerveEquiv (h1 (𝟭 (Fin 3))
    (path Set.univ trivial trivial) (path {0, 2} (by simp) (by simp))))
  obtain ⟨a, ha, ha'⟩ := h2.subset (⟨.up 1, trivial, rfl⟩ :
    (1 : Fin 3) ∈ chainMap (𝟭 (Fin 3)) '' (ULift.down ⁻¹' Set.univ))
  have h3 : a.down ∈ ({0, 2} : Set (Fin 3)) := ha
  rw [show a.down = 1 from ha'] at h3
  simp at h3

end Published3.CoherentFunctorOfFunctorSanity
