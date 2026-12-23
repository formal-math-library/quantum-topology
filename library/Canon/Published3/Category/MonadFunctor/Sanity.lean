/-
Tests for functors with an action of a monad.
-/
import Canon.Lemmas.Links3.Category.WriterMonad
import Canon.Published3.Category.MonadFunctor
import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# Tests for `Published3.MonadFunctor`

* The monad `X ↦ A × X` of a monoid `A` acts on a functor only if `A` acts on it from the right; the
  right actions of `A` on a set `S` are the actions of this monad on the functor `X ↦ S × X`.
* A functor with an action of a monad is the restriction of a functor on the Kleisli category, the
  category of free algebras.
* The monad acts on itself; this action comes from the adjunction with its algebras.
* Natural transformations of the functor `G` give morphisms of the actions on `X ↦ G (L X)`.  The
  other natural transformations need not be morphisms.
-/

namespace Published3.MonadFunctorSanity

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
  [Category.{v₃} E] {T : Monad C}

section Writer

variable {A : Type} [Monoid A]

/-- **The elements of the monoid act from the right**: `a * b` acts as first `a`, then `b`. -/
theorem act_mul (M : MonadFunctor (writerMonad A) D) (a b : A) (X : Type) :
    M.F.map (pairWith (a * b) X) ≫ M.act.app X =
      (M.F.map (pairWith a X) ≫ M.act.app X) ≫ M.F.map (pairWith b X) ≫ M.act.app X := by
  have h1 : M.F.map ((writerMonad A).map (pairWith b X)) ≫ M.act.app _ =
      M.act.app X ≫ M.F.map (pairWith b X) := M.act.naturality (pairWith b X)
  have h2 : pairWith (a * b) X =
      pairWith a X ≫ (writerMonad A).map (pairWith b X) ≫ (writerMonad A).μ.app X := rfl
  rw [Category.assoc, ← reassoc_of% h1, ← M.assoc, h2, M.F.map_comp, M.F.map_comp]
  simp only [Category.assoc]

/-- **A right action of the monoid on a set** `S` **is an action of the monad on** `X ↦ S × X`. -/
theorem exists_prodFunctor {S : Type} (op : S → A → S) (h1 : ∀ s, op s 1 = s)
    (h2 : ∀ s a b, op s (a * b) = op (op s a) b) :
    ∃ M : MonadFunctor (writerMonad A) Type, M = prodModule op h1 h2 ∧ M.F = prodFunctor S :=
  ⟨prodModule op h1 h2, rfl, rfl⟩

/-- **A map of sets gives a morphism exactly if it is equivariant.** -/
theorem isMorphism_prodMap_iff {S S' : Type} {op : S → A → S} {op' : S' → A → S'} {h1 h2 h1' h2'}
    (f : S → S') :
    MonadFunctor.IsMorphism (prodModule op h1 h2) (prodModule op' h1' h2') (prodMap f) ↔
      ∀ s a, f (op s a) = op' (f s) a := by
  constructor
  · rintro ⟨g, hg⟩ s a
    have h : (prodModule op h1 h2).act.app Unit ≫ g.τ.app Unit =
        g.τ.app _ ≫ (prodModule op' h1' h2').act.app Unit := g.comm Unit
    rw [hg] at h
    let x : S × A × Unit := (s, a, ())
    exact congrArg Prod.fst (ConcreteCategory.congr_hom (C := Type) h x)
  · intro h
    refine ⟨{ τ := prodMap f, comm := fun X => ?_ }, rfl⟩
    ext p
    exact Prod.ext (h p.1 p.2.1) rfl

end Writer

/-- The functor on the Kleisli category given by an action of the monad. -/
def kleisliFunctor (M : MonadFunctor T D) : Kleisli T ⥤ D where
  obj X := M.F.obj X.of
  map {_ Y} f := M.F.map f.of ≫ M.act.app Y.of
  map_id X := M.unit X.of
  map_comp {X Y Z} f g := by
    have h1 : M.F.map (T.map g.of) ≫ M.act.app _ = M.act.app Y.of ≫ M.F.map g.of :=
      M.act.naturality g.of
    simp only [Category.assoc, Kleisli.category_comp_of, Functor.map_comp, M.assoc]
    rw [reassoc_of% h1]

open Kleisli.Adjunction in
variable (T) in
/-- The identity of `T X`, as a morphism from `T X` to `X` in the Kleisli category. -/
def kleisliCounit (X : C) : (toKleisli T).obj (T.obj X) ⟶ (toKleisli T).obj X :=
  Kleisli.Hom.mk (𝟙 (T.obj X))

open Kleisli.Adjunction in
/-- A functor on the Kleisli category gives an action of the monad. -/
def ofKleisli (G : Kleisli T ⥤ D) : MonadFunctor T D where
  F := toKleisli T ⋙ G
  act :=
    { app := fun X => G.map (kleisliCounit T X)
      naturality := fun X Y f => (G.map_comp _ _).symm.trans ((congrArg G.map (by
        ext
        change (T.map f ≫ T.η.app _) ≫ T.map (𝟙 _) ≫ T.μ.app Y =
          𝟙 _ ≫ T.map (f ≫ T.η.app Y) ≫ T.μ.app Y
        simp)).trans (G.map_comp _ _)) }
  unit X := (G.map_comp _ _).symm.trans ((congrArg G.map (by
    ext
    change (T.η.app X ≫ T.η.app _) ≫ T.map (𝟙 _) ≫ T.μ.app X = T.η.app X
    simp)).trans (G.map_id _))
  assoc X := (G.map_comp _ _).symm.trans ((congrArg G.map (by
    ext
    change (T.μ.app X ≫ T.η.app _) ≫ T.map (𝟙 _) ≫ T.μ.app X =
      𝟙 _ ≫ T.map (𝟙 _) ≫ T.μ.app X
    simp)).trans (G.map_comp _ _))

/-- **Functors on the Kleisli category are functors with an action of the monad.** -/
theorem kleisliFunctor_ofKleisli (G : Kleisli T ⥤ D) : kleisliFunctor (ofKleisli G) = G := by
  refine Functor.hext (fun X => rfl) fun X Y f => heq_of_eq ?_
  refine (G.map_comp _ _).symm.trans (congrArg G.map ?_)
  ext
  change (f.of ≫ T.η.app _) ≫ T.map (𝟙 _) ≫ T.μ.app Y.of = f.of
  simp

/-- **Every functor with an action is the restriction of a functor on the Kleisli category.** -/
theorem ofKleisli_kleisliFunctor (M : MonadFunctor T D) :
    Nonempty (ofKleisli (kleisliFunctor M) ≅ M) := by
  have h1 : ∀ {X Y : C} (f : X ⟶ Y), M.F.map (f ≫ T.η.app Y) ≫ M.act.app Y = M.F.map f :=
    fun f => by
      rw [M.F.map_comp, Category.assoc]
      exact (congrArg (M.F.map f ≫ ·) (M.unit _)).trans (Category.comp_id _)
  have h2 : ∀ X : C, M.F.map (𝟙 (T.obj X)) ≫ M.act.app X = M.act.app X := fun X =>
    (congrArg (· ≫ M.act.app X) (M.F.map_id _)).trans (Category.id_comp _)
  exact ⟨{
    hom :=
      { τ :=
          { app := fun X => 𝟙 (M.F.obj X)
            naturality := fun X Y f =>
              (Category.comp_id _).trans ((h1 f).trans (Category.id_comp _).symm) }
        comm := fun X => (Category.comp_id _).trans ((h2 X).trans (Category.id_comp _).symm) }
    inv :=
      { τ :=
          { app := fun X => 𝟙 (M.F.obj X)
            naturality := fun X Y f =>
              (Category.comp_id _).trans ((h1 f).symm.trans (Category.id_comp _).symm) }
        comm := fun X => (Category.comp_id _).trans ((h2 X).symm.trans (Category.id_comp _).symm) }
    hom_inv_id := Monad.RightModule.Hom.ext (NatTrans.ext (funext fun X => Category.comp_id _))
    inv_hom_id := Monad.RightModule.Hom.ext (NatTrans.ext (funext fun X => Category.comp_id _)) }⟩

/-- The action has a section, the value of the functor at the unit of the monad. -/
theorem isSplitEpi_act (M : MonadFunctor T D) (X : C) : IsSplitEpi (M.act.app X) :=
  ⟨⟨⟨M.F.map (T.η.app X), M.unit X⟩⟩⟩

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

/-- The action of the monad of an adjunction on its left adjoint corresponds to the identity. -/
theorem homEquiv_ofAdjunction_act (X : C) :
    adj.homEquiv _ _ ((MonadFunctor.ofAdjunction adj (𝟭 D)).act.app X) = 𝟙 (R.obj (L.obj X)) :=
  (adj.homEquiv_unit _ _ _).trans (adj.right_triangle_components (L.obj X))

/-- **The adjunction of a monad with its algebras gives the action of the monad on itself.** -/
theorem ofAdjunction_adj (T : Monad C) (X : C) :
    (MonadFunctor.ofAdjunction T.adj T.forget).act.app X = T.μ.app X := by
  change (T.adj.counit.app (T.free.obj X)).f = T.μ.app X
  simp
  rfl

/-- The functor in this action is the one of the monad. -/
theorem ofAdjunction_adj_functor (T : Monad C) :
    Nonempty ((MonadFunctor.ofAdjunction T.adj T.forget).F ≅ T.toFunctor) :=
  ⟨Iso.refl _⟩

/-- A natural transformation of functors on the target of the left adjoint gives a morphism. -/
theorem isMorphism_whiskerLeft {G G' : D ⥤ E} (ν : G ⟶ G') :
    (MonadFunctor.ofAdjunction adj G).IsMorphism (MonadFunctor.ofAdjunction adj G')
      (Functor.whiskerLeft L ν) :=
  ⟨{ τ := Functor.whiskerLeft L ν, comm := fun X => ν.naturality (adj.counit.app (L.obj X)) }, rfl⟩

end Published3.MonadFunctorSanity
