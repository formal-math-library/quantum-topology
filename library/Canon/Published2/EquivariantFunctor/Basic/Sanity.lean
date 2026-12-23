/-
Tests for the morphisms of equivariant functors.
-/
import Canon.Lemmas.TensorCat.EquivariantObject
import Canon.Published2.EquivariantFunctor.Basic
import Canon.Published2.EquivariantFunctor.Examples

/-!
# Tests for `Published2.EquivariantFunctor.Hom`

* Equivariant functors from a point are equivariant objects, with the same morphisms.
* The equivariant functors of different characters have no morphism between them.
* The inverse of an equivariant equivalence is an inverse up to isomorphisms of equivariant
  functors.
-/

namespace Published2.EquivariantFunctorSanity

open CategoryTheory TensorCat EquivariantFunctor

universe w v v' u u'

section Point

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] (T : CategoryGroupAction G C)

/-- The condition on the isomorphisms of an equivariant object, for the inverse isomorphisms. -/
theorem comm_symm_iff {X : C} (a : ∀ g, X ≅ (T.F g).obj X) (g h : G) :
    (T.γ g h).hom.app X ≫ (a (g * h)).inv = (T.F g).map (a h).inv ≫ (a g).inv ↔
      (a (g * h)).hom = (a g).hom ≫ (T.F g).map (a h).hom ≫ (T.γ g h).hom.app X := by
  rw [Iso.comp_inv_eq, Category.assoc, ← Functor.mapIso_inv, ← Functor.mapIso_hom,
    Iso.eq_inv_comp, Iso.eq_inv_comp, eq_comm]

/-- A square with two isomorphisms commutes exactly when the one of the inverses does. -/
theorem inv_comp_eq_iff {X Y X' Y' : C} (a : X ≅ X') (b : Y ≅ Y') (f : X ⟶ Y) (f' : X' ⟶ Y') :
    a.inv ≫ f = f' ≫ b.inv ↔ a.hom ≫ f' = f ≫ b.hom := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, eq_comm]

/-- The equivariant functors from the category with one object and one morphism, with the trivial
action, are the equivariant objects, with the same morphisms. -/
def pointEquivalence :
    EquivariantFunctor (CategoryGroupAction.trivial G (Discrete PUnit.{1})) T ≌
      EquivariantObject T where
  functor :=
    { obj := fun F =>
        { obj := F.functor.obj ⟨⟨⟩⟩
          u := fun g => ((F.iso g).app ⟨⟨⟩⟩).symm
          comm := fun g h => (comm_symm_iff T (fun g => (F.iso g).app ⟨⟨⟩⟩) g h).2
            ((Category.id_comp _).symm.trans
              ((congrArg (· ≫ _) (F.functor.map_id _).symm).trans (F.isEquivariant g h ⟨⟨⟩⟩))) }
      map := fun {F F'} τ => ⟨τ.natTrans.app ⟨⟨⟩⟩, fun g =>
        (inv_comp_eq_iff ((F.iso g).app ⟨⟨⟩⟩) ((F'.iso g).app ⟨⟨⟩⟩) _ _).2 (τ.comm g ⟨⟨⟩⟩)⟩
      map_id := fun F => rfl
      map_comp := fun τ τ' => rfl }
  inverse :=
    { obj := fun X =>
        { functor := Functor.fromPUnit X.obj
          iso := fun g => Discrete.natIso fun _ => (X.u g).symm
          isEquivariant := fun g h _ => (Category.id_comp _).trans
            ((comm_symm_iff T (fun g => (X.u g).symm) g h).1 (X.comm g h)) }
      map := fun {X Y} f => ⟨Discrete.natTrans fun _ => f.hom, fun g _ =>
        (inv_comp_eq_iff (X.u g).symm (Y.u g).symm _ _).1 (f.comm g)⟩
      map_id := fun X => rfl
      map_comp := fun f f' => rfl }
  unitIso := NatIso.ofComponents (fun F =>
    { hom := ⟨Discrete.natTrans fun _ => 𝟙 (F.functor.obj ⟨⟨⟩⟩), fun g X => by
        change (F.iso g).hom.app X ≫ (T.F g).map (𝟙 (F.functor.obj ⟨⟨⟩⟩)) =
          𝟙 (F.functor.obj ⟨⟨⟩⟩) ≫ (F.iso g).hom.app X
        exact (congrArg _ ((T.F g).map_id _)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)⟩
      inv := ⟨Discrete.natTrans fun _ => 𝟙 (F.functor.obj ⟨⟨⟩⟩), fun g X => by
        change (F.iso g).hom.app X ≫ (T.F g).map (𝟙 (F.functor.obj ⟨⟨⟩⟩)) =
          𝟙 (F.functor.obj ⟨⟨⟩⟩) ≫ (F.iso g).hom.app X
        exact (congrArg _ ((T.F g).map_id _)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)⟩
      hom_inv_id := EquivariantFunctor.Hom.ext
        (NatTrans.ext (funext fun _ => Category.comp_id (𝟙 (F.functor.obj ⟨⟨⟩⟩))))
      inv_hom_id := EquivariantFunctor.Hom.ext
        (NatTrans.ext (funext fun _ => Category.comp_id (𝟙 (F.functor.obj ⟨⟨⟩⟩)))) })
    fun {F F'} τ => by
      apply EquivariantFunctor.Hom.ext
      ext X
      change τ.natTrans.app ⟨⟨⟩⟩ ≫ 𝟙 (F'.functor.obj ⟨⟨⟩⟩) =
        𝟙 (F.functor.obj ⟨⟨⟩⟩) ≫ τ.natTrans.app ⟨⟨⟩⟩
      rw [Category.comp_id, Category.id_comp]
  counitIso := Iso.refl _
  functor_unitIso_comp F := EquivariantObject.hom_ext (Category.comp_id (𝟙 (F.functor.obj ⟨⟨⟩⟩)))

end Point

section Character

variable {G : Type w} [Group G] {A : Type u} [CommGroup A]

/-- The equivariant functors of two characters have a morphism between them only if the characters
are equal, although every element of `A` is a natural transformation between them. -/
theorem nonempty_hom_iff (c c' : G →* A) : Nonempty (ofHom c ⟶ ofHom c') ↔ c = c' := by
  refine ⟨fun ⟨τ⟩ => MonoidHom.ext fun g => ?_, ?_⟩
  · have h : τ.natTrans.app (SingleObj.star A) * c g = c' g * τ.natTrans.app (SingleObj.star A) :=
      τ.comm g (SingleObj.star A)
    rwa [mul_comm, mul_left_inj] at h
  · rintro rfl
    exact ⟨𝟙 _⟩

end Character

section Inverse

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {T : CategoryGroupAction G C} {T' : CategoryGroupAction G D}

/-- An isomorphism of equivariant functors from a natural isomorphism that commutes with the
isomorphisms of the two functors. -/
def isoMk {F F' : EquivariantFunctor T T'} (e : F.functor ≅ F'.functor)
    (h : ∀ (g : G) (X : C), (F.iso g).hom.app X ≫ (T'.F g).map (e.hom.app X) =
      e.hom.app ((T.F g).obj X) ≫ (F'.iso g).hom.app X) : F ≅ F' where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun g X => by
    rw [← cancel_epi (e.hom.app ((T.F g).obj X)), ← reassoc_of% h g X, ← Functor.map_comp]
    simp⟩
  hom_inv_id := EquivariantFunctor.Hom.ext e.hom_inv_id
  inv_hom_id := EquivariantFunctor.Hom.ext e.inv_hom_id

variable (e : C ≌ D) (s : ∀ g, T.F g ⋙ e.functor ≅ e.functor ⋙ T'.F g)
  (hs : IsEquivariant T T' e.functor s)

/-- The unit of an equivariant equivalence is an isomorphism of equivariant functors, from the
identity functor to the composite of the equivalence and its inverse. -/
theorem exists_unit : ∃ η : EquivariantFunctor.id T ≅
    EquivariantFunctor.comp ⟨e.functor, s, hs⟩ (EquivariantFunctor.inverse e s hs),
      η.hom.natTrans = e.unitIso.hom := by
  refine ⟨isoMk e.unitIso fun g X => e.functor.map_injective ?_, rfl⟩
  have h₁ := (s g).hom.naturality (e.unitIso.hom.app X)
  have h₂ := e.counitInv_app_functor X
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h₁
  simp only [EquivariantFunctor.comp, EquivariantFunctor.id, EquivariantFunctor.inverse]
  simp [EquivariantFunctor.map_inverseIso_hom_app, h₂, ← reassoc_of% h₁]

/-- The counit of an equivariant equivalence is an isomorphism of equivariant functors, from the
composite of the inverse and the equivalence to the identity functor. -/
theorem exists_counit : ∃ ε : EquivariantFunctor.comp (EquivariantFunctor.inverse e s hs)
    ⟨e.functor, s, hs⟩ ≅ EquivariantFunctor.id T', ε.hom.natTrans = e.counitIso.hom := by
  refine ⟨isoMk e.counitIso fun g Y => ?_, rfl⟩
  simp only [EquivariantFunctor.comp, EquivariantFunctor.id, EquivariantFunctor.inverse]
  simp [EquivariantFunctor.map_inverseIso_hom_app, ← Functor.map_comp]

end Inverse

end Published2.EquivariantFunctorSanity
