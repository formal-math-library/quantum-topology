/-
Tests for the functors of equivariant objects that equivariant functors induce.
-/
import Canon.Published2.EquivariantFunctor.InducedFunctor
import Canon.Published2.EquivariantFunctor.ObjectMap.Sanity

/-!
# Tests for `Published2.EquivariantFunctor.equivariantization`

* The induced functor lies over the given one; the induced natural transformations compose.
* A fully faithful functor induces a fully faithful functor.
* Example: equivariant objects that are characters of the group.
-/

namespace Published2.EquivariantizationSanity

open CategoryTheory TensorCat EquivariantFunctor

universe w v v' u u'

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {T : CategoryGroupAction G C} {T' : CategoryGroupAction G D}

/-- The functor between equivariantizations lies over the underlying functor. -/
theorem equivariantization_comp_forget (F : EquivariantFunctor T T') :
    F.equivariantization ⋙ EquivariantObject.forget T' = EquivariantObject.forget T ⋙ F.functor :=
  rfl

/-- A fully faithful equivariant functor induces a fully faithful functor. -/
theorem nonempty_fullyFaithful_equivariantization (F : EquivariantFunctor T T')
    (h : F.functor.FullyFaithful) : Nonempty F.equivariantization.FullyFaithful := by
  have key {X Y : EquivariantObject T} (f : F.mapObj X ⟶ F.mapObj Y) (φ : X.obj ⟶ Y.obj)
      (hφ : F.functor.map φ = f.hom) (g : G) :
      (X.u g).hom ≫ φ = (T.F g).map φ ≫ (Y.u g).hom := by
    apply h.map_injective
    have h₁ := f.comm g
    have h₂ := (F.iso g).inv.naturality φ
    simp only [Functor.comp_map] at h₂
    simp only [EquivariantFunctor.mapObj, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
      Functor.mapIso_hom, Category.assoc, ← hφ] at h₁
    rw [Functor.map_comp, Functor.map_comp, ← cancel_epi ((F.iso g).inv.app X.obj), h₁,
      reassoc_of% h₂]
  exact ⟨{ preimage := fun f => ⟨h.preimage f.hom, key f _ (h.map_preimage f.hom)⟩
           map_preimage := fun f => EquivariantObject.hom_ext (h.map_preimage f.hom)
           preimage_map := fun f => EquivariantObject.hom_ext (h.preimage_map f.hom) }⟩

/-- The identity morphism of an equivariant functor induces the identity. -/
theorem equivariantizationMap_id (F : EquivariantFunctor T T') :
    EquivariantFunctor.equivariantizationMap (𝟙 F) = 𝟙 F.equivariantization :=
  rfl

/-- The composite of two morphisms of equivariant functors induces the composite. -/
theorem equivariantizationMap_comp {F F' F'' : EquivariantFunctor T T'} (τ : F ⟶ F')
    (τ' : F' ⟶ F'') : EquivariantFunctor.equivariantizationMap (τ ≫ τ') =
      EquivariantFunctor.equivariantizationMap τ ≫ EquivariantFunctor.equivariantizationMap τ' :=
  rfl

end General

/-- The equivariant objects of two characters have a morphism between their images only if the
characters are equal. -/
theorem nonempty_hom_equivariantization_charObj_iff {G : Type w} [Group G] {A : Type u}
    [CommGroup A] (c c' c'' : G →* A) :
    Nonempty ((ofHom c).equivariantization.obj (charObj c') ⟶
      (ofHom c).equivariantization.obj (charObj c'')) ↔ c' = c'' := by
  refine ⟨fun ⟨f⟩ => MonoidHom.ext fun g => ?_, ?_⟩
  · have h : (show A from f.hom) * (c' g * (c g)⁻¹) = c'' g * (c g)⁻¹ * (show A from f.hom) :=
      f.comm g
    rwa [mul_comm, mul_left_inj, mul_left_inj] at h
  · rintro rfl
    exact ⟨𝟙 _⟩

end Published2.EquivariantizationSanity
