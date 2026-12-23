/-
Tests for the monoidal functors between equivariantizations that equivariant monoidal functors
induce.
-/
import Canon.Published2.EquivariantFunctor.Monoidal
import Canon.TensorCat.Gauging.EquivariantFunctor
import Canon.TensorCat.GroupAction.Examples

/-!
# Tests for `Published2.EquivariantMonoidalFunctor`

* The functor of equivariantizations of a functor of braided `G`-crossed categories is the one it
  induces as an equivariant monoidal functor, with the same monoidal structure.
* The induced functor lies over the given one, as a monoidal functor.
-/

namespace Published2.EquivariantMonoidalSanity

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal

universe w w' v v' u u'

section Crossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}

/-- A functor of braided `G`-crossed categories is a monoidal functor that respects the actions. -/
def ofCrossed (F : BraidedGCrossed.Hom S S') : EquivariantMonoidalFunctor S.action S'.action where
  functor := F.functor
  iso := F.η
  isEquivariant g h X := (F.η_γ g h X).symm
  monoidal := F.monoidal
  isMonoidal := F.η_monoidal

/-- The functor of equivariantizations of a functor of braided `G`-crossed categories is the one
that it induces as an equivariant monoidal functor. -/
theorem equivariantization_ofCrossed (F : BraidedGCrossed.Hom S S') :
    (ofCrossed F).equivariantization = F.equivariantFunctor :=
  rfl

/-- The two monoidal structures of this functor agree. -/
theorem equivariantizationMonoidal_ofCrossed (F : BraidedGCrossed.Hom S S') :
    (ofCrossed F).equivariantizationMonoidal = F.equivariantFunctor_monoidal :=
  rfl

end Crossed

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {T : GroupAction G C} {T' : GroupAction G D}

/-- The functor between equivariantizations lies over the underlying functor. -/
theorem equivariantization_comp_forget (F : EquivariantMonoidalFunctor T T') :
    F.equivariantization ⋙ Equivariant.forget T' = Equivariant.forget T ⋙ F.functor :=
  rfl

/-- The unit morphism of the functor between equivariantizations is that of the functor. -/
theorem ε_equivariantization_val (F : EquivariantMonoidalFunctor T T') :
    (ε F.equivariantization).1 = ε F.functor :=
  rfl

/-- The tensorator of the functor between equivariantizations is that of the functor. -/
theorem μ_equivariantization_val (F : EquivariantMonoidalFunctor T T') (X Y : Equivariant T) :
    (μ F.equivariantization X Y).1 = μ F.functor X.obj Y.obj :=
  rfl

/-- The isomorphisms of a monoidal functor that respects two trivial actions are the identity at the
unit object: the equivariant functors given by characters do not respect the tensor product. -/
theorem trivial_iso_hom_app_unit (F : EquivariantMonoidalFunctor (GroupAction.trivial G C)
    (GroupAction.trivial G D)) (g : G) :
    (F.iso g).hom.app (𝟙_ C) = 𝟙 (F.functor.obj (𝟙_ C)) := by
  have h := (F.isMonoidal g).unit
  simp only [comp_ε, Category.assoc] at h
  have h₁ : ε F.functor ≫ (F.iso g).hom.app (𝟙_ C) = ε F.functor ≫ 𝟙 _ :=
    (congrArg (ε F.functor ≫ ·) ((Category.id_comp _).symm.trans
      (congrArg (· ≫ (F.iso g).hom.app (𝟙_ C)) (F.functor.map_id (𝟙_ C)).symm))).trans
        (h.trans ((Category.id_comp (ε F.functor)).trans (Category.comp_id _).symm))
  exact (cancel_epi (ε F.functor)).1 h₁

end General

section Discrete

variable {G : Type w} [Group G] {M : Type u} [Monoid M] {N : Type u'} [Monoid N]

/-- A homomorphism between two monoids on which `G` acts by automorphisms underlies a monoidal
functor of the discrete categories that respects the actions exactly when it is equivariant. -/
theorem exists_discrete_iff (φ : G →* MulAut M) (ψ : G →* MulAut N) (f : M →* N) :
    (∃ F : EquivariantMonoidalFunctor (GroupAction.ofMulAut φ) (GroupAction.ofMulAut ψ),
      ∀ m, F.functor.obj ⟨m⟩ = ⟨f m⟩) ↔ ∀ g m, f (φ g m) = ψ g (f m) := by
  constructor
  · rintro ⟨F, hF⟩ g m
    have h := Discrete.eq_of_hom ((F.iso g).hom.app ⟨m⟩)
    change (F.functor.obj ⟨φ g m⟩).as = ψ g (F.functor.obj ⟨m⟩).as at h
    rwa [hF, hF] at h
  · intro hf
    exact ⟨{ functor := Discrete.monoidalFunctor f
             iso := fun g => Discrete.natIso fun m => Discrete.eqToIso (hf g m.as)
             isEquivariant := fun _ _ _ => Subsingleton.elim _ _
             monoidal := inferInstance
             isMonoidal := fun _ =>
              ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ }, fun _ => rfl⟩

end Discrete

end Published2.EquivariantMonoidalSanity
