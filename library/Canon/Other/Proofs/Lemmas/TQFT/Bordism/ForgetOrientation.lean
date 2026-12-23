import Canon.Other.Proofs.TQFT.BordismCategory
import Canon.Other.Proofs.TQFT.UnorientedBordismCategory

/-!
# Forgetting orientations

A closed oriented manifold is a closed manifold and an oriented bordism an unoriented one; this
is a functor between the categories of bordisms which carries disjoint unions to disjoint
unions.

## Main definitions

* `ClosedOrientedManifold.forget`, `Bordism.forget`;
* `Bord.forget`: the functor.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {d : ℕ}

/-- A closed oriented manifold without its orientation. -/
@[reducible]
def ClosedOrientedManifold.forget (X : ClosedOrientedManifold d) : ClosedManifold d where
  carrier := X.carrier

namespace Bordism

variable {X Y Z X' Y' : ClosedOrientedManifold d}

/-- An oriented bordism without its orientation. -/
@[reducible]
def forget (W : Bordism X Y) : UnorientedBordism X.forget Y.forget where
  carrier := W.carrier
  inCollar := W.inCollar
  outCollar := W.outCollar
  isOpenEmbedding_inCollar := W.isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar := W.isOpenEmbedding_outCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  disjoint_collars := W.disjoint_collars
  boundary_eq := W.boundary_eq

theorem forget_comp (W : Bordism X Y) (W' : Bordism Y Z) :
    (W.comp W').forget = W.forget.comp W'.forget := rfl

theorem forget_sum (W : Bordism X Y) (W' : Bordism X' Y') :
    (W.sum W').forget = W.forget.sum W'.forget := rfl

theorem IsEquivalent.forget {W W' : Bordism X Y} (h : IsEquivalent W W') :
    UnorientedBordism.IsEquivalent W.forget W'.forget := by
  obtain ⟨φ, -, hi, ho⟩ := h
  exact ⟨φ, hi, ho⟩

end Bordism

namespace Bord

/-- Forgetting orientations, as a functor of the categories of bordisms. -/
def forget : Bord d ⥤ UnorientedBord d where
  obj X := ⟨X.manifold.forget⟩
  map {X Y} f := Quotient.lift (fun W ↦ UnorientedBord.homMk (Bordism.forget W))
    (fun _ _ h ↦ UnorientedBord.homMk_sound (Bordism.IsEquivalent.forget h)) f
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    obtain ⟨W, rfl⟩ := Bord.homMk_surjective f
    obtain ⟨V, rfl⟩ := Bord.homMk_surjective g
    rfl

theorem forget_map_tensorHom {X Y X' Y' : Bord d} (f : X ⟶ Y) (g : X' ⟶ Y') :
    forget.map (f ⊗ₘ g) = forget.map f ⊗ₘ forget.map g := by
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective f
  obtain ⟨V, rfl⟩ := Bord.homMk_surjective g
  rfl

end Bord

end Canon
