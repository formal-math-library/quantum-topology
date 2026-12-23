/-
Habiro's functor on bottom tangles in homology handlebodies.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Capping
import Canon.Kirby.CobordismCategory.BoundaryFunctor
import Canon.Lemmas.ComplementaryLemmas.BottomTangle.ExchangeLagrangian
import Canon.Lemmas.FurtherTheory.HandleSlide.Crossing
import Canon.WRT.UnifiedSurgery
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Widesubcategory

/-!
# Habiro's functor

A bottom tangle in a homology handlebody is the same as its exterior, a Lagrangian cobordism between
surfaces with one boundary circle.  These cobordisms form a braided monoidal category.  Habiro's
functor goes from it to a braided category that is linear over the Habiro ring, and multiplies by
the unified Witten–Reshetikhin–Turaev invariant on integral homology balls.

## Main definitions

* `ComplementaryLemmas.lagrangianCobordisms`: the Lagrangian ones among the relative cobordisms.
* `ComplementaryLemmas.HomologyBottomTangleCat`: bottom tangles in homology handlebodies.
* `SurfaceCobordismCategory.UnifiedFunctor`: Habiro's functor.
-/

open CategoryTheory MonoidalCategory FiniteTypeFoundations FurtherTheory Kirby Opposite
open StatementNotions

noncomputable section

universe v u

namespace ComplementaryLemmas

/-- The relative cobordisms that are **Lagrangian**. -/
def lagrangianCobordisms : MorphismProperty CobordismCat := fun X Y c =>
  ∃ M : Cobordism Y X, CobordismClass.mk M = c ∧ M.IsLagrangian

theorem lagrangianCobordisms_eqToHom {X Y : CobordismCat} (h : X = Y) :
    lagrangianCobordisms (eqToHom h) :=
  exists_isLagrangian_eqToHom h

theorem lagrangianCobordisms_braiding (X Y : CobordismCat) :
    lagrangianCobordisms (β_ X Y).hom ∧ lagrangianCobordisms (β_ X Y).inv :=
  exists_isLagrangian_of_isHandleExchange (exchangeCobordism X Y)
    (isCobordismBraiding_iff.1 (isCobordismBraiding_exchangeCobordism X Y))

instance : lagrangianCobordisms.IsMultiplicative where
  id_mem _ := lagrangianCobordisms_eqToHom rfl
  comp_mem _ _ hf hg := exists_isLagrangian_comp hf hg

open RelativeCobordismCat in
/-- Lagrangian cobordisms form a braided monoidal subcategory. -/
instance : lagrangianCobordisms.IsStableUnderBraiding where
  whiskerLeft X _ _ f hf := (LagrangianClass.tensor ⟨𝟙 X, lagrangianCobordisms.id_mem X⟩ ⟨f, hf⟩).2
  whiskerRight f hf Y := (LagrangianClass.tensor ⟨f, hf⟩ ⟨𝟙 Y, lagrangianCobordisms.id_mem Y⟩).2
  associator_hom_mem X Y Z := lagrangianCobordisms_eqToHom (assoc_obj X Y Z)
  associator_inv_mem X Y Z := lagrangianCobordisms_eqToHom (assoc_obj X Y Z).symm
  leftUnitor_hom_mem X := lagrangianCobordisms_eqToHom (unit_obj X)
  leftUnitor_inv_mem X := lagrangianCobordisms_eqToHom (unit_obj X).symm
  rightUnitor_hom_mem X := lagrangianCobordisms_eqToHom (obj_unit X)
  rightUnitor_inv_mem X := lagrangianCobordisms_eqToHom (obj_unit X).symm
  braiding_hom_mem X Y := (lagrangianCobordisms_braiding X Y).1
  braiding_inv_mem X Y := (lagrangianCobordisms_braiding X Y).2

/-- The category of **bottom tangles in homology handlebodies**.  Its objects are the genera.  A
morphism from `g` to `f` is the exterior of a bottom tangle with `f` components in a homology
handlebody of genus `g`: a Lagrangian cobordism with `F_g` at the top and `F_f` at the bottom.
Composites are got by gluing, tensor products by boundary connected sum, and the braiding lets the
handles of two surfaces change places.

See more: habiro-unified-wrt p.63
See more: chm-functorial-lmo-invariant p.10
Convention: the opposite of the Lagrangian cobordisms in `Kirby.CobordismCat`, where cobordisms are read upwards. -/
abbrev HomologyBottomTangleCat : Type :=
  (WideSubcategory lagrangianCobordisms)ᵒᵖ

namespace HomologyBottomTangleCat

/-- The object of genus `g`. -/
def of (g : ℕ) : HomologyBottomTangleCat :=
  op ⟨RelativeCobordismCat.of g⟩

/-- The morphism given by a Lagrangian cobordism. -/
def homMk {g f : ℕ} (M : Cobordism g f) (hM : M.IsLagrangian) : of g ⟶ of f :=
  Quiver.Hom.op ⟨CobordismClass.mk M, M, rfl, hM⟩

end HomologyBottomTangleCat

end ComplementaryLemmas

open ComplementaryLemmas HomologyBottomTangleCat in
/-- **Habiro's functor** `J̄` with values in `D`: a braided functor from the bottom tangles in
homology handlebodies to a braided category `D` that is linear over the Habiro ring and in which
every endomorphism of the unit is multiplication by one element of this ring.  An integral homology
ball goes to the multiplication by `J_M`, the unified Witten–Reshetikhin–Turaev invariant of the
integral homology sphere `M` obtained by gluing a ball to its boundary.

See more: standard textbooks
See more: habiro-unified-wrt p.63
Convention: the source announces such a functor for one category `D`, made from a completion of the algebra `U_q^ev`; here `D` is arbitrary. -/
structure SurfaceCobordismCategory.UnifiedFunctor (D : Type u) [Category.{v} D] [Preadditive D]
    [Linear HabiroRingB D] [MonoidalCategory D] [MonoidalPreadditive D]
    [MonoidalLinear HabiroRingB D] [BraidedCategory D] extends
    BraidedFunctor HomologyBottomTangleCat D where
  /-- The endomorphisms of the unit are the elements of the Habiro ring. -/
  bijective_smul_id : Function.Bijective fun r : HabiroRingB => r • 𝟙 (𝟙_ D)
  /-- Homology balls are sent to their invariants. -/
  map_homMk {M : Cobordism 0 0} (hM : M.IsLagrangian) {N : BordismB.ClosedOrientedManifold 3}
    (hN : M.IsCappedBy N) {J : HabiroRingB}
    (hJ : WRT.IsUnifiedSurgeryValue N.carrier N.orientation J) :
    toFunctor.map (homMk M hM) = J • 𝟙 (toFunctor.obj (of 0))

end
