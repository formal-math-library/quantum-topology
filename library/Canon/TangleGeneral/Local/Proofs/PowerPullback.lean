import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerReduction
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Powers of homotopy fibre products

Two powers by simplicial sets commute, so a power of a path space is the path space of the power
and a power of a homotopy fibre product is the homotopy fibre product of the powers.

## Main definitions

* `TangleGeneral.Local.powerExchange K L Z`: the exchange of two powers.
* `TangleGeneral.Local.hoPullbackCongr`: isomorphic cospans.
* `TangleGeneral.Local.powerHoPullbackIso K f g`: powers of homotopy fibre products.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial HigherCat
open CobordismLow.DimensionOne (swapLeft whiskerRight_swapLeft whiskerLeft_swapLeft)

noncomputable section

namespace TangleGeneral.Local

variable (K L : SSet.{0}) {K' W X Y Z : SSet.{0}}

/-- The exchange of two powers. -/
def powerExchange (Z : SSet.{0}) :
    (ihom K).obj ((ihom L).obj Z) ⟶ (ihom L).obj ((ihom K).obj Z) :=
  curry (curry ((swapLeft K L _).hom ≫ uncurry (uncurry (𝟙 ((ihom K).obj ((ihom L).obj Z))))))

/-- The adjoint map of an exchanged family. -/
theorem uncurry_uncurry_comp_powerExchange (φ : W ⟶ (ihom K).obj ((ihom L).obj Z)) :
    uncurry (uncurry (φ ≫ powerExchange K L Z)) =
      (swapLeft K L W).hom ≫ uncurry (uncurry φ) := by
  rw [uncurry_natural_left, uncurry_natural_left, powerExchange, uncurry_curry, uncurry_curry,
    ← Category.assoc, whiskerLeft_swapLeft, Category.assoc, ← uncurry_natural_left,
    ← uncurry_natural_left, Category.comp_id]

/-- Exchanging twice changes nothing. -/
@[reassoc (attr := simp)]
theorem powerExchange_powerExchange (Z : SSet.{0}) :
    powerExchange K L Z ≫ powerExchange L K Z = 𝟙 _ := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_powerExchange, ← Category.id_comp (powerExchange K L Z),
    uncurry_uncurry_comp_powerExchange, ← Category.assoc]
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [swapLeft]

/-- The exchange carries the powers of the end points to the end points of the powers. -/
@[reassoc]
theorem powerExchange_ev (Z : SSet.{0}) (i : Fin 2) :
    powerExchange K Δ[1] Z ≫ pathSpace.ev ((ihom K).obj Z) i =
      (ihom K).map (pathSpace.ev Z i) := by
  apply uncurry_injective
  have h : K ◁ pathSpace.incl ((ihom K).obj (pathSpace Z)) i ≫ (swapLeft K Δ[1] _).hom =
      pathSpace.incl (K ⊗ (ihom K).obj (pathSpace Z)) i := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
      simp [swapLeft, pathSpace.incl, SSet.comp_const]
  rw [pathSpace.comp_ev, uncurry_natural_left, ← Category.id_comp (powerExchange K Δ[1] Z),
    uncurry_uncurry_comp_powerExchange, reassoc_of% h, ← pathSpace.comp_ev,
    ← uncurry_natural_right, Category.id_comp]

/-- The exchange carries the end points of the powers to the powers of the end points. -/
@[reassoc]
theorem powerExchange_map_ev (Z : SSet.{0}) (i : Fin 2) :
    powerExchange Δ[1] K Z ≫ (ihom K).map (pathSpace.ev Z i) =
      pathSpace.ev ((ihom K).obj Z) i := by
  rw [← powerExchange_ev, powerExchange_powerExchange_assoc]

/-- Constant families are natural. -/
@[reassoc]
theorem comp_curry_snd (φ : X ⟶ Y) :
    φ ≫ curry (snd K Y) = curry (snd K X) ≫ (ihom K).map φ := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_right, uncurry_curry, uncurry_curry, whiskerLeft_snd]

/-- Isomorphic cospans have isomorphic homotopy fibre products. -/
def hoPullbackCongr {X' Y' Z' : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') (hf : f ≫ c.hom = a.hom ≫ f')
    (hg : g ≫ c.hom = b.hom ≫ g') : hoPullback f g ≅ hoPullback f' g' where
  hom := hoPullback.map a.hom b.hom c.hom hf hg
  inv := hoPullback.map a.inv b.inv c.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc])
    (by rw [Iso.comp_inv_eq, Category.assoc, hg, Iso.inv_hom_id_assoc])
  hom_inv_id := hoPullback.hom_ext (by simp) (by simp) (by simp [← Functor.map_comp])
  inv_hom_id := hoPullback.hom_ext (by simp) (by simp) (by simp [← Functor.map_comp])

section Iso

variable (f : X ⟶ Z) (g : Y ⟶ Z)

/-- A point of the homotopy fibre product of powers, as a family of points. -/
def powerHoPullbackHom :
    hoPullback ((ihom K).map f) ((ihom K).map g) ⟶ (ihom K).obj (hoPullback f g) :=
  curry (hoPullback.mk (uncurry (hoPullback.fst _ _)) (uncurry (hoPullback.snd _ _))
    (uncurry (hoPullback.path _ _ ≫ powerExchange Δ[1] K Z))
    (by rw [← uncurry_natural_right, ← uncurry_natural_right, Category.assoc,
      powerExchange_map_ev, hoPullback.condition₀])
    (by rw [← uncurry_natural_right, ← uncurry_natural_right, Category.assoc,
      powerExchange_map_ev, hoPullback.condition₁]))

/-- A family of points, as a point of the homotopy fibre product of powers. -/
def powerHoPullbackInv :
    (ihom K).obj (hoPullback f g) ⟶ hoPullback ((ihom K).map f) ((ihom K).map g) :=
  hoPullback.mk ((ihom K).map (hoPullback.fst f g)) ((ihom K).map (hoPullback.snd f g))
    ((ihom K).map (hoPullback.path f g) ≫ powerExchange K Δ[1] Z)
    (by rw [Category.assoc, powerExchange_ev, ← Functor.map_comp, ← Functor.map_comp,
      hoPullback.condition₀])
    (by rw [Category.assoc, powerExchange_ev, ← Functor.map_comp, ← Functor.map_comp,
      hoPullback.condition₁])

/-- The first component of the family of points. -/
@[reassoc (attr := simp)]
theorem powerHoPullbackHom_map_fst :
    powerHoPullbackHom K f g ≫ (ihom K).map (hoPullback.fst f g) = hoPullback.fst _ _ := by
  apply uncurry_injective
  rw [uncurry_natural_right, powerHoPullbackHom, uncurry_curry, hoPullback.mk_fst]

/-- The second component of the family of points. -/
@[reassoc (attr := simp)]
theorem powerHoPullbackHom_map_snd :
    powerHoPullbackHom K f g ≫ (ihom K).map (hoPullback.snd f g) = hoPullback.snd _ _ := by
  apply uncurry_injective
  rw [uncurry_natural_right, powerHoPullbackHom, uncurry_curry, hoPullback.mk_snd]

/-- The paths of the family of points. -/
@[reassoc (attr := simp)]
theorem powerHoPullbackHom_map_path :
    powerHoPullbackHom K f g ≫ (ihom K).map (hoPullback.path f g) =
      hoPullback.path _ _ ≫ powerExchange Δ[1] K Z := by
  apply uncurry_injective
  rw [uncurry_natural_right, powerHoPullbackHom, uncurry_curry, hoPullback.mk_path]

/-- A power of a homotopy fibre product is the homotopy fibre product of the powers. -/
def powerHoPullbackIso :
    hoPullback ((ihom K).map f) ((ihom K).map g) ≅ (ihom K).obj (hoPullback f g) where
  hom := powerHoPullbackHom K f g
  inv := powerHoPullbackInv K f g
  hom_inv_id := hoPullback.hom_ext (by simp [powerHoPullbackInv])
    (by simp [powerHoPullbackInv]) (by simp [powerHoPullbackInv])
  inv_hom_id := by
    apply uncurry_injective
    refine hoPullback.hom_ext ?_ ?_ ?_ <;>
      simp [← uncurry_natural_right, powerHoPullbackInv]

end Iso

end TangleGeneral.Local
