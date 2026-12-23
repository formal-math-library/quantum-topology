import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.HigherCat.Pointed
import Canon.TangleGeneral.Local.Proofs.Families
import Canon.TangleGeneral.Local.Proofs.PowerPullback

/-!
# Pointed maps out of products

A family of maps parametrised by a simplicial set is a simplex of the power of the space of
maps.  So pointed maps out of the product of `j : A₀ ⟶ A` with a simplicial set `K` form the
power by `K` of the pointed maps out of `j`, and the member at a vertex of `K` is restriction to
the copy of `A` at that vertex.

## Main definitions

* `TangleGeneral.Local.evVertex s`: the member of a family at a vertex.
* `TangleGeneral.Local.insertAt X s`: the copy of a diagram at a vertex.
* `TangleGeneral.Local.coherentTensorIso X C K`: maps out of a product.
* `TangleGeneral.Local.pointedTensorIso j C x K`: pointed maps out of a product.

## Main results

* `TangleGeneral.Local.pointedTensorIso_hom_evVertex`: members are restrictions.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial HigherCat
open Opposite
open Canon (mapSpace)
open CobordismLow.DimensionOne (swapLeft)

noncomputable section

namespace TangleGeneral.Local

variable {K K' W : SSet.{0}}

/-- The member of a family at a vertex. -/
def evVertex (s : K _⦋0⦌) (Y : SSet.{0}) : (ihom K).obj Y ⟶ Y :=
  lift (SSet.const s) (𝟙 _) ≫ uncurry (𝟙 ((ihom K).obj Y))

/-- The member of a family of families. -/
theorem comp_evVertex {Y : SSet.{0}} (φ : W ⟶ (ihom K).obj Y) (s : K _⦋0⦌) :
    φ ≫ evVertex s Y = lift (SSet.const s) (𝟙 W) ≫ uncurry φ := by
  rw [uncurry_eq φ, evVertex, uncurry_id_eq_ev, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Members are natural. -/
@[reassoc]
theorem map_evVertex {Y Y' : SSet.{0}} (f : Y ⟶ Y') (s : K _⦋0⦌) :
    (ihom K).map f ≫ evVertex s Y' = evVertex s Y ≫ f := by
  rw [comp_evVertex, evVertex, Category.assoc, ← uncurry_natural_right, Category.id_comp]

/-- The exchange turns the member of a family of paths into the path of members. -/
@[reassoc]
theorem powerExchange_map_evVertex (Y : SSet.{0}) (s : K _⦋0⦌) :
    powerExchange K Δ[1] Y ≫ (ihom Δ[1]).map (evVertex s Y) = evVertex s (pathSpace Y) := by
  apply uncurry_injective
  have h : lift (SSet.const s) (𝟙 (Δ[1] ⊗ (ihom K).obj (pathSpace Y))) ≫
        (swapLeft K Δ[1] ((ihom K).obj (pathSpace Y))).hom =
      Δ[1] ◁ lift (SSet.const s) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [swapLeft, SSet.comp_const]
  rw [uncurry_natural_right, comp_evVertex, ← Category.id_comp (powerExchange K Δ[1] Y),
    uncurry_uncurry_comp_powerExchange, reassoc_of% h, evVertex, ← uncurry_natural_left]

section Tensor

variable {J : Type} [SmallCategory J] (X : J ⥤ SSet.{0}) {X' : J ⥤ SSet.{0}}

/-- The copy of a diagram at a vertex of the parameters. -/
def insertAt (s : K _⦋0⦌) : X ⟶ X ⋙ tensorRight K where
  app j := lift (𝟙 _) (SSet.const s)
  naturality i j a := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.comp_const]

variable {X} in
/-- The copies are natural. -/
theorem whiskerRight_insertAt (f : X ⟶ X') (s : K _⦋0⦌) :
    insertAt X s ≫ Functor.whiskerRight f (tensorRight K) = f ≫ insertAt X' s := by
  ext j : 2
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [insertAt, SSet.comp_const]

/-- Forgetting the parameters. -/
def tensorFst (K : SSet.{0}) : X ⋙ tensorRight K ⟶ X where
  app j := fst (X.obj j) K
  naturality i j a := by simp

/-- Mapping spaces out of products are powers. -/
def tensorMapIso (Z : J ⥤ SSet.{0}) (K : SSet.{0}) :
    mapSpace (X ⋙ tensorRight K) Z ≅ (ihom K).obj (mapSpace X Z) where
  hom := curry (member X Z K)
  inv := (mapSpace.tensorEquiv X Z K _).symm (uncurry (𝟙 _))
  hom_inv_id := (mapSpace.tensorEquiv X Z K _).injective (by
    rw [tensorEquiv_precompose, Equiv.apply_symm_apply, ← uncurry_natural_left, Category.comp_id,
      uncurry_curry, member])
  inv_hom_id := uncurry_injective (by
    rw [uncurry_natural_left, uncurry_curry, ← tensorEquiv_eq_member, Equiv.apply_symm_apply])

variable {X} in
/-- The identification respects restriction. -/
@[reassoc]
theorem precomp_tensorMapIso (f : X ⟶ X') (Z : J ⥤ SSet.{0}) (K : SSet.{0}) :
    mapSpace.precomp (Functor.whiskerRight f (tensorRight K)) Z ≫ (tensorMapIso X Z K).hom =
      (tensorMapIso X' Z K).hom ≫ (ihom K).map (mapSpace.precomp f Z) := by
  apply uncurry_injective
  change uncurry (_ ≫ curry _) = uncurry (curry _ ≫ _)
  rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry,
    ← tensorEquiv_eq_member, member, ← Canon.mapSpace.tensorEquiv_precomp, Category.id_comp]

/-- The identification is natural in the parameters. -/
@[reassoc]
theorem precomp_tensor_tensorMapIso (Z : J ⥤ SSet.{0}) (i : K' ⟶ K) :
    mapSpace.precomp (Functor.whiskerLeft X ((tensoringRight SSet.{0}).map i)) Z ≫
        (tensorMapIso X Z K').hom =
      (tensorMapIso X Z K).hom ≫ (pre i).app (mapSpace X Z) := by
  apply uncurry_injective
  have h := Canon.mapSpace.tensorEquiv_comp (X := X) (Z := Z) i (𝟙 _) (𝟙 _)
  rw [Category.id_comp, Category.id_comp, tensorHom_id] at h
  simp only [tensorMapIso, uncurry_natural_left, uncurry_curry,
    ← tensorEquiv_eq_member]
  exact h

/-- The member at a vertex is restriction to the copy there. -/
theorem tensorMapIso_hom_evVertex (Z : J ⥤ SSet.{0}) (s : K _⦋0⦌) :
    (tensorMapIso X Z K).hom ≫ evVertex s (mapSpace X Z) =
      mapSpace.precomp (insertAt X s) Z := by
  rw [tensorMapIso, comp_evVertex, uncurry_curry]
  refine Canon.mapSpace.homEquiv.injective (NatTrans.ext (funext fun j => ?_))
  rw [Canon.mapSpace.homEquiv_comp]
  change X.obj j ◁ _ ≫ (Canon.mapSpace.homEquiv (member X Z K)).app j = _
  rw [member, Canon.mapSpace.homEquiv_tensorEquiv, ← Category.assoc,
    ← Category.id_comp (mapSpace.precomp (insertAt X s) Z), Canon.mapSpace.homEquiv_precomp]
  change _ = (insertAt X s).app j ▷ _ ≫ _
  refine congrArg (· ≫ _) ?_
  refine CartesianMonoidalCategory.hom_ext _ _
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp [insertAt, SSet.comp_const]

/-- The constant families are the restrictions along forgetting the parameters. -/
theorem precomp_tensorFst_tensorMapIso (Z : J ⥤ SSet.{0}) :
    mapSpace.precomp (tensorFst X K) Z ≫ (tensorMapIso X Z K).hom =
      curry (snd K (mapSpace X Z)) := by
  apply uncurry_injective
  rw [uncurry_curry, tensorMapIso, uncurry_natural_left, uncurry_curry, ← tensorEquiv_eq_member]
  refine Canon.mapSpace.homEquiv.injective (NatTrans.ext (funext fun j => ?_))
  rw [Canon.mapSpace.homEquiv_tensorEquiv, ← Category.id_comp (mapSpace.precomp (tensorFst X K) Z),
    Canon.mapSpace.homEquiv_precomp, ← Category.comp_id (snd K (mapSpace X Z)),
    Canon.mapSpace.homEquiv_comp]
  change (α_ _ _ _).inv ≫ fst _ _ ▷ _ ≫ _ = X.obj j ◁ snd _ _ ≫ _
  rw [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

end Tensor

section Pointed

variable {N : ℕ} {A₀ A : NUpleSimplicialSpace.{0} N} (B : NUpleSimplicialSpace.{0} N)
  (C : NUpleSimplicialSpace.{0} N)

/-- Coherent transformations out of a product are powers. -/
def coherentTensorIso (K : SSet.{0}) :
    coherentNat (B ⋙ tensorRight K) C ≅ (ihom K).obj (coherentNat B C) :=
  Bridge.coherentNatIso _ C ≪≫ tensorMapIso B (Canon.InjectiveReplacement.obj C) K ≪≫
    (ihom K).mapIso (Bridge.coherentNatIso B C).symm

variable {B} in
/-- The identification respects restriction. -/
@[reassoc]
theorem precomp_coherentTensorIso {B' : NUpleSimplicialSpace.{0} N} (f : B ⟶ B') (K : SSet.{0}) :
    coherentNat.precomp (Functor.whiskerRight f (tensorRight K)) C ≫
        (coherentTensorIso B C K).hom =
      (coherentTensorIso B' C K).hom ≫ (ihom K).map (coherentNat.precomp f C) := by
  simp only [coherentTensorIso, Bridge.precomp_eq, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, precomp_tensorMapIso_assoc,
    ← Functor.map_comp, Iso.inv_hom_id_assoc]

/-- The member at a vertex is restriction to the copy there. -/
theorem coherentTensorIso_hom_evVertex (s : K _⦋0⦌) :
    (coherentTensorIso B C K).hom ≫ evVertex s (coherentNat B C) =
      coherentNat.precomp (insertAt B s) C := by
  simp only [coherentTensorIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    map_evVertex, Bridge.precomp_eq]
  rw [← Category.assoc (tensorMapIso B _ K).hom, tensorMapIso_hom_evVertex]

variable {C} (x : C.Obj)

/-- The constant family at the base object. -/
theorem constAt_coherentTensorIso (K : SSet.{0}) :
    (SSet.const (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt (B ⋙ tensorRight K) x)) :
        Δ[0] ⟶ coherentNat (B ⋙ tensorRight K) C) ≫ (coherentTensorIso B C K).hom =
      curry (snd K Δ[0]) ≫
        (ihom K).map (SSet.const (coherentNat.ofNatTrans (B.constAt x)) :
          Δ[0] ⟶ coherentNat B C) := by
  rw [← NUpleSimplicialSpace.comp_constAt (tensorFst B K) x,
    ← coherentNat.precomp_ofNatTrans, ← SSet.const_comp, Category.assoc]
  simp only [coherentTensorIso, Bridge.precomp_eq, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (mapSpace.precomp (tensorFst B K) _), precomp_tensorFst_tensorMapIso]
  rw [comp_curry_snd_assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id, comp_curry_snd]

/-- A point is a family of points. -/
def powerPointIso (K : SSet.{0}) : Δ[0] ≅ (ihom K).obj (Δ[0] : SSet.{0}) where
  hom := curry (snd K Δ[0])
  inv := SSet.stdSimplex.isTerminalObj₀.from _
  hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

variable (j : A₀ ⟶ A) (C)

/-- The components of pointed maps out of a product, as powers. -/
def pointedTensorComponents (K : SSet.{0}) :
    pointedMapSpace (Functor.whiskerRight j (tensorRight K)) C x ≅
      hoPullback ((ihom K).map (coherentNat.precomp j C))
        ((ihom K).map (SSet.const (coherentNat.ofNatTrans (A₀.constAt x)) :
          Δ[0] ⟶ coherentNat A₀ C)) :=
  hoPullbackCongr (coherentTensorIso A C K) (powerPointIso K) (coherentTensorIso A₀ C K)
    (precomp_coherentTensorIso C j K) (constAt_coherentTensorIso A₀ x K)

/-- **Pointed maps out of a product are the power of the pointed maps.** -/
def pointedTensorIso (K : SSet.{0}) :
    pointedMapSpace (Functor.whiskerRight j (tensorRight K)) C x ≅
      (ihom K).obj (pointedMapSpace j C x) :=
  pointedTensorComponents C x j K ≪≫ powerHoPullbackIso K _ _

/-- **The member at a vertex is restriction to the copy there.** -/
theorem pointedTensorIso_hom_evVertex (s : K _⦋0⦌) :
    (pointedTensorIso C x j K).hom ≫ evVertex s (pointedMapSpace j C x) =
      pointedMapSpace.map (insertAt A₀ s) (insertAt A s) (whiskerRight_insertAt j s).symm C x := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [pointedTensorIso, pointedTensorComponents, hoPullbackCongr, powerHoPullbackIso,
      Iso.trans_hom, Category.assoc, ← map_evVertex, powerHoPullbackHom_map_fst_assoc,
      pointedMapSpace.map, hoPullback.map_fst]
    exact (hoPullback.map_fst_assoc _ _ _ _ _ _).trans
      (congrArg (_ ≫ ·) (coherentTensorIso_hom_evVertex A C s))
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [pointedTensorIso, pointedTensorComponents, hoPullbackCongr, powerHoPullbackIso,
      Iso.trans_hom, Category.assoc, ← map_evVertex, powerHoPullbackHom_map_path_assoc,
      pointedMapSpace.map, hoPullback.map_path, ← powerExchange_map_evVertex,
      powerExchange_powerExchange_assoc]
    exact (hoPullback.map_path_assoc _ _ _ _ _ _).trans (congrArg (_ ≫ ·)
      (((ihom Δ[1]).map_comp _ _).symm.trans
        (congrArg (ihom Δ[1]).map (coherentTensorIso_hom_evVertex A₀ C s))))

end Pointed

end TangleGeneral.Local
