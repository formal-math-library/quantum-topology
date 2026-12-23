import Canon.HigherCat.ArrowSpace
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.PathSpace
import Canon.TangleGeneral.Free.Proofs.Freeness.Supported
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Constructions of functors with countable support

A functor of multisimplicial spaces has countable support when each of its elements, and each
equality between two of them, is seen on a countable diagram. This property passes to fibre
products of such functors, so the levels of a multisimplicial space, their products, their path
spaces and their homotopy fibre products all have it.

## Main results

* `TangleGeneral.Freeness.IsCountablySupported.of_isPullback`: fibre products.
* `TangleGeneral.Freeness.isCountablySupportedSpace_evaluation`: levels.
* `TangleGeneral.Freeness.IsCountablySupportedSpace.tensor`: products.
* `TangleGeneral.Freeness.IsCountablySupportedSpace.pathSpace`: path spaces.
* `TangleGeneral.Freeness.IsCountablySupportedSpace.hoPullback`: homotopy fibre products.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat

noncomputable section

namespace TangleGeneral.Freeness

variable {N : ℕ}

namespace IsCountablySupported

variable {P F G H : NUpleSimplicialSpace.{u} N ⥤ Type u}

/-- Countable support passes to isomorphic functors. -/
theorem of_natIso (e : F ≅ G) (hF : IsCountablySupported F) : IsCountablySupported G where
  exists_preimage X a := by
    obtain ⟨W, f, b, hW, hb⟩ := hF.exists_preimage X (e.inv.app X a)
    exact ⟨W, f, e.hom.app W b, hW, by
      rw [← NatTrans.naturality_apply, hb, Iso.inv_hom_id_app_apply]⟩
  exists_map_eq {W X} f hW a b hab := by
    obtain ⟨W', g, f', hW', hg, he⟩ := hF.exists_map_eq f hW (e.inv.app W a) (e.inv.app W b)
      (by rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hab])
    refine ⟨W', g, f', hW', hg, ?_⟩
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at he
    simpa using congrArg (e.hom.app W') he

/-- A constant functor has countable support. -/
theorem const (T : Type u) :
    IsCountablySupported ((Functor.const (NUpleSimplicialSpace.{u} N)).obj T) where
  exists_preimage X a :=
    ⟨(⊥ : SubDiagram X).diagram, SubDiagram.incl _, a,
      fun K m => (Set.countable_empty (α := (X.obj K).obj m)).to_subtype, rfl⟩
  exists_map_eq {W _} f hW _ _ hab := ⟨W, 𝟙 W, f, hW, Category.id_comp f, hab⟩

/-- A fibre product of functors with countable support has countable support. -/
theorem of_isPullback {fst : P ⟶ F} {snd : P ⟶ G} {f : F ⟶ H} {g : G ⟶ H}
    (sq : ∀ X, IsPullback (fst.app X) (snd.app X) (f.app X) (g.app X))
    (hF : IsCountablySupported F) (hG : IsCountablySupported G) (hH : IsCountablySupported H) :
    IsCountablySupported P where
  exists_preimage X a := by
    obtain ⟨W₁, f₁, b₁, hW₁, hb₁⟩ := hF.exists_preimage X (fst.app X a)
    obtain ⟨W₂, f₂, b₂, hW₂, hb₂⟩ := hG.exists_preimage X (snd.app X a)
    obtain ⟨S, g₁, g₂, hW, hg₁, hg₂⟩ := exists_cover₂ hW₁ hW₂ f₁ f₂
    let W := S.diagram
    let p : W ⟶ X := S.incl
    have e₁ : F.map p (F.map g₁ b₁) = fst.app X a := by
      rw [← Functor.map_comp_apply, hg₁, hb₁]
    have e₂ : G.map p (G.map g₂ b₂) = snd.app X a := by
      rw [← Functor.map_comp_apply, hg₂, hb₂]
    obtain ⟨hc, hi, -⟩ := (Types.isPullback_iff _ _ _ _).1 (sq X)
    obtain ⟨W', q, p', hW', hq, he⟩ := hH.exists_map_eq p hW (f.app W (F.map g₁ b₁))
      (g.app W (G.map g₂ b₂)) (by
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, e₁, e₂]
        exact ConcreteCategory.congr_hom hc a)
    obtain ⟨-, -, hl⟩ := (Types.isPullback_iff _ _ _ _).1 (sq W')
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at he
    obtain ⟨b, hb⟩ := hl _ _ he
    refine ⟨W', p', b, hW', hi _ _ ⟨?_, ?_⟩⟩
    · rw [NatTrans.naturality_apply, hb.1, ← Functor.map_comp_apply, hq, e₁]
    · rw [NatTrans.naturality_apply, hb.2, ← Functor.map_comp_apply, hq, e₂]
  exists_map_eq {W X} p hW a b hab := by
    obtain ⟨W₁, q₁, p₁, hW₁, hq₁, he₁⟩ := hF.exists_map_eq p hW (fst.app W a) (fst.app W b)
      (by rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hab])
    obtain ⟨W₂, q₂, p₂, hW₂, hq₂, he₂⟩ := hG.exists_map_eq p₁ hW₁ (G.map q₁ (snd.app W a))
      (G.map q₁ (snd.app W b)) (by
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hq₁,
          ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hab])
    obtain ⟨-, hi, -⟩ := (Types.isPullback_iff _ _ _ _).1 (sq W₂)
    refine ⟨W₂, q₁ ≫ q₂, p₂, hW₂, by rw [Category.assoc, hq₂, hq₁], hi _ _ ⟨?_, ?_⟩⟩
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, Functor.map_comp_apply,
        Functor.map_comp_apply, he₁]
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, Functor.map_comp_apply,
        Functor.map_comp_apply, he₂]

/-- A product of functors with countable support has countable support. -/
theorem prod (hF : IsCountablySupported F) (hG : IsCountablySupported G) :
    IsCountablySupported (FunctorToTypes.prod F G) := by
  refine of_isPullback (fst := FunctorToTypes.prod.fst) (snd := FunctorToTypes.prod.snd)
    (f := { app := fun _ => ↾fun _ => PUnit.unit }) (g := { app := fun _ => ↾fun _ => PUnit.unit })
    (fun X => (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun a b h => Prod.ext h.1 h.2,
      fun a b _ => ⟨(a, b), rfl, rfl⟩⟩) hF hG (const PUnit)

end IsCountablySupported

/-- Morphisms of multi-indices with a simplicial degree form countable sets. -/
theorem countable_hom_index (c d : (Fin N → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ) :
    Countable (c ⟶ d) :=
  Function.Injective.countable (f := fun φ ↦ ((fun i ↦ φ.1.unop i), φ.2.unop))
    fun _ _ h ↦ Prod.ext (Quiver.Hom.unop_inj (congrArg Prod.fst h))
      (Quiver.Hom.unop_inj (congrArg Prod.snd h))

/-- Standard simplices have countably many simplices in each degree. -/
theorem countable_stdSimplex_obj (n : SimplexCategory) (m : SimplexCategoryᵒᵖ) :
    Countable ((SSet.stdSimplex.obj n : SSet.{u}).obj m) :=
  SSet.stdSimplex.objEquiv.injective.countable

/-- **Levels have countable support**: a simplex of a multisimplicial space is seen on a countable
diagram, and two simplices of a countable diagram with one image are equal in its range. -/
theorem isCountablySupportedSpace_evaluation (K : (Fin N → SimplexCategory)ᵒᵖ) :
    IsCountablySupportedSpace ((evaluation _ SSet.{u}).obj K) := fun m =>
  { exists_preimage := fun X a => by
      let W : NUpleSimplicialSpace.{u} N :=
        Functor.curry.obj (coyoneda.obj (op (K, m)) ⋙ CategoryTheory.uliftFunctor.{u, 0})
      let f : W ⟶ X :=
        Functor.curry.map { app := fun c => ↾fun g => (Functor.uncurry.obj X).map g.down a
                            naturality := fun _ _ h => ConcreteCategory.hom_ext _ _
                              fun (g : ULift ((K, m) ⟶ _)) =>
                              (Functor.map_comp_apply (Functor.uncurry.obj X) g.down h a :) } ≫
          Functor.currying.unitIso.inv.app X
      refine ⟨W, f, ⟨𝟙 (K, m)⟩, fun L l => ?_, ?_⟩
      · have := countable_hom_index (K, m) (L, l)
        exact inferInstanceAs (Countable (ULift ((K, m) ⟶ (L, l))))
      · exact Functor.map_id_apply (Functor.uncurry.obj X) (K, m) a
    exists_map_eq := fun {W X} f hW a b hab =>
      ⟨(SubDiagram.range f).diagram, SubDiagram.toRange f, (SubDiagram.range f).incl,
        isCountableDiagram_range f hW, SubDiagram.toRange_incl f, by
        refine SubDiagram.incl_injective _ K m ?_
        have h := fun c => ConcreteCategory.congr_hom (NatTrans.congr_app
          (NatTrans.congr_app (SubDiagram.toRange_incl f) K) m) c
        exact (h a).trans (hab.trans (h b).symm)⟩ }

namespace IsCountablySupportedSpace

variable {F G H : NUpleSimplicialSpace.{u} N ⥤ SSet.{u}}

/-- A constant functor to simplicial sets has countable support. -/
theorem const (A : SSet.{u}) :
    IsCountablySupportedSpace ((Functor.const (NUpleSimplicialSpace.{u} N)).obj A) := fun m =>
  IsCountablySupported.of_natIso
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl)
    (IsCountablySupported.const (A.obj m))

/-- Products of functors with countable support have countable support. -/
theorem tensor (hF : IsCountablySupportedSpace F) (hG : IsCountablySupportedSpace G) :
    IsCountablySupportedSpace (F ⊗ G) := fun m =>
  IsCountablySupported.of_natIso (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl)
    ((hF m).prod (hG m))

/-- The paths in a functor with countable support have countable support. -/
theorem pathSpace (hF : IsCountablySupportedSpace F) :
    IsCountablySupportedSpace (F ⋙ ihom (Δ[1] : SSet.{u})) := fun m => by
  refine IsCountablySupported.of_natIso ?_
    (IsCountablySupportedSpace.hom hF (Δ[1] ⊗ SSet.stdSimplex.obj m.unop) fun l => ?_)
  · refine (NatIso.ofComponents (F := (F ⋙ ihom (Δ[1] : SSet.{u})) ⋙ (evaluation _ _).obj m)
      (G := F ⋙ coyoneda.obj (op ((Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj m.unop)))
      (fun X => Equiv.toIso
      { toFun := fun x => MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)
        invFun := fun (φ : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj m.unop ⟶ F.obj X) =>
          SSet.yonedaEquiv (MonoidalClosed.curry φ)
        left_inv := fun x => ?_
        right_inv := fun φ => ?_ }) fun {X Y} h => ?_).symm
    · exact (congrArg SSet.yonedaEquiv (MonoidalClosed.curry_uncurry _)).trans
        (Equiv.apply_symm_apply _ _)
    · exact (congrArg MonoidalClosed.uncurry (Equiv.symm_apply_apply _ _)).trans
        (MonoidalClosed.uncurry_curry _)
    · refine ConcreteCategory.hom_ext _ _ fun x => ?_
      show MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (((ihom Δ[1]).map (F.map h)).app m x)) =
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x) ≫ F.map h
      rw [← MonoidalClosed.uncurry_natural_right]
      congr 1
  · have := countable_stdSimplex_obj.{u} ⦋1⦌ l
    have := countable_stdSimplex_obj.{u} m.unop l
    exact inferInstanceAs (Countable
      ((Δ[1] : SSet.{u}).obj l × (SSet.stdSimplex.obj m.unop : SSet.{u}).obj l))

/-- Homotopy fibre products of functors with countable support have countable support. -/
theorem hoPullback (f : F ⟶ H) (g : G ⟶ H) (hF : IsCountablySupportedSpace F)
    (hG : IsCountablySupportedSpace G) (hH : IsCountablySupportedSpace H) :
    IsCountablySupportedSpace (hoPullbackFunctor f g) := fun m => by
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj m
  let e : ∀ i : Fin 2, H ⋙ ihom (Δ[1] : SSet.{u}) ⟶ H := fun i =>
    { app := fun X => pathSpace.ev (H.obj X) i
      naturality := fun _ _ h => pathSpace.map_ev (H.map h) i }
  let a : hoPullbackFunctor f g ⟶ F :=
    { app := fun X => hoPullback.fst (f.app X) (g.app X)
      naturality := fun _ _ _ => by
        dsimp only [hoPullbackFunctor]
        exact hoPullback.map_fst .. }
  let b : hoPullbackFunctor f g ⟶ G :=
    { app := fun X => hoPullback.snd (f.app X) (g.app X)
      naturality := fun _ _ _ => by
        dsimp only [hoPullbackFunctor]
        exact hoPullback.map_snd .. }
  let p : hoPullbackFunctor f g ⟶ H ⋙ ihom (Δ[1] : SSet.{u}) :=
    { app := fun X => hoPullback.path (f.app X) (g.app X)
      naturality := fun _ _ _ => by
        dsimp only [hoPullbackFunctor]
        exact hoPullback.map_path .. }
  refine IsCountablySupported.of_isPullback
    (fst := FunctorToTypes.prod.lift (Functor.whiskerRight a E) (Functor.whiskerRight b E))
    (snd := Functor.whiskerRight p E)
    (f := FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ Functor.whiskerRight f E)
      (FunctorToTypes.prod.snd ≫ Functor.whiskerRight g E))
    (g := FunctorToTypes.prod.lift (Functor.whiskerRight (e 0) E) (Functor.whiskerRight (e 1) E))
    (fun X => ?_) ((hF m).prod (hG m)) (pathSpace hH m) ((hH m).prod (hH m))
  exact (IsPullback.of_hasPullback
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _ ≫ f.app X)
      (CartesianMonoidalCategory.snd _ _ ≫ g.app X))
    (CartesianMonoidalCategory.lift (HigherCat.pathSpace.ev (H.obj X) 0)
      (HigherCat.pathSpace.ev (H.obj X) 1))).map E

end IsCountablySupportedSpace

end TangleGeneral.Freeness

end
