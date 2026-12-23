import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Canon.Other.Proofs.Lemmas.Category.Ribbon.FunctorTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ClosedTrace

/-!
# Closed words under ribbon functors and relabellings

A ribbon functor carries the action of a word on a line to the action on the line of the images,
so the scalar of a closed word is that of its image, and relabelling a line leaves the trace of a
closed word alone.

## Main definitions

* `Canon.BraidLine.lineImageIso`: the image of a line is the line of the images.

## Main results

* `Canon.BraidLine.map_act`
* `Canon.BraidLine.endScalar_catTrace_act_map`
* `Canon.BraidLine.catTrace_act_relabel`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon.BraidLine

open SlicedTangle (swapAt)

universe w v₁ v₂ u₁ u₂ t

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
  {α : Type t}

/-- The image of a line is the line of the images. -/
noncomputable def lineImageIso (f : α → C) :
    ∀ L : List α, F.obj (tensorList f L) ≅ tensorList (fun a => F.obj (f a)) L
  | [] => (Functor.Monoidal.εIso F).symm
  | a :: L => (Functor.Monoidal.μIso F (f a) (tensorList f L)).symm ≪≫
      whiskerLeftIso (F.obj (f a)) (lineImageIso f L)

variable [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
  [BraidedCategory D] [RightRigidCategory D] [RibbonCategory D] {F}

/-- A ribbon functor carries a crossing of two objects to the crossing of the images. -/
theorem map_overUnder (h : IsRibbonFunctor F) (A B : C) (o : Bool) :
    F.map (overUnder A B o) = δ F A B ≫ overUnder (F.obj A) (F.obj B) o ≫ μ F B A := by
  have hβ : ∀ A B : C, F.map (β_ A B).hom = δ F A B ≫ (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A :=
    fun A B => by rw [← h.map_braiding A B, Functor.Monoidal.δ_μ_assoc]
  cases o
  · show F.map (β_ B A).inv = δ F A B ≫ (β_ (F.obj B) (F.obj A)).inv ≫ μ F B A
    rw [← cancel_epi (F.map (β_ B A).hom), ← F.map_comp, Iso.hom_inv_id, F.map_id, hβ B A]
    simp
  · exact hβ A B

/-- The image of a crossing in a line is the crossing in the line of the images. -/
theorem map_cross (h : IsRibbonFunctor F) (f : α → C) : ∀ (L : List α) (i : ℕ) (o : Bool),
    F.map (cross f L i o) ≫ (lineImageIso F f (swapAt L i)).hom =
      (lineImageIso F f L).hom ≫ cross (fun a => F.obj (f a)) L i o
  | [], i, o => by
    cases i <;> exact (congrArg (· ≫ _) (F.map_id _)).trans ((Category.id_comp _).trans
        (Category.comp_id _).symm)
  | [_], 0, o => (congrArg (· ≫ _) (F.map_id _)).trans ((Category.id_comp _).trans
      (Category.comp_id _).symm)
  | a :: b :: L, 0, o => by
    show F.map ((α_ _ _ _).inv ≫ overUnder (f a) (f b) o ▷ tensorList f L ≫ (α_ _ _ _).hom) ≫
        δ F (f b) (f a ⊗ tensorList f L) ≫ F.obj (f b) ◁
          (δ F (f a) (tensorList f L) ≫ F.obj (f a) ◁ (lineImageIso F f L).hom) =
      (δ F (f a) (f b ⊗ tensorList f L) ≫ F.obj (f a) ◁
          (δ F (f b) (tensorList f L) ≫ F.obj (f b) ◁ (lineImageIso F f L).hom)) ≫
        (α_ _ _ _).inv ≫ overUnder (F.obj (f a)) (F.obj (f b)) o ▷ _ ≫ (α_ _ _ _).hom
    simp only [Functor.map_comp, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerRight,
      map_overUnder h, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
      Functor.Monoidal.whiskerRight_μ_δ_assoc, associator_inv_naturality_right_assoc]
    rw [← associator_naturality_right, ← whisker_exchange_assoc]
  | a :: L, i + 1, o => by
    show F.map (f a ◁ cross f L i o) ≫ δ F (f a) _ ≫
        F.obj (f a) ◁ (lineImageIso F f (swapAt L i)).hom =
      (δ F (f a) _ ≫ F.obj (f a) ◁ (lineImageIso F f L).hom) ≫
        F.obj (f a) ◁ cross (fun a => F.obj (f a)) L i o
    rw [Functor.Monoidal.map_whiskerLeft, Category.assoc, Category.assoc, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, map_cross h f L i o]

/-- The image of the action of a word is the action on the line of the images. -/
theorem map_act (h : IsRibbonFunctor F) (f : α → C) : ∀ (L : List α) (v : List (ℕ × Bool)),
    F.map (act f L v) ≫ (lineImageIso F f (top L v)).hom =
      (lineImageIso F f L).hom ≫ act (fun a => F.obj (f a)) L v
  | L, [] => by simp [act, top]
  | L, x :: v => by
    show F.map (cross f L x.1 x.2 ≫ act f (swapAt L x.1) v) ≫ _ = _ ≫ cross _ L x.1 x.2 ≫ _
    refine (congrArg (· ≫ _) (F.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (map_act h f (swapAt L x.1) v)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_cross h f L x.1 x.2)).trans
        (Category.assoc _ _ _)))

/-- The scalar of a closed word is that of its image under a linear ribbon functor. -/
theorem endScalar_catTrace_act_map {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [Preadditive D] [Linear k D] [F.Linear k] [HasScalarEnd_o k (𝟙_ C)] [HasScalarEnd_o k (𝟙_ D)]
    (h : IsRibbonFunctor F) (f : α → C) {L : List α} {v : List (ℕ × Bool)} (hv : top L v = L) :
    endScalar k (X := 𝟙_ D) (catTrace (act (fun a => F.obj (f a)) L v ≫
        eqToHom (congrArg (tensorList fun a => F.obj (f a)) hv))) =
      endScalar k (X := 𝟙_ C) (catTrace (act f L v ≫ eqToHom (congrArg (tensorList f) hv))) := by
  have key : ∀ {M : List α} (e : M = L) (p : F.obj (tensorList f L) ⟶ F.obj (tensorList f M))
      (q : tensorList (fun a => F.obj (f a)) L ⟶ tensorList (fun a => F.obj (f a)) M),
      p ≫ (lineImageIso F f M).hom = (lineImageIso F f L).hom ≫ q →
      catTrace (q ≫ eqToHom (congrArg (tensorList fun a => F.obj (f a)) e)) =
        catTrace (p ≫ F.map (eqToHom (congrArg (tensorList f) e))) := by
    intro M e p q hpq
    subst e
    simp only [eqToHom_refl, F.map_id, Category.comp_id]
    rw [← Category.comp_id p, ← Iso.hom_inv_id (lineImageIso F f M), ← Category.assoc, hpq,
      catTrace_comp_comm, Iso.inv_hom_id_assoc]
  rw [key hv _ _ (map_act h f L v), ← F.map_comp, h.endScalar_catTrace_map (k := k)]

/-- Relabelling the line does not change the trace of a closed word. -/
theorem catTrace_act_relabel {β : Type*} (f : β → C) (e : α → β) {L : List α}
    {v : List (ℕ × Bool)} (h : top L v = L) (h' : top (L.map e) v = L.map e) :
    catTrace (act f (L.map e) v ≫ eqToHom (congrArg (tensorList f) h')) =
      catTrace (act (fun a => f (e a)) L v ≫
        eqToHom (congrArg (tensorList fun a => f (e a)) h)) := by
  have key : ∀ {X Y Z : C} (p : X = Y) (a : X ⟶ Z) (hZ : Z = X) (b : Y ⟶ Y),
      a ≫ eqToHom (hZ.trans p) = eqToHom p ≫ b →
      catTrace (a ≫ eqToHom hZ) = catTrace b := by
    intro X Y Z p a hZ b hab
    subst p hZ
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hab ⊢
    rw [hab]
  refine key (tensorList_map f e L) _ _ _ ?_
  rw [← Category.assoc, ← act_map f e L v, Category.assoc, eqToHom_trans]

end Canon.BraidLine
