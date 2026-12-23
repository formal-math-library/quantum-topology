/-
The handles respect glued morphisms and do not depend on the glueing map.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Existence
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleUnique
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleLagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.CylinderSquare
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.HandleTransport
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Square

/-!
# Handles and glued morphisms

Diffeomorphisms of marked surfaces glued from one another carry the space of a handle to the
space of a handle, whose map is that of every other.  Both spaces carry the Lagrangian subspaces
of their ends to each other, so the square with the cylinders of the morphisms commutes with no
scalar.  A change of the glueing map is the case of the identity.

## Main results

* `FarTopology.ConformalBlocks.map_handle_square`: the square of one summand.
* `FarTopology.ConformalBlocks.IsHandleGlueing.natural`: handles respect glued morphisms.
* `FarTopology.ConformalBlocks.IsHandleGlueing.glueingMap`: they do not depend on the glueing
  map.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open BordismPresentation.ModularFunctor (CarriesLagrangians)
open DefectTQFT.MappingCylinder
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {Λ : Type}
  [ModularFunctor.LabelSet Λ] [Finite Λ] {col : Λ → C} {δ : ∀ S, SurfaceDecoration S}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  {φ : ∀ a : Λ, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ}
  (hZ : IsGraphFunctor obj map μ ε)
  {S S' T T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}

omit [Finite Λ] in
/-- A cobordism of a handle carries the Lagrangian subspace of each end to that of the other. -/
theorem carriesLagrangians_of_isHandleMap {G : S.Glueing p q c S'} {δ₁ : SurfaceDecoration S}
    {δ₁' : SurfaceDecoration S'} {k : S.points → C} {k' : S'.points → C}
    {M : DecoratedCobordism (δ₁.decorate k univ) (δ₁'.decorate k' univ)}
    {P Q : ℂ → S.surface.carrier} {j : ℝ → S.surface.carrier → M.toBordismB.carrier}
    (hj : IsHandleMap G M.toBordismB P Q j) : CarriesLagrangians M :=
  ⟨hj.pushLagrangian_eq, hj.pullLagrangian_eq⟩

omit [Finite Λ] in
include hZ in
/-- **The square of one summand.**  The cobordisms of handles commute with those of glued
morphisms. -/
theorem map_handle_square (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T')
    {l : S'.points → Λ} {l₂ : T'.points → Λ} {a : Λ}
    {f : Labeled.mk S (G.label l a) ⟶ Labeled.mk T (G₂.label l₂ a)}
    {f' : Labeled.mk S' l ⟶ Labeled.mk T' l₂}
    (hf : G.IsGluedMorphism G₂ f.toMorphism f'.toMorphism)
    {M : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G.label l a)))
      (decorationOf δ col (Labeled.mk S' l))}
    (hM : IsHandleCobordism G (δ := δ S) (δ' := δ S') (col := fun x => col (G.label l a x))
      (col' := fun y => col (l y))
      (eqToHom (congrArg col (G.label_left l a)) ≫ (φ a).hom ≫
        eqToHom (congrArg (fun b => (col b)ᘁ) (G.label_right l a).symm)) M)
    {M₂ : DecoratedCobordism (decorationOf δ col (Labeled.mk T (G₂.label l₂ a)))
      (decorationOf δ col (Labeled.mk T' l₂))}
    (hM₂ : IsHandleCobordism G₂ (δ := δ T) (δ' := δ T') (col := fun x => col (G₂.label l₂ a x))
      (col' := fun y => col (l₂ y))
      (eqToHom (congrArg col (G₂.label_left l₂ a)) ≫ (φ a).hom ≫
        eqToHom (congrArg (fun b => (col b)ᘁ) (G₂.label_right l₂ a).symm)) M₂)
    {A : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G.label l a)))
      (decorationOf δ col (Labeled.mk T (G₂.label l₂ a)))}
    (hA : IsMorphismCobordism δ col f A)
    {B : DecoratedCobordism (decorationOf δ col (Labeled.mk S' l))
      (decorationOf δ col (Labeled.mk T' l₂))}
    (hB : IsMorphismCobordism δ col f' B) : map A ≫ map M₂ = map M ≫ map B := by
  obtain ⟨hw, P, Q, j, hj, hfig⟩ := id hM
  obtain ⟨hfw, h, h', hc, hc', hp, hq, hh⟩ := hf
  have hl := f.preservesLabels h hc
  have hl' := f'.preservesLabels h' hc'
  have rf := sameRays_decorationOf (δ := δ) (col := col)
    (X := Labeled.mk S (G.label l a)) (Y := Labeled.mk T (G₂.label l₂ a)) h hl
  have rg := sameRays_decorationOf (δ := δ) (col := col)
    (X := Labeled.mk S' l) (Y := Labeled.mk T' l₂) h' hl'
  let X := decorationOf δ col (Labeled.mk S (G.label l a))
  let X' := decorationOf δ col (Labeled.mk S' l)
  let Y := decorationOf δ col (Labeled.mk T (G₂.label l₂ a))
  let Y' := decorationOf δ col (Labeled.mk T' l₂)
  let k₀ : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier := h.1
  let k₀' : X'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y'.surface.carrier := h'.1
  have o₀ : X.surface.orientation.Preserves Y.surface.orientation k₀ := h.2.1
  have o₀' : X'.surface.orientation.Preserves Y'.surface.orientation k₀' := h'.2.1
  obtain ⟨g, hg⟩ := Skein.exists_carriedGraph (R := X) (S := X') (R' := Y) (S' := Y')
    (f := k₀) (g := k₀') M.graph o₀ o₀' rf rg
  set M₁ : DecoratedCobordism (decorationOf δ col (Labeled.mk T (G₂.label l₂ a)))
      (decorationOf δ col (Labeled.mk T' l₂)) := ⟨_, g, 0⟩ with hM₁def
  have hj₁ := hj.of_glued h h' G₂ hp hq hh
  have hM₁ : IsHandleCobordism G₂ (δ := δ T) (δ' := δ T') (col := fun x => col (G₂.label l₂ a x))
      (col' := fun y => col (l₂ y))
      (eqToHom (congrArg col (G₂.label_left l₂ a)) ≫ (φ a).hom ≫
        eqToHom (congrArg (fun b => (col b)ᘁ) (G₂.label_right l₂ a).symm)) M₁ := by
    refine ⟨rfl, h.1 ∘ P, h.1 ∘ Q, fun t x => j t (h.1.symm x), hj₁, ?_⟩
    refine (hg.trans hfig).trans ?_
    refine (handleFigure_eqToHom
      (D := (δ S).decorate (fun x => col (G.label l a x)) {p, q}ᶜ) j P Q (φ a).hom
      (congrArg col (G.label_left l a))
      (congrArg col (G.label_right l a).symm)).trans ?_
    refine ((handleFigure_of_glued (δ := δ S) (δ₂ := δ T) h hj hp hq
      (col := fun x => col (G.label l a x)) (col₂ := fun x => col (G₂.label l₂ a x))
      (fun x => congrArg col (hl x)) (φ a).hom).symm.trans ?_)
    exact (handleFigure_eqToHom (D := (δ T).decorate (fun x => col (G₂.label l₂ a x)) {p₂, q₂}ᶜ)
      (fun t x => j t (h.1.symm x)) (h.1 ∘ P) (h.1 ∘ Q) (φ a).hom
      (congrArg col (G₂.label_left l₂ a)) (congrArg col (G₂.label_right l₂ a).symm)).symm
  refine (congrArg (map A ≫ ·) (hM₁.map_eq hZ hM₂).symm).trans ?_
  obtain ⟨hwA, k, hk, hcylA⟩ := hA
  obtain ⟨hwB, k', hk', hcylB⟩ := hB
  refine Skein.map_square_of_diffeomorph hZ (M := M) (M' := M₁) (f := k₀) (g := k₀') o₀ o₀' rf rg
    (Diffeomorph.refl (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞) (Manifold.Orientation.preservesAt_id _)
    ⟨1, one_pos, fun v _ => ?_⟩ ⟨1, one_pos, fun v _ => ?_⟩
    ((BordismFigure.map_id_eq _).trans hg.symm)
    (Skein.isMappingCylinder_of_isotopic (Morphism.mk_eq_mk_iff.1 (hk.trans hc.symm)) hcylA)
    (Skein.isMappingCylinder_of_isotopic (Morphism.mk_eq_mk_iff.1 (hk'.trans hc'.symm)) hcylB)
    fun X Y hX hY => ?_
  · show M.toBordismB.inCollar v = M.toBordismB.inCollar (v.1, h.1.symm (h.1 v.2))
    exact congrArg (fun x => M.toBordismB.inCollar (v.1, x)) (h.1.symm_apply_apply v.2).symm
  · show M.toBordismB.outCollar v = M.toBordismB.outCollar (v.1, h'.1.symm (h'.1 v.2))
    exact congrArg (fun x => M.toBordismB.outCollar (v.1, x)) (h'.1.symm_apply_apply v.2).symm
  · rw [(carriesLagrangians_of_isHandleMap hj).weight_isGluing_left hX,
      (carriesLagrangians_of_isHandleMap (M := M₁) hj₁).weight_isGluing_right hY, hw, hwA, hwB,
      hfw]
    show 0 + _ = _ + 0
    ring

variable {hZ} {hfin : ∀ X : Labeled Λ, Module.Finite ℂ (obj (decorationOf δ col X))}

omit [Finite Λ] in
open Classical in
/-- **Handles respect the glueing of morphisms.** -/
theorem IsHandleGlueing.natural {G : S.Glueing p q c S'} {G₂ : T.Glueing p₂ q₂ c₂ T'}
    {l : S'.points → Λ} {l₂ : T'.points → Λ} (f' : Labeled.mk S' l ⟶ Labeled.mk T' l₂)
    (f : ∀ a, Labeled.mk S (G.label l a) ⟶ Labeled.mk T (G₂.label l₂ a))
    (hf : ∀ a, G.IsGluedMorphism G₂ (f a).toMorphism f'.toMorphism)
    {e e₂} (he : IsHandleGlueing φ hZ hfin G l e) (he₂ : IsHandleGlueing φ hZ hfin G₂ l₂ e₂)
    (x : (morphismFunctor hZ hfin).obj (Labeled.mk S' l)) (a : Λ) :
    e₂ ((morphismFunctor hZ hfin).map f' x) a = (morphismFunctor hZ hfin).map (f a) (e x a) := by
  obtain ⟨d, rfl⟩ := e.symm.surjective x
  rw [e.apply_symm_apply]
  induction d using DirectSum.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, DirectSum.add_apply, hv, hw]
  | of b y =>
    obtain ⟨M, hM, hMe⟩ := he b
    obtain ⟨M₂, hM₂, hMe₂⟩ := he₂ b
    obtain ⟨A, hA, hAe⟩ := exists_map_morphismFunctor_eq hZ hfin (f b)
    obtain ⟨B, hB, hBe⟩ := exists_map_morphismFunctor_eq hZ hfin f'
    have key : e₂.symm (DirectSum.lof ℂ Λ
        (fun b => (morphismFunctor hZ hfin).obj (Labeled.mk T (G₂.label l₂ b))) b
          ((morphismFunctor hZ hfin).map (f b) y)) =
        (morphismFunctor hZ hfin).map f' (e.symm (DirectSum.lof ℂ Λ
          (fun b => (morphismFunctor hZ hfin).obj (Labeled.mk S (G.label l b))) b y)) := by
      refine (hMe₂ _).trans ((congrArg _ (hAe y)).trans (Eq.trans ?_
        ((congrArg _ (hMe y)).trans (hBe _)).symm))
      exact congrArg (fun v => v.hom y) (map_handle_square hZ G G₂ (hf b) hM hM₂ hA hB)
    rw [← DirectSum.lof_eq_of ℂ, ← key, e₂.apply_symm_apply]
    by_cases hab : b = a
    · subst hab
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hab),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hab), map_zero]

omit [Finite Λ] in
/-- **Handles do not depend on the glueing map.** -/
theorem IsHandleGlueing.glueingMap {S'' : MarkedSurface}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {G : S.Glueing p q c S'} {G₂ : S.Glueing p q c' S''} {l : S'.points → Λ}
    {l₂ : S''.points → Λ} (f' : Labeled.mk S' l ⟶ Labeled.mk S'' l₂)
    (ι : ∀ a, Labeled.mk S (G.label l a) ⟶ Labeled.mk S (G₂.label l₂ a))
    (hι : ∀ a, (ι a).toMorphism = Morphism.id S)
    (hf : G.IsGluedMorphism G₂ (Morphism.id S) f'.toMorphism)
    {e e₂} (he : IsHandleGlueing φ hZ hfin G l e) (he₂ : IsHandleGlueing φ hZ hfin G₂ l₂ e₂)
    (x : (morphismFunctor hZ hfin).obj (Labeled.mk S' l)) (a : Λ) :
    e₂ ((morphismFunctor hZ hfin).map f' x) a = (morphismFunctor hZ hfin).map (ι a) (e x a) :=
  he.natural f' ι (fun b => (hι b).symm ▸ hf) he₂ x a

end FarTopology.ConformalBlocks

end
