import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.DiagramSegal
import Canon.PrTensor.Presentation.Proofs.Model.LevelHomTransport
import Canon.PrTensor.Presentation.Proofs.Model.MoritaCondition
import Canon.PrTensor.Presentation.Proofs.Model.StringColumn

/-!
# Lifting isomorphisms at points

An isomorphism of the restrictions of a morphism or a string of level diagrams to distinct points
lifts to the morphism or the string. Over no point all strings of length zero are isomorphic.

## Main results

* `BraidedDualizability.TensModel.LevelCondition.exists_lift_points`: isomorphisms at points lift.
* `BraidedDualizability.TensModel.moritaCondition.nonempty_iso_zero`: over no point there is one
  string of length zero up to isomorphism.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k] {C : LevelCondition k} {m : ℕ} {P R ι : Type} [Preorder P]
  [Preorder R]

/-- Icons are equal up to the identification of their targets when their components are. -/
theorem LevelHom.heq_of_cells {L L' : LevelData k m P} {F G G' : LevelHom L L'} (h : G = G')
    {u : F ⟶ G} {v : F ⟶ G'}
    (w : ∀ S i j e, HEq ((u.app S).app i j e) ((v.app S).app i j e)) : HEq u v := by
  subst h
  exact heq_of_eq (LevelHom.hom_ext fun S ↦ CollageHom.hom_ext fun i j e ↦ eq_of_heq (w S i j e))

/-- Isomorphisms of the restrictions of a morphism of level diagrams to distinct points lift. -/
theorem LevelHom.exists_lift_points {L L' : LevelData k m P} (F : LevelHom L L')
    (f : ι → Fin 1 →o P) (hf : Function.Injective fun i ↦ f i 0)
    (G : ∀ i, LevelHom (L.pullback (ColourMap.id m) (f i)) (L'.pullback (ColourMap.id m) (f i)))
    (e : ∀ i, F.pullback (ColourMap.id m) (f i) ≅ G i) :
    ∃ (F' : LevelHom L L') (u : F ≅ F'), ∀ i, F'.pullback (ColourMap.id m) (f i) = G i ∧
      HEq ((LevelHom.pullbackFunctor (ColourMap.id m) (f i)).map u.hom) (e i).hom := by
  have M : ∀ S a b (h : a ≤ b), ∃ (A : (L.collage S).Cell a b h ⥤ (L'.collage S).Cell a b h)
      (q : (F.hom S).app a b h ≅ A), ∀ i, a = f i 0 → b = f i 0 →
        HEq A (((G i).hom S).app 0 0 le_rfl) ∧
          HEq q (LevelString.cellIso (e i) S (le_refl (0 : Fin 1))) := by
    intro S a b h
    by_cases hh : ∃ i, a = f i 0 ∧ b = f i 0
    · obtain ⟨i, rfl, rfl⟩ := hh
      refine ⟨_, LevelString.cellIso (e i) S (le_refl (0 : Fin 1)), fun i' h₁ _ ↦ ?_⟩
      obtain rfl := hf h₁
      exact ⟨HEq.rfl, HEq.rfl⟩
    · exact ⟨_, Iso.refl _, fun i h₁ h₂ ↦ absurd ⟨i, h₁, h₂⟩ hh⟩
  choose A q hq using M
  refine ⟨_, F.transportFunctorsIso A q, fun i ↦ ?_⟩
  have w : ∀ S a b (h : a ≤ b),
      (((F.transportFunctors A q).pullback (ColourMap.id m) (f i)).hom S).app a b h =
        ((G i).hom S).app a b h := by
    intro S a b h
    obtain rfl := Subsingleton.elim a 0
    obtain rfl := Subsingleton.elim b 0
    exact eq_of_heq (hq S _ _ _ i rfl rfl).1
  have hu : ∀ S a b (h : a ≤ b), HEq
      ((((LevelHom.pullbackFunctor (ColourMap.id m) (f i)).map
        (F.transportFunctorsIso A q).hom).app S).app a b h) (((e i).hom.app S).app a b h) := by
    intro S a b h
    obtain rfl := Subsingleton.elim a 0
    obtain rfl := Subsingleton.elim b 0
    have key : ∀ {X Y : Type (u + 1)} [Category.{u} X] [Category.{u} Y] {F₀ F₁ F₂ : X ⥤ Y}
        {p : F₀ ≅ F₁} {t : F₀ ≅ F₂}, F₁ = F₂ → HEq p t → HEq p.hom t.hom := by
      intro X Y _ _ F₀ F₁ F₂ p t h₁ h₂
      subst h₁
      rw [eq_of_heq h₂]
    exact key (w S 0 0 le_rfl) (hq S _ _ _ i rfl rfl).2
  have E : (F.transportFunctors A q).pullback (ColourMap.id m) (f i) = G i := by
    refine LevelHom.eq_of_icon w ((LevelHom.pullbackFunctor (ColourMap.id m) (f i)).map
      (F.transportFunctorsIso A q).inv ≫ (e i).hom) fun S a b h ↦ ?_
    have key : ∀ {X Y : Type (u + 1)} [Category.{u} X] [Category.{u} Y] {F₀ F₁ F₂ : X ⥤ Y}
        (p : F₀ ≅ F₁) (t : F₀ ⟶ F₂) (h₁ : F₁ = F₂), HEq p.hom t →
          p.inv ≫ t = eqToHom h₁ := by
      intro X Y _ _ F₀ F₁ F₂ p t h₁ h₂
      subst h₁
      cases eq_of_heq h₂
      simp
    exact key (LevelString.cellIso
      ((LevelHom.pullbackFunctor (ColourMap.id m) (f i)).mapIso (F.transportFunctorsIso A q)) S h)
        _ (w S a b h) (hu S a b h)
  exact ⟨E, LevelHom.heq_of_cells E hu⟩

namespace LevelCondition

/-- Isomorphisms of the restrictions of a string to distinct points lift. -/
theorem exists_lift_points (f : ι → Fin 1 →o P) (hf : Function.Injective fun i ↦ f i 0)
    (x : C.StringCat m P R) (w : ι → C.StringCat m (Fin 1) R)
    (e : ∀ i, (restrictStrings (ColourMap.id m) (f i) OrderHom.id).obj x ≅ w i) :
    ∃ (x' : C.StringCat m P R) (u : x ≅ x'), ∀ i,
      (restrictStrings (ColourMap.id m) (f i) OrderHom.id).obj x' = w i ∧
        HEq ((restrictStrings (ColourMap.id m) (f i) OrderHom.id).map u.hom) (e i).hom := by
  obtain ⟨V, s⟩ := x
  have hw : ∀ i, ∃ (t : C.StringsWith fun β ↦ (V β).pullback (ColourMap.id m) (f i))
      (η : s.pullback (ColourMap.id m) (f i) OrderHom.id ≅ t),
      w i = ⟨_, t⟩ ∧
        HEq (e i).hom ((C.stringIncl fun β ↦ (V β).pullback (ColourMap.id m) (f i)).map η.hom) := by
    intro i
    generalize w i = w₀, e i = e₀
    obtain ⟨W, t⟩ := w₀
    obtain rfl : (fun β ↦ (V β).pullback (ColourMap.id m) (f i)) = W := fst_eq e₀.hom
    exact ⟨t, (C.stringIncl _).preimageIso e₀, rfl,
      heq_of_eq ((C.stringIncl _).map_preimage e₀.hom).symm⟩
  choose t η hw he using hw
  have M := fun (β γ : R) (h : β ≤ γ) ↦ LevelHom.exists_lift_points (s.map h) f hf
    (fun i ↦ (t i).map h) fun i ↦ LevelString.appIso (η i) h
  choose F q hF using M
  refine ⟨⟨V, s.transport (fun {β γ} h ↦ F β γ h) fun {β γ} h ↦ q β γ h⟩,
    (C.stringIncl V).mapIso (s.transportIso _ _), fun i ↦ ?_⟩
  have E : (s.transport (fun {β γ} h ↦ F β γ h) fun {β γ} h ↦ q β γ h).pullback
      (ColourMap.id m) (f i) OrderHom.id = t i := by
    refine LevelString.eq_of_app (fun {β γ} h ↦ (hF β γ h i).1)
      ((LevelString.pullbackFunctor (ColourMap.id m) (f i) OrderHom.id).map
        (s.transportIso (fun {β γ} h ↦ F β γ h) fun {β γ} h ↦ q β γ h).inv ≫ (η i).hom)
      fun {β γ} h ↦ ?_
    have key : ∀ {X : Type (u + 1)} [Category.{u + 1} X] {a b b' : X} (p : a ≅ b) (r : a ⟶ b')
        (hb : b = b'),
        HEq p.hom r → p.inv ≫ r = eqToHom hb := by
      intro X _ a b b' p r hb hp
      subst hb
      cases eq_of_heq hp
      simp
    exact key (LevelString.appIso ((LevelString.pullbackFunctor (ColourMap.id m) (f i)
      OrderHom.id).mapIso (s.transportIso (fun {β γ} h ↦ F β γ h) fun {β γ} h ↦ q β γ h)) h) _
        (hF β γ h i).1 (hF β γ h i).2
  refine ⟨(congrArg (Sigma.mk fun β ↦ (V β).pullback (ColourMap.id m) (f i)) E).trans (hw i).symm,
    ?_⟩
  have key : ∀ (z : C.StringsWith fun β ↦ (V β).pullback (ColourMap.id m) (f i))
      (v : s.pullback (ColourMap.id m) (f i) OrderHom.id ⟶ z), z = t i →
      (∀ {β γ : R} (h : β ≤ γ), HEq (v.app h) ((η i).hom.app h)) →
      HEq ((C.stringIncl fun β ↦ (V β).pullback (ColourMap.id m) (f i)).map v)
        ((C.stringIncl fun β ↦ (V β).pullback (ColourMap.id m) (f i)).map (η i).hom) := by
    intro z v hz hv
    subst hz
    rw [show v = (η i).hom from LevelString.hom_ext fun h ↦ eq_of_heq (hv h)]
  exact (key _ _ E fun {β γ} h ↦ (hF β γ h i).2).trans (he i).symm

end LevelCondition

namespace moritaCondition

/-- Over no point two strings of length `0` are isomorphic. -/
theorem nonempty_iso_of_card_zero (x y : (moritaCondition k).StringCat 0 P (Fin 1)) :
    Nonempty (x ≅ y) := by
  obtain ⟨V, s⟩ := x
  obtain ⟨W, t⟩ := y
  obtain rfl : V = W := funext fun _ ↦ Subsingleton.elim _ _
  obtain ⟨i⟩ := LevelString.nonempty_iso_of_subsingleton s t
  exact ⟨(LevelCondition.stringIncl V).mapIso i⟩

/-- Isomorphisms of the ends of an edge of strings lift. -/
theorem exists_lift_ends {b : ℕ} (x : (moritaCondition k).stringDiagram.cat 1 1 b)
    (w : Fin 2 → (moritaCondition k).stringDiagram.cat 1 0 b)
    (e : ∀ i : Fin 2,
      ((moritaCondition k).stringDiagram.restrA 1 (SimplexCategory.δ i) b).obj x ≅ w i) :
    ∃ (x' : (moritaCondition k).stringDiagram.cat 1 1 b) (u : x ≅ x'), ∀ i : Fin 2,
      ((moritaCondition k).stringDiagram.restrA 1 (SimplexCategory.δ i) b).obj x' = w i ∧
        HEq (((moritaCondition k).stringDiagram.restrA 1 (SimplexCategory.δ i) b).map u.hom)
          (e i).hom :=
  LevelCondition.exists_lift_points (fun i ↦ (SimplexCategory.δ i).toOrderHom)
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all <;> exact absurd h (by decide))
    x w e

/-- Over no point there is at most one diagram up to isomorphism. -/
theorem nonempty_iso_zero {a : ℕ} (x y : (moritaCondition k).stringDiagram.cat 0 a 0) :
    Nonempty (x ≅ y) :=
  nonempty_iso_of_card_zero (P := Fin (a + 1)) x y

end moritaCondition

end BraidedDualizability.TensModel

end
