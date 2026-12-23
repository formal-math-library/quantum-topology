import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Core

/-!
# Squares of functors that are equivalences onto a categorical pullback

A strictly commuting square of functors is such a square when morphisms are compatible pairs and
every pair of objects with isomorphic images comes, up to compatible isomorphisms, from the corner.
The property is inherited by cores and by categories of chains.
-/

universe w

open CategoryTheory

namespace BraidedDualizability.BrTensModel.Universe

variable {W X Y Z : Type w} [Category.{w} W] [Category.{w} X] [Category.{w} Y] [Category.{w} Z]

/-- The comparison of the corner of a commuting square with the categorical pullback is fully
faithful and essentially surjective. -/
structure IsCategoricalPullback (p : W ⥤ X) (q : W ⥤ Y) (f : X ⥤ Z) (g : Y ⥤ Z)
    (w : p ⋙ f = q ⋙ g) : Prop where
  /-- A morphism of the corner is known by its two images. -/
  hom_ext : ∀ {a b : W} (u v : a ⟶ b), p.map u = p.map v → q.map u = q.map v → u = v
  /-- Compatible morphisms come from one morphism. -/
  exists_hom : ∀ (a b : W) (u : p.obj a ⟶ p.obj b) (v : q.obj a ⟶ q.obj b),
    f.map u ≫ eqToHom (Functor.congr_obj w b) = eqToHom (Functor.congr_obj w a) ≫ g.map v →
      ∃ c : a ⟶ b, p.map c = u ∧ q.map c = v
  /-- Objects with isomorphic images come from the corner, compatibly. -/
  exists_obj : ∀ (x : X) (y : Y) (e : f.obj x ≅ g.obj y), ∃ (a : W) (ex : p.obj a ≅ x)
    (ey : q.obj a ≅ y), f.map ex.hom ≫ e.hom = eqToHom (Functor.congr_obj w a) ≫ g.map ey.hom

namespace IsCategoricalPullback

variable {p : W ⥤ X} {q : W ⥤ Y} {f : X ⥤ Z} {g : Y ⥤ Z} {w : p ⋙ f = q ⋙ g}

theorem core_hom_eqToHom {T : Type w} [Category.{w} T] {s t : Core T} (h : s = t) :
    (eqToHom h).iso.hom = eqToHom (congrArg Core.of h) := by
  subst h; rfl

theorem map_inv_compat {x x' : X} {y y' : Y} (u : x ≅ x') (v : y ≅ y') {r : f.obj x ⟶ g.obj y}
    {r' : f.obj x' ⟶ g.obj y'} (e : f.map u.hom ≫ r' = r ≫ g.map v.hom) :
    f.map u.inv ≫ r = r' ≫ g.map v.inv := by
  rw [← cancel_epi (f.map u.hom), ← f.map_comp_assoc, Iso.hom_inv_id, f.map_id, Category.id_comp,
    ← Category.assoc, e, Category.assoc, ← g.map_comp, Iso.hom_inv_id, g.map_id, Category.comp_id]

/-- The square of cores. -/
theorem core (h : IsCategoricalPullback p q f g w) :
    IsCategoricalPullback p.core q.core f.core g.core (congrArg Functor.core w) where
  hom_ext u v hp hq := Core.hom_ext (h.hom_ext _ _ (congrArg (fun t ↦ t.iso.hom) hp)
    (congrArg (fun t ↦ t.iso.hom) hq))
  exists_hom a b u v huv := by
    let u' : p.obj a.of ≅ p.obj b.of := u.iso
    let v' : q.obj a.of ≅ q.obj b.of := v.iso
    have e : f.map u'.hom ≫ eqToHom (Functor.congr_obj w b.of) =
        eqToHom (Functor.congr_obj w a.of) ≫ g.map v'.hom := by
      have := congrArg (fun t ↦ CoreHom.iso t |>.hom) huv
      simp [core_hom_eqToHom] at this
      exact this
    obtain ⟨c, hc, hc'⟩ := h.exists_hom a.of b.of _ _ e
    obtain ⟨d, hd, hd'⟩ := h.exists_hom b.of a.of u'.inv v'.inv (map_inv_compat u' v' e)
    refine ⟨⟨⟨c, d, h.hom_ext _ _ ?_ ?_, h.hom_ext _ _ ?_ ?_⟩⟩, Core.hom_ext hc, Core.hom_ext hc'⟩
      <;> simp only [Functor.map_comp, hc, hc', hd, hd'] <;> simp
  exists_obj x y e := by
    obtain ⟨a, ex, ey, he⟩ := h.exists_obj x.of y.of e.hom.iso
    refine ⟨⟨a⟩, Core.isoMk (x := p.core.obj ⟨a⟩) ex, Core.isoMk (x := q.core.obj ⟨a⟩) ey,
      Core.hom_ext ?_⟩
    simp [core_hom_eqToHom]
    exact he

/-- The square of categories of chains. -/
theorem chains (h : IsCategoricalPullback p q f g w) (n : ℕ) :
    IsCategoricalPullback (p.mapComposableArrows n) (q.mapComposableArrows n)
      (f.mapComposableArrows n) (g.mapComposableArrows n)
      (congrArg (fun F : W ⥤ Z ↦ F.mapComposableArrows n) w) where
  hom_ext u v hp hq := NatTrans.ext (funext fun i ↦
    h.hom_ext _ _ (NatTrans.congr_app hp i) (NatTrans.congr_app hq i))
  exists_hom a b u v huv := by
    have e : ∀ i, f.map (u.app i) ≫ eqToHom (Functor.congr_obj w (b.obj i)) =
        eqToHom (Functor.congr_obj w (a.obj i)) ≫ g.map (v.app i) := fun i ↦ by
      have := NatTrans.congr_app huv i
      simp [eqToHom_app] at this
      exact this
    choose c hc hc' using fun i ↦ h.exists_hom (a.obj i) (b.obj i) _ _ (e i)
    refine ⟨ComposableArrows.homMk c fun i hi ↦ h.hom_ext _ _ ?_ ?_,
      NatTrans.ext (funext fun i ↦ hc i), NatTrans.ext (funext fun i ↦ hc' i)⟩
    · rw [p.map_comp, p.map_comp, hc, hc]
      exact u.naturality _
    · rw [q.map_comp, q.map_comp, hc', hc']
      exact v.naturality _
  exists_obj x y e := by
    let e' : ∀ i, f.obj (x.obj i) ≅ g.obj (y.obj i) := fun i ↦ e.app i
    choose a ex ey he using fun i ↦ h.exists_obj (x.obj i) (y.obj i) (e' i)
    have hm : ∀ i : Fin n, f.map ((ex i.castSucc).hom ≫ x.map (homOfLE i.castSucc_le_succ) ≫
        (ex i.succ).inv) ≫ eqToHom (Functor.congr_obj w _) = eqToHom (Functor.congr_obj w _) ≫
          g.map ((ey i.castSucc).hom ≫ y.map (homOfLE i.castSucc_le_succ) ≫ (ey i.succ).inv) :=
      fun i ↦ by
        have h₂ := map_inv_compat (f := f) (g := g) (ex i.succ) (ey i.succ) (he i.succ)
        have h₃ : f.map (x.map (homOfLE i.castSucc_le_succ)) ≫ (e' i.succ).hom =
            (e' i.castSucc).hom ≫ g.map (y.map (homOfLE i.castSucc_le_succ)) :=
          e.hom.naturality (homOfLE i.castSucc_le_succ)
        simp only [Functor.map_comp, Category.assoc, h₂]
        rw [reassoc_of% h₃, reassoc_of% (he i.castSucc)]
    choose m hp hq using fun i ↦ h.exists_hom _ _ _ _ (hm i)
    refine ⟨ComposableArrows.mkOfObjOfMapSucc a m, ComposableArrows.isoMk ex fun i hi ↦ ?_,
      ComposableArrows.isoMk ey fun i hi ↦ ?_, NatTrans.ext (funext fun i ↦ ?_)⟩
    · change p.map ((ComposableArrows.mkOfObjOfMapSucc a m).map' i (i + 1)) ≫ _ = _
      rw [ComposableArrows.mkOfObjOfMapSucc_map_succ a m i hi]
      refine (congrArg (· ≫ _) (hp ⟨i, hi⟩)).trans ?_
      simp
      rfl
    · change q.map ((ComposableArrows.mkOfObjOfMapSucc a m).map' i (i + 1)) ≫ _ = _
      rw [ComposableArrows.mkOfObjOfMapSucc_map_succ a m i hi]
      refine (congrArg (· ≫ _) (hq ⟨i, hi⟩)).trans ?_
      simp
      rfl
    · simp [eqToHom_app]
      exact he i

end IsCategoricalPullback

end BraidedDualizability.BrTensModel.Universe
