/-
Functors on homotopy categories given on edges.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.PathHom
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Functors given on edges

An assignment of objects to the path components of the level `0` of a simplicial space and of
arrows to those of the level `1`, with the degenerate edges sent to identities and the triangles
to composites, gives a functor on the homotopy category. It is natural, full as soon as every
arrow is the arrow of an edge, and its value on a morphism is the arrow of the underlying edge.

## Main definitions and results

* `BraidedDualizability.FFT.EdgeFunctor`, `EdgeFunctor.functor`
* `EdgeFunctor.mk_map`, `EdgeFunctor.map_comp_functor`, `EdgeFunctor.full`
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace BraidedDualizability.FFT

/-- The two ends of the components of paths are equal. -/
theorem mapπ₀_ev_zero_eq_one {Z : SSet.{u}} (d : SSet.π₀ (pathSpace Z)) :
    SSet.mapπ₀ (pathSpace.ev Z 0) d = SSet.mapπ₀ (pathSpace.ev Z 1) d := by
  obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective d
  have he : ∀ i, SSet.yonedaEquiv.symm d ≫ pathSpace.ev Z i =
      SSet.const ((pathSpace.ev Z i).app (op ⦋0⦌) d) := fun i =>
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ d)).trans (SSet.yonedaEquiv_const _).symm))
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨_, he 0, he 1⟩
  exact SSet.π₀.sound e

/-- Homotopic legs of a homotopy fibre product have the same components. -/
theorem mapπ₀_hoPullback_fst_eq_snd {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (c : SSet.π₀ (hoPullback f g)) :
    SSet.mapπ₀ f (SSet.mapπ₀ (hoPullback.fst f g) c) =
      SSet.mapπ₀ g (SSet.mapπ₀ (hoPullback.snd f g) c) := by
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, hoPullback.condition₀,
    hoPullback.condition₁, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply]
  exact mapπ₀_ev_zero_eq_one _

variable {W W' : SimplicialObject SSet.{u}}

/-- The component of the edge of an arrow has the source and the target of the arrow. -/
theorem mapπ₀_vertex_fst {x y : (W _⦋0⦌) _⦋0⦌} (c : SSet.π₀ (mapSpace W x y)) :
    SSet.mapπ₀ (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (SSet.mapπ₀ (hoPullback.fst _ _) c) = SSet.π₀.mk x ∧
      SSet.mapπ₀ (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        (SSet.mapπ₀ (hoPullback.fst _ _) c) = SSet.π₀.mk y := by
  have h := mapπ₀_hoPullback_fst_eq_snd _ _ c
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  constructor
  · have h₁ := congrArg (SSet.mapπ₀ (fst (W _⦋0⦌) (W _⦋0⦌))) h
    rw [← SSet.mapπ₀_comp_apply, lift_fst, ← SSet.mapπ₀_comp_apply (lift (SSet.const x) _),
      lift_fst] at h₁
    exact h₁.trans ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ p)).trans
      ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (by simp [SimplexCategory.const_eq_id]))))
  · have h₁ := congrArg (SSet.mapπ₀ (snd (W _⦋0⦌) (W _⦋0⦌))) h
    rw [← SSet.mapπ₀_comp_apply, lift_snd, ← SSet.mapπ₀_comp_apply (lift (SSet.const x) _),
      lift_snd] at h₁
    exact h₁.trans ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ p)).trans
      ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (by simp [SimplexCategory.const_eq_id]))))

/-- An assignment of objects and arrows to components of vertices and edges, with degenerate
edges sent to identities and triangles to composites. -/
structure EdgeFunctor (W : SimplicialObject SSet.{u}) (C : Type*) [Category.{v} C] where
  /-- The objects. -/
  obj : SSet.π₀ (W _⦋0⦌) → C
  /-- The arrows. -/
  arrow : SSet.π₀ (W _⦋1⦌) → Arrow C
  left_arrow : ∀ z, (arrow z).left =
    obj (SSet.mapπ₀ (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) z)
  right_arrow : ∀ z, (arrow z).right =
    obj (SSet.mapπ₀ (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) z)
  arrow_σ : ∀ x, arrow (SSet.mapπ₀ (W.σ 0) x) = Arrow.mk (𝟙 (obj x))
  arrow_δ : ∀ t : SSet.π₀ (W _⦋2⦌), ∃ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z),
    arrow (SSet.mapπ₀ (W.δ 2) t) = Arrow.mk f ∧ arrow (SSet.mapπ₀ (W.δ 0) t) = Arrow.mk g ∧
      arrow (SSet.mapπ₀ (W.δ 1) t) = Arrow.mk (f ≫ g)

namespace EdgeFunctor

/-- An arrow between equal objects. -/
theorem mk_eqToHom_comp {C : Type*} [Category.{v} C] {X Y X' Y' : C} (h₁ : X = X') (f : X' ⟶ Y')
    (h₂ : Y' = Y) : Arrow.mk (eqToHom h₁ ≫ f ≫ eqToHom h₂) = Arrow.mk f := by
  subst h₁ h₂
  simp

variable {C : Type*} [Category.{v} C] (E : EdgeFunctor W C) {hW : IsSegalSpace W}

/-- The value at a morphism of the homotopy category. -/
def mapHom {p q : HoPoint hW} (c : p ⟶ q) :
    E.obj (SSet.π₀.mk p.point) ⟶ E.obj (SSet.π₀.mk q.point) :=
  eqToHom ((E.left_arrow _).trans (congrArg E.obj (mapπ₀_vertex_fst c).1)).symm ≫
    (E.arrow (SSet.mapπ₀ (hoPullback.fst _ _) c)).hom ≫
      eqToHom ((E.right_arrow _).trans (congrArg E.obj (mapπ₀_vertex_fst c).2))

/-- The value at a morphism is the arrow of its edge. -/
theorem mk_mapHom {p q : HoPoint hW} (c : p ⟶ q) :
    Arrow.mk (E.mapHom c) = E.arrow (SSet.mapπ₀ (hoPullback.fst _ _) c) :=
  mk_eqToHom_comp _ _ _

/-- Composable arrows with the arrows of two morphisms compose to their composite. -/
theorem mk_comp_eq {X X' Y Y' Z Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (hf : Arrow.mk f = Arrow.mk f') (hg : Arrow.mk g = Arrow.mk g') :
    Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') := by
  obtain rfl : X = X' := congrArg Comma.left hf
  obtain rfl : Y = Y' := congrArg Comma.right hf
  obtain rfl : Z = Z' := congrArg Comma.right hg
  rw [Arrow.mk_injective _ _ hf, Arrow.mk_injective _ _ hg]

variable (hW) in
/-- **The functor of an assignment on edges.** -/
def functor : HoPoint hW ⥤ C where
  obj p := E.obj (SSet.π₀.mk p.point)
  map := E.mapHom
  map_id p := by
    refine Arrow.mk_injective _ _ ?_
    rw [mk_mapHom]
    refine Eq.trans (congrArg E.arrow ?_) (E.arrow_σ _)
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    refine congrArg SSet.π₀.mk ?_
    exact (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _)
  map_comp {p q r} f g := by
    obtain ⟨t, h₂, h₀, h₁⟩ := HoPoint.isComposite_composite hW f g
    let c := SSet.mapπ₀ (hoPullback.fst _ _) (SSet.π₀.mk t)
    have face : ∀ {x y : (W _⦋0⦌) _⦋0⦌} (i : Fin 3) (u : SSet.π₀ (mapSpace W x y))
        (F : compSpace W p.point q.point r.point ⟶ mapSpace W x y),
        F ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ W.δ i →
        SSet.π₀.mk (F.app (op ⦋0⦌) t) = u →
        SSet.mapπ₀ (hoPullback.fst _ _) u = SSet.mapπ₀ (W.δ i) c := by
      intro x y i u F hF hu
      exact (congrArg (SSet.mapπ₀ _) (hu.symm.trans (SSet.mapπ₀_mk F t).symm)).trans
        ((SSet.mapπ₀_comp_apply _ _ _).symm.trans
          ((congrArg (fun k => SSet.mapπ₀ k (SSet.π₀.mk t)) hF).trans
            (SSet.mapπ₀_comp_apply _ _ _)))
    obtain ⟨X, Y, Z, a, b, ea, eb, ec⟩ := E.arrow_δ c
    refine Arrow.mk_injective _ _ ?_
    rw [mk_mapHom]
    refine (congrArg E.arrow (face 1 _ _ (hoPullback.map_fst _ _ _ _ _) h₁)).trans
      (ec.trans (mk_comp_eq ?_ ?_))
    · exact ea.symm.trans ((congrArg E.arrow
        (face 2 _ _ (hoPullback.map_fst _ _ _ _ _) h₂).symm).trans (E.mk_mapHom f).symm)
    · exact eb.symm.trans ((congrArg E.arrow
        (face 0 _ _ (hoPullback.map_fst _ _ _ _ _) h₀).symm).trans (E.mk_mapHom g).symm)

theorem functor_obj (p : HoPoint hW) : (E.functor hW).obj p = E.obj (SSet.π₀.mk p.point) :=
  rfl

/-- The value at a morphism, as an arrow. -/
theorem mk_map {p q : HoPoint hW} (c : p ⟶ q) :
    Arrow.mk ((E.functor hW).map c) = E.arrow (SSet.mapπ₀ (hoPullback.fst _ _) c) :=
  E.mk_mapHom c

/-- Assignments that correspond give functors that commute. -/
theorem map_comp_functor {C' : Type*} [Category.{v} C'] {hW' : IsSegalSpace W'}
    (E' : EdgeFunctor W' C') (φ : W ⟶ W') (G : C ⥤ C')
    (ho : ∀ x, E'.obj (SSet.mapπ₀ (φ.app (op ⦋0⦌)) x) = G.obj (E.obj x))
    (ha : ∀ z, E'.arrow (SSet.mapπ₀ (φ.app (op ⦋1⦌)) z) = G.mapArrow.obj (E.arrow z)) :
    HoPoint.map (hZ := hW) (hZ' := hW') φ ⋙ E'.functor hW' = E.functor hW ⋙ G := by
  refine CategoryTheory.Functor.ext (fun p => ?_) fun p q c => ?_
  · exact (congrArg E'.obj (SSet.mapπ₀_mk _ _).symm).trans (ho _)
  · refine Arrow.mk_injective _ _ ?_
    have h : Arrow.mk ((HoPoint.map (hZ' := hW') φ ⋙ E'.functor hW').map c) =
        Arrow.mk (G.map ((E.functor hW).map c)) := by
      refine (E'.mk_map _).trans (Eq.trans ?_ (congrArg G.mapArrow.obj (E.mk_map c)).symm)
      refine Eq.trans (congrArg E'.arrow ?_) (ha _)
      exact (SSet.mapπ₀_comp_apply (mapSpace.map φ p.point q.point) _ c).symm.trans
        ((congrArg (fun k => SSet.mapπ₀ k c) (hoPullback.map_fst _ _ _ _ _)).trans
          (SSet.mapπ₀_comp_apply _ _ c))
    exact h.trans (mk_eqToHom_comp _ _ _).symm

/-- An edge whose ends lie in the components of two points gives a morphism between them. -/
theorem exists_hom_fst_eq (p q : HoPoint hW) (z : SSet.π₀ (W _⦋1⦌))
    (hp : SSet.mapπ₀ (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) z = SSet.π₀.mk p.point)
    (hq : SSet.mapπ₀ (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) z = SSet.π₀.mk q.point) :
    ∃ c : p ⟶ q, SSet.mapπ₀ (hoPullback.fst _ _) c = z := by
  obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective z
  have := hW.1 0
  rw [SSet.mapπ₀_mk] at hp hq
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hp
  obtain ⟨δ⟩ := nonempty_edge_of_π₀_mk_eq _ hq
  obtain ⟨P, hP₀, hP₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨γ⟩
  obtain ⟨Q, hQ₀, hQ₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨δ⟩
  refine ⟨SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.mk (SSet.const e) (𝟙 _)
    (pathSpace.pair P Q) ?_ ?_)), ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [pathSpace.pair_ev, hP₀, SSet.const_comp]
    · simp [pathSpace.pair_ev, hQ₀, SSet.const_comp]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [pathSpace.pair_ev, hP₁]
    · simp [pathSpace.pair_ev, hQ₁]
  · exact (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans
        (SSet.yonedaEquiv_const _)))

/-- The functor is full when every arrow between values is the arrow of an edge between them. -/
theorem full (h : ∀ (x y : SSet.π₀ (W _⦋0⦌)) (f : E.obj x ⟶ E.obj y), ∃ z,
    SSet.mapπ₀ (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) z = x ∧
      SSet.mapπ₀ (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) z = y ∧
        E.arrow z = Arrow.mk f) : (E.functor hW).Full where
  map_surjective {p q} f := by
    obtain ⟨z, hx, hy, hz⟩ := h _ _ f
    obtain ⟨c, hc⟩ := exists_hom_fst_eq p q z hx hy
    exact ⟨c, Arrow.mk_injective _ _ ((E.mk_map c).trans ((congrArg E.arrow hc).trans hz))⟩

end EdgeFunctor

end BraidedDualizability.FFT

end
