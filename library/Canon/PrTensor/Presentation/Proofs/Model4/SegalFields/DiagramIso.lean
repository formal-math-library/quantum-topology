import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Diagram

/-!
# Transfer of the conditions on diagrams of strings along isomorphisms

A natural isomorphism of diagrams of categories consists of isomorphisms of categories that
commute strictly with restriction, so the conditions on diagrams of strings pass along it.

## Main results

* `BraidedDualizability.BrTensModel.isStringColumn_of_iso`
* `BraidedDualizability.BrTensModel.isStringDiagram_of_iso`
* `BraidedDualizability.BrTensModel.isSegalDiagram_of_iso`
-/

universe w v' u'

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

namespace CatIso

/-- A morphism between equal ends. -/
def castHom {C : Type*} [Category C] {a b a' b' : C} (ha : a = a') (hb : b = b') (f : a ⟶ b) :
    a' ⟶ b' :=
  eqToHom ha.symm ≫ f ≫ eqToHom hb

/-- A morphism between equal ends is the given one. -/
theorem castHom_heq {C : Type*} [Category C] {a b a' b' : C} (ha : a = a') (hb : b = b')
    (f : a ⟶ b) : HEq (castHom ha hb f) f := by
  subst ha; subst hb
  exact heq_of_eq (by simp [castHom])

/-- An isomorphism between equal ends. -/
def castIso {C : Type*} [Category C] {a b a' b' : C} (ha : a = a') (hb : b = b') (f : a ≅ b) :
    a' ≅ b' :=
  eqToIso ha.symm ≪≫ f ≪≫ eqToIso hb

/-- An isomorphism between equal ends is the given one. -/
theorem castIso_hom_heq {C : Type*} [Category C] {a b a' b' : C} (ha : a = a') (hb : b = b')
    (f : a ≅ b) : HEq (castIso ha hb f).hom f.hom := by
  subst ha; subst hb
  exact heq_of_eq (by simp [castIso])

/-- Functors respect equality of morphisms between equal ends. -/
theorem map_heq {C D : Type*} [Category C] [Category D] (R : C ⥤ D) {a b a' b' : C} (ha : a = a')
    (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'} (h : HEq f g) : HEq (R.map f) (R.map g) := by
  subst ha; subst hb; cases h; rfl

/-- Equal functors have equal values on morphisms. -/
theorem map_heq_of_eq {C D : Type*} [Category C] [Category D] {R R' : C ⥤ D} (e : R = R') {a b : C}
    (f : a ⟶ b) : HEq (R.map f) (R'.map f) := by
  subst e; rfl

variable {J : Type u'} [Category.{v'} J] {F F' : J ⥤ Cat.{w, w}} (e : F' ≅ F)

/-- A component of an isomorphism of diagrams as a functor. -/
abbrev app (j : J) : F'.obj j ⥤ F.obj j := (e.hom.app j).toFunctor

instance (j : J) : (app e j).IsEquivalence :=
  (Cat.equivOfIso (e.app j)).isEquivalence_functor

theorem app_invApp (j : J) (x : F.obj j) : (app e j).obj ((e.inv.app j).toFunctor.obj x) = x :=
  Functor.congr_obj (congrArg Cat.Hom.toFunctor (e.inv_hom_id_app j)) x

theorem invApp_app (j : J) (x : F'.obj j) : (e.inv.app j).toFunctor.obj ((app e j).obj x) = x :=
  Functor.congr_obj (congrArg Cat.Hom.toFunctor (e.hom_inv_id_app j)) x

theorem obj_injective {j : J} {x y : F'.obj j} (h : (app e j).obj x = (app e j).obj y) : x = y := by
  rw [← invApp_app e j x, ← invApp_app e j y, h]

theorem obj_surjective {j : J} (y : F.obj j) : ∃ x, (app e j).obj x = y :=
  ⟨_, app_invApp e j y⟩

theorem restr_eq {i j : J} (u : i ⟶ j) :
    (F'.map u).toFunctor ⋙ app e j = app e i ⋙ (F.map u).toFunctor :=
  congrArg Cat.Hom.toFunctor (e.hom.naturality u)

theorem restr_obj {i j : J} (u : i ⟶ j) (x : F'.obj i) :
    (app e j).obj ((F'.map u).toFunctor.obj x) = (F.map u).toFunctor.obj ((app e i).obj x) :=
  Functor.congr_obj (restr_eq e u) x

theorem restr_map {i j : J} (u : i ⟶ j) {x y : F'.obj i} (f : x ⟶ y) :
    HEq ((app e j).map ((F'.map u).toFunctor.map f))
      ((F.map u).toFunctor.map ((app e i).map f)) :=
  map_heq_of_eq (restr_eq e u) f

/-- An isomorphism of images is the image of one. -/
noncomputable def isoOfApp {j : J} {a b : F'.obj j} {a' b' : F.obj j} (ha : a' = (app e j).obj a)
    (hb : b' = (app e j).obj b) (f : a' ≅ b') : a ≅ b :=
  (app e j).preimageIso (castIso ha hb f)

theorem map_isoOfApp {j : J} {a b : F'.obj j} {a' b' : F.obj j} (ha : a' = (app e j).obj a)
    (hb : b' = (app e j).obj b) (f : a' ≅ b') :
    HEq ((app e j).map (isoOfApp e ha hb f).hom) f.hom := by
  rw [isoOfApp, Functor.preimageIso_hom, Functor.map_preimage]
  exact castIso_hom_heq ha hb f

theorem heq_of_map {j : J} {a b a' b' : F'.obj j} {f : a ⟶ b} {g : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (h : HEq ((app e j).map f) ((app e j).map g)) : HEq f g := by
  subst ha; subst hb
  exact heq_of_eq ((app e j).map_injective (eq_of_heq h))

theorem eq_of_restr {i j : J} (u : i ⟶ j) {x y : F'.obj i} {f : x ⟶ y}
    {g : (F'.map u).toFunctor.obj x ⟶ (F'.map u).toFunctor.obj y}
    (h : HEq ((F.map u).toFunctor.map ((app e i).map f)) ((app e j).map g)) :
    (F'.map u).toFunctor.map f = g :=
  (app e j).map_injective (eq_of_heq ((restr_map e u f).trans h))

theorem restr_congr {i j : J} (u : i ⟶ j) {x y : F'.obj i} {f g : x ⟶ y}
    (h : (F'.map u).toFunctor.map f = (F'.map u).toFunctor.map g) :
    (F.map u).toFunctor.map ((app e i).map f) = (F.map u).toFunctor.map ((app e i).map g) :=
  eq_of_heq ((restr_map e u f).symm.trans (by rw [h]; exact restr_map e u g))

end CatIso

open CatIso

section Column

variable {C C' : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}}

/-- The conditions on a simplicial category of strings pass along isomorphisms. -/
theorem isStringColumn_of_iso (h : Universe.IsStringColumn C) (e : C' ≅ C) :
    Universe.IsStringColumn C' where
  isThin a b := ⟨fun f g ↦ (app e _).map_injective
    ((h.isThin ((app e _).obj a) ((app e _).obj b)).elim _ _)⟩
  isGroupoid := ⟨fun f ↦
    haveI := h.isGroupoid.all_isIso ((app e _).map f)
    isIso_of_reflects_iso f (app e _)⟩
  exists_lift {n} i x y f := by
    obtain ⟨x₁, ⟨u⟩, hx₁⟩ := h.exists_lift i ((app e _).obj x) ((app e _).obj y)
      (castIso (restr_obj e _ x) rfl ((app e _).mapIso f))
    obtain ⟨x', rfl⟩ := obj_surjective e x₁
    exact ⟨x', ⟨isoOfApp e rfl rfl u⟩, obj_injective e ((restr_obj e _ x').trans hx₁)⟩
  hom_ext u v hu hv := (app e _).map_injective
    (h.hom_ext _ _ (restr_congr e _ hu) (restr_congr e _ hv))
  exists_hom {n x y} u v := by
    obtain ⟨w, hw, hw'⟩ := h.exists_hom (x := (app e _).obj x) (y := (app e _).obj y)
      (castHom (restr_obj e _ x) (restr_obj e _ y) ((app e _).map u))
      (castHom (restr_obj e _ x) (restr_obj e _ y) ((app e _).map v))
    obtain ⟨w', rfl⟩ := (app e _).map_surjective w
    exact ⟨w', eq_of_restr e _ ((heq_of_eq hw).trans (castHom_heq _ _ _)),
      eq_of_restr e _ ((heq_of_eq hw').trans (castHom_heq _ _ _))⟩
  exists_obj {n} x y hxy := by
    obtain ⟨z, ⟨u⟩, ⟨v⟩⟩ := h.exists_obj ((app e _).obj x) ((app e _).obj y)
      ((restr_obj e _ x).symm.trans
        ((congrArg (app e _).obj hxy).trans (restr_obj e _ y)))
    obtain ⟨z', rfl⟩ := obj_surjective e z
    exact ⟨z', ⟨isoOfApp e (restr_obj e _ z').symm rfl u⟩,
      ⟨isoOfApp e (restr_obj e _ z').symm rfl v⟩⟩

/-- An edge whose image is invertible is invertible. -/
theorem isInvertibleString_of_iso (e : C' ≅ C) {f : C'.obj (op ⦋1⦌)}
    (h : Universe.IsInvertibleString C ((app e _).obj f)) : Universe.IsInvertibleString C' f := by
  obtain ⟨⟨s, z, ⟨u⟩, ⟨v⟩⟩, t, z₁, ⟨u₁⟩, ⟨v₁⟩⟩ := h
  obtain ⟨s', rfl⟩ := obj_surjective e s
  obtain ⟨t', rfl⟩ := obj_surjective e t
  obtain ⟨z', rfl⟩ := obj_surjective e z
  obtain ⟨z₁', rfl⟩ := obj_surjective e z₁
  exact ⟨⟨s', z', ⟨isoOfApp e (restr_obj e _ s').symm rfl u⟩,
      ⟨isoOfApp e (restr_obj e _ s').symm (restr_obj e _ z').symm v⟩⟩,
    t', z₁', ⟨isoOfApp e (restr_obj e _ t').symm rfl u₁⟩,
      ⟨isoOfApp e (restr_obj e _ t').symm (restr_obj e _ z₁').symm v₁⟩⟩

end Column

section Diagram

variable {P P' : Universe.TensorMoritaDiagram.{w}}

/-- An isomorphism of diagrams of strings on a column. -/
def columnIso (e : P' ≅ P) (γ : Canon.SegalGamma) (a : SimplexCategoryᵒᵖ) :
    P'.column γ a ≅ P.column γ a :=
  Functor.isoWhiskerLeft (Prod.sectR a SimplexCategoryᵒᵖ)
    (Functor.isoWhiskerLeft (Prod.sectR γ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)) e)

/-- The column conditions on a diagram of strings pass along isomorphisms. -/
theorem isStringDiagram_of_iso (h : P.IsStringDiagram) (e : P' ≅ P) : P'.IsStringDiagram where
  isStringColumn γ a := isStringColumn_of_iso (h.isStringColumn γ a) (columnIso e γ a)
  isInvertibleString γ _ :=
    isInvertibleString_of_iso (columnIso e γ _) (h.isInvertibleString γ _)
  isGroupoid γ b := ⟨fun f ↦
    haveI := (h.isGroupoid γ b).all_isIso ((app (columnIso e γ (op ⦋0⦌)) b).map f)
    isIso_of_reflects_iso f (app (columnIso e γ (op ⦋0⦌)) b)⟩

/-- The last vertex of the front of a string is the first vertex of its last edge. -/
theorem restrLast_front_eq (P : Universe.TensorMoritaDiagram.{w}) {m a b : ℕ}
    (x : P.cat m (a + 1) b) :
    (P.restrLast m a b).obj ((P.restrFront m a b).obj x) =
      (P.restrFirst m b).obj ((P.restrBack m a b).obj x) :=
  Functor.congr_obj
    (show P.restrFront m a b ⋙ P.restrLast m a b = P.restrBack m a b ⋙ P.restrFirst m b by
      refine congrArg Cat.Hom.toFunctor ((P.map_comp _ _).symm.trans ((congrArg P.map ?_).trans
        (P.map_comp _ _)))
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      exact congrArg Quiver.Hom.op (Canon.SimplicialSpace.frontIncl_comp_last a 1)) x

/-- Strings with the same ends have images with the same ends. -/
theorem sameEnds_app (e : P' ≅ P) {m a : ℕ} {f g : P'.cat m a 1} (h : P'.SameEnds f g) :
    P.SameEnds ((app e _).obj f) ((app e _).obj g) := fun i ↦
  (h i).map fun u ↦ castIso (restr_obj e _ f) (restr_obj e _ g) ((app e _).mapIso u)

/-- The conditions for the Segal property pass along isomorphisms of diagrams. -/
theorem isSegalDiagram_of_iso (h : P.IsSegalDiagram) (e : P' ≅ P) : P'.IsSegalDiagram where
  nonempty_iso_zero x y :=
    (h.nonempty_iso_zero ((app e _).obj x) ((app e _).obj y)).map (isoOfApp e rfl rfl)
  exists_lift {b} x w f := by
    obtain ⟨x₁, u, hu⟩ := h.exists_lift ((app e _).obj x) (fun i ↦ (app e _).obj (w i))
      fun i ↦ castIso (restr_obj e _ x) rfl ((app e _).mapIso (f i))
    obtain ⟨x', rfl⟩ := obj_surjective e x₁
    refine ⟨x', isoOfApp e rfl rfl u, fun i ↦ ?_⟩
    have hobj := obj_injective e ((restr_obj e _ x').trans (hu i).1)
    refine ⟨hobj, heq_of_map e rfl hobj ?_⟩
    exact (restr_map e _ _).trans ((map_heq _ rfl rfl (map_isoOfApp e rfl rfl u)).trans
      ((hu i).2.trans (castIso_hom_heq _ _ _)))
  exists_lift_vertices x z hz hzx := by
    obtain ⟨x₁, u, hu, hu'⟩ := h.exists_lift_vertices ((app e _).obj x)
      (fun i ↦ (app e _).obj (z i))
      (fun i j ↦ by
        rw [← restr_obj e _ (z i), hz i j, restr_obj e, restr_obj e])
      (fun i ↦ (hzx i).map fun v ↦ castIso (restr_obj e _ x) rfl ((app e _).mapIso v))
    obtain ⟨x', rfl⟩ := obj_surjective e x₁
    refine ⟨x', isoOfApp e rfl rfl u, fun i ↦ obj_injective e ((restr_obj e _ x').trans (hu i)),
      fun j ↦ ?_⟩
    have hobj := obj_injective e
      ((restr_obj e _ x').trans ((hu' j).1.trans (restr_obj e _ x).symm))
    refine ⟨hobj, heq_of_map e rfl hobj ?_⟩
    refine (restr_map e _ _).trans ((map_heq _ rfl rfl (map_isoOfApp e rfl rfl u)).trans
      ((hu' j).2.trans ?_))
    rw [CategoryTheory.Functor.map_id, restr_obj e]
  exists_lift_invertible x f hf := by
    obtain ⟨g, hg, ⟨u⟩, hg'⟩ := h.exists_lift_invertible ((app e _).obj x)
      (fun i ↦ (app e _).obj (f i))
      (fun i ↦ (hf i).map fun v ↦ castIso (restr_obj e _ (f i)) (restr_obj e _ x)
        ((app e _).mapIso v))
    obtain ⟨g', rfl⟩ := obj_surjective e g
    exact ⟨g', isInvertibleString_of_iso (columnIso e _ _) hg,
      ⟨isoOfApp e (restr_obj e _ g').symm rfl u⟩,
      fun i ↦ (hg' i).map (isoOfApp e (restr_obj e _ g').symm rfl)⟩
  exists_glue {a} x y hxy := by
    obtain ⟨z, ⟨u⟩, ⟨v⟩⟩ := h.exists_glue ((app e _).obj x) ((app e _).obj y)
      (hxy.map fun v ↦ castIso (restr_obj e _ x) (restr_obj e _ y) ((app e _).mapIso v))
    obtain ⟨z', rfl⟩ := obj_surjective e z
    exact ⟨z', ⟨isoOfApp e (restr_obj e _ z').symm rfl u⟩,
      ⟨isoOfApp e (restr_obj e _ z').symm rfl v⟩⟩
  glue_hom_ext u v hu hv := (app e _).map_injective
    (h.glue_hom_ext _ _ (restr_congr e _ hu) (restr_congr e _ hv))
  exists_glue_hom {a f g} hfg u v huv := by
    obtain ⟨w, hw, hw'⟩ := h.exists_glue_hom (sameEnds_app e hfg)
      (castHom (restr_obj e _ f) (restr_obj e _ g) ((app e _).map u))
      (castHom (restr_obj e _ f) (restr_obj e _ g) ((app e _).map v))
      ((map_heq _ (restr_obj e _ f).symm (restr_obj e _ g).symm (castHom_heq _ _ _)).trans
        (((restr_map e _ u).symm.trans
          ((map_heq _ (restrLast_front_eq P' f) (restrLast_front_eq P' g) huv).trans
            (restr_map e _ v))).trans
          (map_heq _ (restr_obj e _ f).symm (restr_obj e _ g).symm (castHom_heq _ _ _)).symm))
    obtain ⟨w', rfl⟩ := (app e _).map_surjective w
    exact ⟨w', eq_of_restr e _ ((heq_of_eq hw).trans (castHom_heq _ _ _)),
      eq_of_restr e _ ((heq_of_eq hw').trans (castHom_heq _ _ _))⟩
  exists_glue_edge {a} z s t hst hzst := by
    obtain ⟨f, u, v, hf, huv⟩ := h.exists_glue_edge (fun i ↦ (app e _).obj (z i))
      ((app e _).obj s) ((app e _).obj t)
      ((restr_obj e _ s).symm.trans ((congrArg (app e _).obj hst).trans (restr_obj e _ t)))
      (fun i ↦ ⟨(hzst i).1.map fun w ↦ castIso (restr_obj e _ s) (restr_obj e _ (z i))
          ((app e _).mapIso w),
        (hzst i).2.map fun w ↦ castIso (restr_obj e _ t) (restr_obj e _ (z i))
          ((app e _).mapIso w)⟩)
    obtain ⟨f', rfl⟩ := obj_surjective e f
    refine ⟨f', isoOfApp e (restr_obj e _ f').symm rfl u, isoOfApp e (restr_obj e _ f').symm rfl v,
      fun i ↦ (hf i).map (isoOfApp e (restr_obj e _ f').symm rfl),
        heq_of_map e (restrLast_front_eq P' f') hst ?_⟩
    refine (restr_map e _ _).trans ((map_heq _ (restr_obj e _ f') rfl
        (map_isoOfApp e _ rfl u)).trans (huv.trans ?_))
    exact (map_heq _ (restr_obj e _ f') rfl (map_isoOfApp e _ rfl v)).symm.trans
      (restr_map e _ _).symm
  exists_tuple x := by
    obtain ⟨z, hz⟩ := h.exists_tuple fun i ↦ (app e _).obj (x i)
    obtain ⟨z', rfl⟩ := obj_surjective e z
    exact ⟨z', fun i ↦ (hz i).map (isoOfApp e (restr_obj e _ z').symm rfl)⟩
  tuple_hom_bijective {m a f g} hfg := by
    have H := h.tuple_hom_bijective (sameEnds_app e hfg)
    constructor
    · intro u v huv
      exact (app e _).map_injective (H.1 (funext fun i ↦ restr_congr e _ (congrFun huv i)))
    · intro u
      obtain ⟨w, hw⟩ := H.2 fun i ↦
        castHom (restr_obj e _ f) (restr_obj e _ g) ((app e _).map (u i))
      obtain ⟨w', rfl⟩ := (app e _).map_surjective w
      exact ⟨w', funext fun i ↦
        eq_of_restr e _ ((heq_of_eq (congrFun hw i)).trans (castHom_heq _ _ _))⟩
  exists_tuple_edge {m a} z s hs := by
    obtain ⟨f, hf, hf'⟩ := h.exists_tuple_edge (fun j ↦ (app e _).obj (z j))
      (fun i ↦ (app e _).obj (s i))
      (fun i j ↦ (hs i j).map fun w ↦ castIso (restr_obj e _ (s i)) (restr_obj e _ (z j))
        ((app e _).mapIso w))
    obtain ⟨f', rfl⟩ := obj_surjective e f
    exact ⟨f', fun j ↦ (hf j).map (isoOfApp e (restr_obj e _ f').symm rfl),
      fun i ↦ (hf' i).map (isoOfApp e (restr_obj e _ f').symm rfl)⟩

end Diagram

end BraidedDualizability.BrTensModel
