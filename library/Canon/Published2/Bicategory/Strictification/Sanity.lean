import Canon.Published2.Bicategory.Strictification
import Canon.Published2.Bicategory.Strictification.Restriction.Sanity
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Order.Fin.Basic

/-!
# Tests for the strictification of a pseudofunctor

* The value of the strictification at `c` is equivalent to `F(c)`, by the bicategorical Yoneda
  lemma.
* It is equivalent to the category of Mathlib's strong transformations from the representable
  pseudofunctor `C(-, c)` to `F` and of their modifications.
* Not every family of objects underlies a pseudonatural transformation.
-/

namespace Published2.Strictification.Sanity

universe v u v' u'

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

/-- The value of the strictification at an object is equivalent to that of the pseudofunctor. -/
theorem nonempty_equivalence (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (c : C) :
    Nonempty (Strictification F c ≌ F.obj (.mk (op c))) :=
  have := RestrictionSanity.isEquivalence_of (F := F) (c := c)
  ⟨(of F c).asEquivalence.symm⟩

/-- Non-example: for a constant pseudofunctor with discrete values, the objects of the two arrows to
the greater element of a poset with two elements are equal. -/
theorem obj_eq (X : Strictification ((Functor.const (Fin 2)ᵒᵖ).obj
    (Cat.of (Discrete Bool))).toPseudofunctor' (1 : Fin 2)) :
    X.obj (homOfLE (Fin.zero_le 1)) = X.obj (𝟙 1) :=
  (Discrete.ext (Discrete.eq_of_hom (X.iso (𝟙 1) (homOfLE (Fin.zero_le 1)) _ rfl).hom)).symm

/-! ### Strong transformations from a representable pseudofunctor -/

/-- The representable pseudofunctor `C(-, c)`. -/
abbrev representable (c : C) : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, v} :=
  (CategoryTheory.yoneda.obj c ⋙ typeToCat).toPseudofunctor'

variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, v}} {c d e : C}

/-- The value of a strong transformation at an arrow. -/
abbrev value (T : representable c ⟶ F) (f : d ⟶ c) : F.obj (.mk (op d)) :=
  (T.app (.mk (op d))).toFunctor.obj (Discrete.mk f)

/-- The naturality of a strong transformation at an arrow. -/
def valueIso (T : representable c ⟶ F) (f : d ⟶ c) (g : e ⟶ d) :
    (F.map g.op.toLoc).toFunctor.obj (value T f) ≅ value T (g ≫ f) :=
  ((Cat.Hom.toNatIso (T.naturality g.op.toLoc)).app (Discrete.mk f)).symm

theorem map_eq (T : representable c ⟶ F) {f f' : d ⟶ c} (m : Discrete.mk f ⟶ Discrete.mk f')
    (h : f = f') : (T.app (.mk (op d))).toFunctor.map m = eqToHom (congrArg (value T) h) := by
  subst h
  obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _
  exact (T.app (.mk (op d))).toFunctor.map_id _

theorem valueIso_id (T : representable c ⟶ F) (f : d ⟶ c) :
    (F.mapId (.mk (op d))).hom.toNatTrans.app (value T f) =
      (valueIso T f (𝟙 d)).hom ≫ eqToHom (congrArg (value T) (Category.id_comp f)) := by
  have h : (valueIso T f (𝟙 d)).inv ≫ (F.mapId (.mk (op d))).hom.toNatTrans.app (value T f) =
      (T.app (.mk (op d))).toFunctor.map
        (((representable c).mapId (.mk (op d))).hom.toNatTrans.app (Discrete.mk f)) ≫ 𝟙 _ ≫ 𝟙 _ :=
    congrArg (fun t => t.toNatTrans.app (Discrete.mk f)) (T.naturality_id (.mk (op d)))
  exact (Iso.inv_comp_eq _).1 (h.trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
    ((Category.comp_id _).trans (map_eq T _ (Category.id_comp f)))))

theorem inv_comp_eq_of_comp_eq {D : Type*} [Category* D] {x y z w t : D} (i : x ≅ y) (j : z ≅ w)
    (k : w ≅ t) {p : x ⟶ z} {m : y ⟶ t} (h : p ≫ j.hom ≫ k.hom = i.hom ≫ m) :
    i.inv ≫ p = m ≫ k.inv ≫ j.inv := by
  rw [Iso.inv_comp_eq, ← reassoc_of% h]
  simp

theorem comp_eq_of_inv_comp_eq {D : Type*} [Category* D] {x y z w t : D} (i : x ≅ y) (j : z ≅ w)
    (k : w ≅ t) {p : x ⟶ z} {m : y ⟶ t} (h : i.inv ≫ p = m ≫ k.inv ≫ j.inv) :
    p ≫ j.hom ≫ k.hom = i.hom ≫ m := by
  rw [(Iso.inv_comp_eq _).1 h]
  simp

theorem valueIso_comp {k : C} (T : representable c ⟶ F) (f : d ⟶ c) (g : e ⟶ d) (h : k ⟶ e) :
    (F.mapComp g.op.toLoc h.op.toLoc).hom.toNatTrans.app (value T f) ≫
      (F.map h.op.toLoc).toFunctor.map (valueIso T f g).hom ≫ (valueIso T (g ≫ f) h).hom =
    (valueIso T f (h ≫ g)).hom ≫ eqToHom (congrArg (value T) (Category.assoc h g f)) := by
  have key (m : value T ((h ≫ g) ≫ f) ⟶ value T (h ≫ g ≫ f))
      (hm : m = eqToHom (congrArg (value T) (Category.assoc h g f)))
      (H : (valueIso T f (h ≫ g)).inv ≫
          (F.mapComp g.op.toLoc h.op.toLoc).hom.toNatTrans.app (value T f) =
        m ≫ 𝟙 _ ≫ (valueIso T (g ≫ f) h).inv ≫ 𝟙 _ ≫
          (F.map h.op.toLoc).toFunctor.map (valueIso T f g).inv ≫ 𝟙 _) :
      (F.mapComp g.op.toLoc h.op.toLoc).hom.toNatTrans.app (value T f) ≫
        (F.map h.op.toLoc).toFunctor.map (valueIso T f g).hom ≫ (valueIso T (g ≫ f) h).hom =
      (valueIso T f (h ≫ g)).hom ≫ eqToHom (congrArg (value T) (Category.assoc h g f)) := by
    rw [← hm]
    simp only [Category.id_comp, Category.comp_id] at H
    exact comp_eq_of_inv_comp_eq (valueIso T f (h ≫ g))
      ((F.map h.op.toLoc).toFunctor.mapIso (valueIso T f g)) (valueIso T (g ≫ f) h) H
  exact key _ (map_eq T _ (Category.assoc h g f))
    (congrArg (fun t => t.toNatTrans.app (Discrete.mk f)) (T.naturality_comp g.op.toLoc h.op.toLoc))

/-- The family of the values of a strong transformation. -/
def ofTrans (T : representable c ⟶ F) : Strictification F c where
  obj _ f := value T f
  iso _ _ f g _ w := valueIso T f g ≪≫ eqToIso (congrArg (value T) w)
  iso_id _ f := (valueIso_id T f).symm
  iso_comp d e k f g h gf hg hgf w₁ w₂ w₃ := by
    subst w₁ w₂ w₃
    refine Eq.trans ?_ (valueIso_comp T f g h)
    rw [← F.mapComp'_eq_mapComp g.op.toLoc h.op.toLoc]
    simp

/-- Strong transformations and modifications give families and their morphisms. -/
def ofTransFunctor : (representable c ⟶ F) ⥤ Strictification F c where
  obj := ofTrans
  map {S T} Γ :=
    { app d f := (Γ.as.app (.mk (op d))).toNatTrans.app (Discrete.mk f)
      naturality d e f g gf w := by
        subst w
        have h : (Γ.as.app (.mk (op e))).toNatTrans.app (Discrete.mk (g ≫ f)) ≫
            (valueIso T f g).inv = (valueIso S f g).inv ≫ (F.map g.op.toLoc).toFunctor.map
              ((Γ.as.app (.mk (op d))).toNatTrans.app (Discrete.mk f)) :=
          congrArg (fun t => t.toNatTrans.app (Discrete.mk f)) (Γ.as.naturality g.op.toLoc)
        simp only [ofTrans, eqToIso_refl, Iso.trans_refl]
        rw [← Iso.inv_comp_eq, ← reassoc_of% h, Iso.inv_hom_id, Category.comp_id] }
  map_id T := rfl
  map_comp Γ Δ := rfl

theorem faithful_ofTransFunctor : (ofTransFunctor (F := F) (c := c)).Faithful where
  map_injective {S T} Γ Δ h := by
    apply Pseudofunctor.StrongTrans.Hom.ext
    apply Pseudofunctor.StrongTrans.Modification.ext
    funext ⟨a⟩
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext ⟨f⟩
    exact congrArg (fun t => t.app f) h

theorem comp_inv_eq_inv_comp {D : Type*} [Category* D] {x y x' y' : D} (i : x ≅ y) (j : x' ≅ y')
    {p : x ⟶ x'} {q : y ⟶ y'} (h : p ≫ j.hom = i.hom ≫ q) : q ≫ j.inv = i.inv ≫ p := by
  rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

theorem full_ofTransFunctor : (ofTransFunctor (F := F) (c := c)).Full where
  map_surjective {S T} φ := by
    refine ⟨⟨⟨fun a => NatTrans.toCatHom₂
      { app := fun f => φ.app f.as
        naturality := ?_ }, ?_⟩⟩, rfl⟩
    · rintro ⟨f⟩ ⟨f'⟩ m
      obtain rfl : f = f' := Discrete.eq_of_hom m
      obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _
      exact ((congrArg (· ≫ φ.app f) ((S.app a).toFunctor.map_id _)).trans (Category.id_comp _)).trans
        ((congrArg (φ.app f ≫ ·) ((T.app a).toFunctor.map_id _)).trans (Category.comp_id _)).symm
    · rintro ⟨a⟩ ⟨b⟩ ⟨g⟩
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext ⟨f⟩
      have h := φ.naturality f g.unop (g.unop ≫ f) rfl
      simp only [ofTransFunctor, ofTrans, eqToIso_refl, Iso.trans_refl] at h
      exact comp_inv_eq_inv_comp (valueIso S f g.unop) (valueIso T f g.unop) h

theorem functor_map_eq (X : Strictification F c) {f f' : d ⟶ c}
    (m : Discrete.mk f ⟶ Discrete.mk f') (h : f = f') :
    (Discrete.functor fun f : d ⟶ c => X.obj f).map m = eqToHom (congrArg (@X.obj d) h) := by
  subst h
  obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _
  exact Functor.map_id _ _

theorem iso_hom_eq (X : Strictification F c) (f : d ⟶ c) (g : e ⟶ d) (gf : e ⟶ c)
    (w : g ≫ f = gf) :
    (X.iso f g gf).hom = (X.iso f g (g ≫ f)).hom ≫ eqToHom (congrArg (@X.obj e) w) := by
  subst w
  simp

/-- Every family comes from a strong transformation. -/
theorem exists_ofTrans_eq (X : Strictification F c) : ∃ T : representable c ⟶ F, ofTrans T = X := by
  refine ⟨⟨fun a => (Discrete.functor fun f => X.obj f).toCatHom, fun g => Cat.Hom.isoMk
    (Discrete.natIso fun f => (X.iso f.as g.as.unop _ rfl).symm), ?_, ?_, ?_⟩, ?_⟩
  · intro a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    rw [(representable c).map₂_id, F.map₂_id]
    exact ((congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
  · rintro ⟨a⟩
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext ⟨f⟩
    have key (m : X.obj (𝟙 a.unop ≫ f) ⟶ X.obj f)
        (hm : m = eqToHom (congrArg (@X.obj a.unop) (Category.id_comp f))) :
        (X.iso f (𝟙 a.unop) (𝟙 a.unop ≫ f)).inv ≫ (F.mapId ⟨a⟩).hom.toNatTrans.app (X.obj f) =
          m ≫ 𝟙 _ ≫ 𝟙 _ := by
      refine (congrArg (_ ≫ ·) ((X.iso_id f).symm.trans
        (iso_hom_eq X f (𝟙 a.unop) f (Category.id_comp f)))).trans ?_
      simp only [hm, Category.comp_id]
      exact Iso.inv_hom_id_assoc _ _
    exact key _ (functor_map_eq X
      (((representable c).mapId ⟨a⟩).hom.toNatTrans.app (Discrete.mk f)) (Category.id_comp f))
  · rintro ⟨a⟩ ⟨b⟩ ⟨k⟩ ⟨g⟩ ⟨h⟩
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext ⟨f⟩
    have key (m : X.obj ((h.unop ≫ g.unop) ≫ f) ⟶ X.obj (h.unop ≫ g.unop ≫ f))
        (hm : m = eqToHom (congrArg (@X.obj k.unop) (Category.assoc _ _ _))) :
        (X.iso f (h.unop ≫ g.unop) ((h.unop ≫ g.unop) ≫ f)).inv ≫
            (F.mapComp g.toLoc h.toLoc).hom.toNatTrans.app (X.obj f) =
          m ≫ 𝟙 _ ≫ (X.iso (g.unop ≫ f) h.unop (h.unop ≫ g.unop ≫ f)).inv ≫ 𝟙 _ ≫
            (F.map h.toLoc).toFunctor.map (X.iso f g.unop (g.unop ≫ f)).inv ≫ 𝟙 _ := by
      have H := X.iso_comp f g.unop h.unop _ _ _ rfl rfl rfl
      have e : F.mapComp' g.unop.op.toLoc h.unop.op.toLoc (h.unop ≫ g.unop).op.toLoc
          (by cat_disch) = F.mapComp g.toLoc h.toLoc := F.mapComp'_eq_mapComp _ _
      rw [iso_hom_eq X f (h.unop ≫ g.unop) (h.unop ≫ g.unop ≫ f) (Category.assoc _ _ _), ← hm,
        e] at H
      simp only [Category.id_comp, Category.comp_id]
      exact inv_comp_eq_of_comp_eq (X.iso f (h.unop ≫ g.unop) ((h.unop ≫ g.unop) ≫ f))
        ((F.map h.toLoc).toFunctor.mapIso (X.iso f g.unop (g.unop ≫ f)))
        (X.iso (g.unop ≫ f) h.unop (h.unop ≫ g.unop ≫ f)) H
    exact key _ (functor_map_eq X
      (((representable c).mapComp g.toLoc h.toLoc).hom.toNatTrans.app (Discrete.mk f))
      (Category.assoc _ _ _))
  · exact RestrictionSanity.ext_of_heq (fun _ _ => rfl) fun d e f g gf w =>
      heq_of_eq (Iso.ext (iso_hom_eq X f g gf w).symm)

/-- The value of the strictification at `c` is the category of the strong transformations from
`C(-, c)` to the pseudofunctor. -/
theorem isEquivalence_ofTransFunctor : (ofTransFunctor (F := F) (c := c)).IsEquivalence where
  faithful := faithful_ofTransFunctor
  full := full_ofTransFunctor
  essSurj := ⟨fun X => by
    obtain ⟨T, rfl⟩ := exists_ofTrans_eq X
    exact ⟨T, ⟨Iso.refl _⟩⟩⟩

end Published2.Strictification.Sanity
